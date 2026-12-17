import Langlands.Ngo.Hitchin.PointedTopDefect
import Langlands.Ngo.Hitchin.PointedSmoothLocusProof
import Langlands.Ngo.Hitchin.DeltaConstancyProof
import Langlands.Ngo.Hitchin.PointedTrivialDefect
import Langlands.AlgebraicGeometry.NormalizationActionProof

/-! # Vanishing of the geometric defect on the greatest pointed stratum -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.SchemeFiberGeometry (componentCountGeometricPoint)
open scoped TensorProduct

universe u v w z

namespace Langlands.Ngo.Hitchin
namespace PointedTopDefect

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- A greatest stratum is dense by the frontier condition and open by local closedness. -/
lemma greatest {B : Type u} [TopologicalSpace B] (S : Langlands.Topology.FrontierStratification B)
    (i : S.Index) (hi : IsTop i) :
    IsOpen {x | S.label x = i} ∧ Dense {x | S.label x = i} := by
  have hd : Dense {x | S.label x = i} := by
    intro x
    rw [S.frontier]
    exact hi _
  obtain ⟨U, V, hU, hV, e⟩ := S.locallyClosed i
  have he : V = Set.univ := by
    apply Set.univ_subset_iff.mp
    rw [← hd.closure_eq, e]
    exact closure_minimal Set.inter_subset_right hV
  rw [he, Set.inter_univ] at e
  exact ⟨e.symm ▸ hU, hd⟩

/-- Compute the fibre over the image of a pointed rational parameter by restricting
first to the generically regular open and then to the point. -/
lemma smooth_fibre {B : Scheme.{u}} (X : Over B) [Smooth X.hom] {A : Over B} {T C : Over X.left}
    (π : T ⟶ C) (rs : C.left.Opens) (a : Parameter X C A) (x : Over.mk (𝟙 B) ⟶ X)
    (b : Over.mk (𝟙 B) ⟶ pointedSpace X rs a π x)
    (hs : Smooth ((cameralCover X π ((Over.pullback X.hom).map b ≫
      pointedParameter X rs a π x)).hom ≫ (family X _).hom ≫ X.hom)) :
    Smooth (pullback.snd ((cameralCover X π (regularParameter X rs a)).hom ≫
      projection X (regularBase X rs a)) (b.left ≫ forgetToRegular X rs a π (fixedMark X x A))) := by
  let m := fixedMark X x A
  let f := forgetToRegular X rs a π m
  let g : pointedSpace X rs a π x ⟶ A := Over.homMk (forgetLift X rs a π m) rfl
  have hf : f ≫ (genericallyRegular X rs a).ι = g.left := by
    rw [show f = forgetToRegular X rs a π m from rfl, forgetToRegular,
      Category.assoc, Scheme.homOfLE_ι]
    rfl
  let r : pointedSpace X rs a π x ⟶ regularBase X rs a := Over.homMk f (by
    change f ≫ (genericallyRegular X rs a).ι ≫ A.hom = _
    rw [← Category.assoc, hf, Over.w])
  have hr : r ≫ regularInclusion X rs a = g := Over.OverMorphism.ext hf
  have he : (Over.pullback X.hom).map (b ≫ r) ≫ regularParameter X rs a =
      (Over.pullback X.hom).map b ≫ pointedParameter X rs a π x := by
    rw [regularParameter, Functor.map_comp, Category.assoc, ← Category.assoc _ _ a,
      ← Functor.map_comp, hr]
    rfl
  have hproj : projection X (Over.mk (𝟙 B)) = (family X (Over.mk (𝟙 B))).hom ≫ X.hom := by
    change pullback.fst (𝟙 B) X.hom = pullback.snd (𝟙 B) X.hom ≫ X.hom
    rw [← pullback.condition, Category.comp_id]
  apply (smooth_cameralReindex_iff X π (regularParameter X rs a) (b ≫ r)).mp
  rw [he, hproj]
  exact hs

/-- Finiteness of sections of the coherent normalization quotient on a proper fibre. -/
lemma finite_sections {K : Type u} [Field K] {Y Z : Scheme.{u}} (y : Y ⟶ Spec (.of K))
    [IsProper y] (ξ : Z ⟶ Y) [IsFinite ξ] : Module.Finite K (NormalizationDefectSections y ξ) := by
  exact SectionCoordinates.finite_sections y (normalizationQuotient ξ)
    (Langlands.AlgebraicGeometry.Modules.hasFiniteAffineSections_of_isFiniteType _)

/-- A reduced curve family over a field has reduced total space, since the fibre
at the unique point identifies with the total space. -/
private lemma reduced {K : Type u} [Field K] {Y : Scheme.{u}} (q : Y ⟶ Spec (.of K))
    (hq : IsReducedCurveFamily q) : IsReduced Y := by
  let s := genericPoint (Spec (.of K))
  have := isIso_fromSpecResidueField_of_field K s
  have : IsIso (q.fiberι s) := by
    change IsIso (pullback.fst q ((Spec (.of K)).fromSpecResidueField s))
    infer_instance
  have := (hq.2.2 s).1
  exact isReduced_of_isOpenImmersion (inv (q.fiberι s))

/-- Compare the two actions on a normalization attaining the minimum for
the trivial group. The first action need not have invertible order. -/
lemma defect_le_trivial {Y A : Scheme.{u}} (y : Y ⟶ A) {G : Type v} [Group G]
    {H : Type w} [Group H] [Subsingleton H] (ρ : G →* Aut (Over.mk y))
    (τ : H →* Aut (Over.mk y)) {L : Type z} [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] (κ : G →* (L ≃ₗ[ℤ] L)) (κ' : H →* (L ≃ₗ[ℤ] L))
    (hA : ∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ A),
      IsReducedCurveFamily (pullback.snd y a))
    (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ A) :
    fibrewiseNormalizationDefect y ρ κ K a ≤ fibrewiseNormalizationDefect y τ κ' K a := by
  unfold fibrewiseNormalizationDefect
  obtain ⟨Z, ξ, hξ, σ, hσ, he⟩ := Nat.sInf_mem (Defect.defects_nonempty (ρ := τ) K κ' hA a)
  have hq := hA K a
  have := hq.1.isProper
  have : AlgebraicGeometry.IsNoetherian (pullback y a) :=
    isNoetherian_of_locallyOfFiniteType (pullback.snd y a)
  have := reduced _ hq
  obtain ⟨σ', hσ', -⟩ := (normalizationAction G _ _ ξ hξ).1 (fibreAction y ρ K a)
  have hmem : equivariantNormalizationDefect K (pullback.snd y a) ξ (fibreAction y ρ K a)
      σ' hσ' (fibreAction_hom y ρ K a) (dualLatticeAction K κ) ∈
      fibreNormalizationDefects y ρ κ K a := ⟨Z, ξ, hξ, σ', hσ', rfl⟩
  rw [he]
  refine (Nat.sInf_le hmem).trans ?_
  have := hξ.1
  have hsec := finite_sections (pullback.snd y a) ξ
  have := isNoetherian_of_isNoetherianRing_of_finite K
    (Module.Dual K (K ⊗[ℤ] L) ⊗[K] NormalizationDefectSections (pullback.snd y a) ξ)
  apply Submodule.finrank_mono
  unfold normalizationDefectInvariants
  refine le_iInf fun h => ?_
  rw [Subsingleton.elim h (1 : H)]
  refine iInf_le_of_le (1 : G) ?_
  simp only [inv_one, map_one, le_refl]

/-- Forgetting both groups while keeping the cover and lattice bounds the defect
at each scheme point, including when the splitting cover is empty. -/
lemma cameral_le_trivial (k : Type u) [Field k]
    (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [GeometricallyConnected X.hom] (hX : StacksIsProjective X.hom)
    (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
    (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
    (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (Wₛ : GroupScheme X.left) [IsFinite Wₛ.X.hom] [Etale Wₛ.X.hom]
    (ρ : SchemeAction Wₛ T) (hπ : ρ.IsInvariant π) (a : Parameter X C A)
    (W : Type v) [Group W] [Finite W] (D : Type w) [Group D] [Finite D] (φ : D →* MulAut W)
    (P : Over X.left) [IsFinite P.hom] [Etale P.hom] (F : DeckSections P Wₛ φ)
    (L : Type z) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (κ : SemidirectProduct W D φ →* (L ≃ₗ[ℤ] L))
    (F₀ : DeckSections P Wₛ (1 : Unit →* MulAut Unit)) :
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let U := regularBase X rs a
    ∀ x : U.left, deltaAtPoint U.left (cameralDelta X rs a ρ π hπ P F κ) x ≤
      deltaAtPoint U.left (cameralDelta X rs a ρ π hπ P F₀
        (1 : SemidirectProduct Unit Unit 1 →* (L ≃ₗ[ℤ] L))) x := by
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro U x
  let y := (splitCameralFamily X rs a π P).hom
  let σ := splitCameralFamilyAction X rs a ρ π hπ P F
  rcases splitCameralFamily_geometry k X hX A T C π rs Wₛ ρ hπ a W D φ P F with hp | ⟨hy, -⟩
  · have : IsEmpty (splitCameralFamily X rs a π P).left :=
      Function.isEmpty (splitCameralSnd X P π (regularParameter X rs a) ≫
        pullback.fst P.hom (family X U).hom)
    exact le_trans (fibrewiseNormalizationDefect_of_isEmpty y σ κ _
      (componentCountGeometricPoint x)).le (Nat.zero_le _)
  · have : Subsingleton (SemidirectProduct Unit Unit 1) :=
      SemidirectProduct.equivProd.injective.subsingleton
    exact defect_le_trivial y σ (splitCameralFamilyAction X rs a ρ π hπ P F₀) κ 1
      (fun _ _ _ b => hy _ b) _ (componentCountGeometricPoint x)

end PointedTopDefect

open PointedTopDefect

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- Ngô, Lemme 5.6.4. A smooth point on the greatest pointed stratum
forces vanishing there even for a deck group of noninvertible order. -/
theorem pointedTopDefect : PointedTopDefectStatement.{u,v,w,z} := by
  intro k _ _ X _ _ _ hX D hD T C hC π _ _ _ rs _ hrs A _ _ e x V hVne hV
    Wₛ _ _ ρ hπ W _ _ Γ _ _ φ P _ _ F L _ _ _ κ
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro a m U f Δ N p M hM S i hi
  obtain ⟨ho, hd⟩ := greatest S.strata i hi
  obtain ⟨b, hb⟩ := pointedSmoothLocus k X D hD T C hC π rs hrs A e x V hVne hV ⟨_, ho⟩ hd
  obtain ⟨hbi, -, -, -, -, -, hs⟩ := hb
  have hs' := smooth_fibre X π rs a x b hs
  refine ⟨⟨b, hbi, hs'⟩, ?_⟩
  have hzero := trivial_defect k X hX A T C π rs Wₛ ρ hπ a m P L N p M hM S i b.left hbi hs'
  intro y hy
  have hle := cameral_le_trivial k X hX A T C π rs Wₛ ρ hπ a W Γ φ P F L κ
    (trivialDeck P Wₛ) (f y)
  exact Nat.eq_zero_of_le_zero (hle.trans_eq (hzero y hy))

end Langlands.Ngo.Hitchin
