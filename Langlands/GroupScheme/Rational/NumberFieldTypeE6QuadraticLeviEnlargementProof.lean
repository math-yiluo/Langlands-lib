import Langlands.GroupScheme.Rational.CentralizerRootSupport
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticCentralProductReduction
import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticLeviFace
import Langlands.GroupScheme.Rational.PositiveRootInduction
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReductiveProof
import Langlands.GroupScheme.Rational.TypeE6MarkedParabolicDimensions
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Reductive.TitsKernelIndexData

/-! # The descended Levi enlargement on quadratic covers in type E₆ -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.CartanE6Root

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance affineBaseChange {S S' : Scheme.{u}} (b : S' ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance finiteTypeBaseChange {S S' : Scheme.{u}} (b : S' ⟶ S) (G : GroupScheme S)
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType G.X.hom›

section CommonKernel

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (J : Set (characterLattice T)) [Finite J]

private theorem commonKernelMap_comp_π (χ : J) :
    RelativeRoot.commonKernelMap J ≫ Pi.π _ χ = CommGroupScheme.groupHom χ.val :=
  Pi.lift_comp_π _ _

variable [CharZero k] [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom]

set_option maxHeartbeats 1500000 in
/-- The connected common kernel and a cocharacter in it have the same
centralizer if its vanishing roots lie in the span of the defining characters. -/
private theorem connectedCommonKernel_centralizer_eq
    (hT : IsSplitTorus T.toGrp) {G : GroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) [IsAffineHom G.X.hom]
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (hν : ∀ χ ∈ J, latticePairing T χ ν = 0)
    (hspan : ∀ α ∈ relativeRoots i, latticePairing T α ν = 0 → α ∈ Submodule.span ℤ J) :
    torusCentralizer (T := RelativeRoot.connectedCommonKernelTorus J hT)
        (RelativeRoot.connectedCommonKernelι J ≫ i) =
      Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ i) := by
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let U := RelativeRoot.connectedCommonKernelTorus J hT
  let j : U.toGrp ⟶ T.toGrp := RelativeRoot.connectedCommonKernelι J
  let q := RelativeRoot.commonKernelMap J
  have hq : CommGroupScheme.groupHom ν ≫ q = 0 := by
    apply Pi.hom_ext
    intro χ
    rw [Category.assoc, commonKernelMap_comp_π, zero_comp]
    have hz : ν ≫ χ.val = 0 := (gmEndEquiv k).injective (by
      rw [(gmEndEquiv k).map_zero, ← latticePairing_apply]
      exact hν χ.val χ.property)
    exact congrArg CommGroupScheme.groupHom hz
  let f : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ RelativeRoot.commonKernel J :=
    pullback.lift (CommGroupScheme.groupHom ν) 0 (by rw [hq, zero_comp])
  let : ConnectedSpace (Gm (Spec (CommRingCat.of k))).X.left := isSplitTorus_gm.connectedSpace
  let f₀ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ U.toGrp :=
    IdentityComponent.factor (RelativeRoot.commonKernel J) f
  have hf : f₀ ≫ j = CommGroupScheme.groupHom ν := by
    change f₀ ≫ identityComponentι _ ≫ RelativeRoot.commonKernelι J = _
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι]
    exact pullback.lift_fst _ _ _
  refine le_antisymm ?_ ?_
  · simpa only [← Category.assoc, hf] using torusCentralizer_le_dynamicCentralizer (j ≫ i) f₀
  have hU : IsSplitTorus U.toGrp := RelativeRoot.isSplitTorus_connectedCommonKernel J hT
  obtain ⟨μ, hμ⟩ := hU.exists_cocharacter_centralizer_eq (j ≫ i)
  let ξ : cocharacterLattice T := Additive.ofMul (CommGroupScheme.groupHom μ ≫ j)
  rw [← hμ, ← Category.assoc]
  change Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ i) ≤
    Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i)
  apply dynamicCentralizer_le_of_root_zero_imp dynamicConnected hT
  have hjq : j ≫ q = 0 := by
    change identityComponentι _ ≫ RelativeRoot.commonKernelι J ≫ q = _
    rw [kernelι_comp_eq_zero, comp_zero]
  have hξq : CommGroupScheme.groupHom ξ ≫ q = 0 := by
    change (CommGroupScheme.groupHom μ ≫ j) ≫ q = _
    rw [Category.assoc, hjq, comp_zero]
  have hker : Submodule.span ℤ J ≤ LinearMap.ker ((latticePairing T).flip ξ) := by
    apply Submodule.span_le.mpr
    intro χ hχ
    have hχq := congrArg (fun v => v ≫ Pi.π _ ⟨χ, hχ⟩) hξq
    rw [Category.assoc, commonKernelMap_comp_π, zero_comp] at hχq
    have hχξ : ξ ≫ χ = 0 := Additive.toMul.injective hχq
    change latticePairing T χ ξ = 0
    rw [latticePairing_apply, hχξ, (gmEndEquiv k).map_zero]
  exact fun α hα h0 => hker (hspan α hα h0)

end CommonKernel

section NumberedFace

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : TitsIndexData G) (e : d.Vertex ≃ Fin 6)

private theorem exists_scaled_cocharacter_of_e6_marks
    (hcart : ∀ a b, d.cartan a b = CartanMatrix.E 6 (e a) (e b))
    (h₁ : e.symm 1 ∈ d.distinguishedVertices) (h₃ : e.symm 3 ∈ d.distinguishedVertices)
    (A : Finset (Fin 6)) (hA : A ⊆ shortArmAndCenter) :
    ∃ (m : ℤ) (ν : cocharacterLattice d.splitTorus), 0 < m ∧
      ∀ a : d.Vertex, latticePairing d.splitTorus (d.rootRestriction a.val) ν =
        if e a ∈ A then m else 0 := by
  classical
  let S := e ⁻¹' (A : Set (Fin 6))
  have hmark : S ⊆ d.distinguishedVertices := by
    intro a (ha : e a ∈ A)
    have h := hA ha
    simp only [shortArmAndCenter, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact e.symm_apply_eq.mpr h.symm ▸ h₁
    · exact e.symm_apply_eq.mpr h.symm ▸ h₃
  have hstar (σ : SeparableClosure k ≃ₐ[k] SeparableClosure k) (a : d.Vertex) :
      d.star σ a ∈ S ↔ a ∈ S := by
    let p (n : Fin 6) := e (d.star σ (e.symm n))
    have hp (x y : Fin 6) : CartanMatrix.E 6 (p x) (p y) = CartanMatrix.E 6 x y := by
      dsimp only [p]
      rw [← hcart, d.cartan_star, hcart, e.apply_symm_apply, e.apply_symm_apply]
    have hfix (n : Fin 6) (hn : n ∈ A) : p n = n := by
      have h := hA hn
      simp only [shortArmAndCenter, Finset.mem_insert, Finset.mem_singleton] at h
      rcases eq_id_or_symmetry_of_preserves p hp with hid | hsym
      · exact hid n
      · rcases h with rfl | rfl
        · exact (hsym 1).trans (by decide)
        · exact (hsym 3).trans (by decide)
    change e (d.star σ a) ∈ A ↔ e a ∈ A
    have heq : e (d.star σ a) = p (e a) := by simp [p]
    rw [heq]
    have hinj := CartanENumbering.injective_of_preserves p hp
    exact ⟨fun h => hinj (hfix _ h) ▸ h, fun h => (hfix _ h).symm ▸ h⟩
  obtain ⟨m, ν, hm, hν⟩ := d.exists_scaled_cocharacter_of_marked_face S hmark hstar
  refine ⟨m, ν, hm, fun a => ?_⟩
  by_cases ha : e a ∈ A <;> simpa [S, ha] using hν a

private theorem isStandardCocharacter_of_e6_mark_pairings
    (ν : cocharacterLattice d.splitTorus) {m : ℤ} (hm : 0 < m)
    (hν : ∀ a : d.Vertex, latticePairing d.splitTorus (d.rootRestriction a.val) ν =
      if e a ∈ shortArmAndCenter then m else 0) :
    IsStandardCocharacter d.splitInclusion d.positiveCocharacter
      (d.simpleRelativeRootsExceptE6Marks e) ν := by
  classical
  obtain ⟨o, ho⟩ := (titsIndexRelativeSimpleRoots k G d).2
  have hsimple (χ : characterLattice d.splitTorus)
      (hχ : χ ∈ simpleRelativeRoots d.splitInclusion d.positiveCocharacter) :
      ∃ a : d.Vertex, d.rootRestriction a.val = χ := by
    obtain ⟨q, hq⟩ := o.surjective ⟨χ, hχ⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact ⟨a.val, (ho a).symm.trans (congrArg Subtype.val hq)⟩
  have hp₁ := hν (e.symm 1)
  have hp₃ := hν (e.symm 3)
  simp only [e.apply_symm_apply, shortArmAndCenter, Finset.mem_insert, Finset.mem_singleton,
    true_or, or_true, ite_true] at hp₁ hp₃
  refine ⟨Set.sdiff_subset, ?_, ?_⟩
  · intro χ hχ
    obtain ⟨a, rfl⟩ := hsimple χ hχ.1
    have ha : e a ∉ shortArmAndCenter := by
      intro ha
      apply hχ.2
      simp only [shortArmAndCenter, Finset.mem_insert, Finset.mem_singleton,
        ← Equiv.eq_symm_apply] at ha
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        ha.imp (congrArg (fun b : d.Vertex => d.rootRestriction b.val))
          (congrArg (fun b : d.Vertex => d.rootRestriction b.val))
    simp [hν, ha]
  · intro χ hχ hn
    have hx : χ ∈ ({d.rootRestriction (e.symm 1).val, d.rootRestriction (e.symm 3).val} :
        Set (characterLattice d.splitTorus)) := by
      by_contra h
      exact hn ⟨hχ, h⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rwa [hp₁]
    · rwa [hp₃]

private theorem root_mem_span_of_standardCocharacter_pairing_eq_zero
    {J : Set (characterLattice d.splitTorus)} {ν : cocharacterLattice d.splitTorus}
    (hν : IsStandardCocharacter d.splitInclusion d.positiveCocharacter J ν)
    {α : characterLattice d.splitTorus} (hα : α ∈ relativeRoots d.splitInclusion)
    (h0 : latticePairing d.splitTorus α ν = 0) : α ∈ Submodule.span ℤ J := by
  let : Mono d.splitInclusion.hom.hom.left := d.maximalSplit.1.2.mono
  have hR := relativeRootSystem k G d.isSemisimple.isConnectedReductive _ _ d.maximalSplit
  have hpos (β : characterLattice d.splitTorus)
      (hβ : β ∈ positiveRelativeRoots d.splitInclusion d.positiveCocharacter)
      (hz : latticePairing d.splitTorus β ν = 0) : β ∈ Submodule.span ℤ J :=
    (AddSubmonoid.closure_le.mpr fun _ hx => Submodule.subset_span hx)
      ((hν.pairing_eq_zero_iff_mem_closure _ _ hβ).mp hz)
  rcases lt_or_gt_of_ne (d.generic α hα) with hn | hp
  · have hnα : -α ∈ positiveRelativeRoots d.splitInclusion d.positiveCocharacter :=
      ⟨hR.neg_mem_relativeRoots d.splitInclusion d.maximalSplit.1.1 hα,
        by simpa using neg_pos.mpr hn⟩
    exact (Submodule.neg_mem_iff _).mp (hpos (-α) hnα (by simp [h0]))
  · exact hpos α ⟨hα, hp⟩ h0

end NumberedFace

set_option maxHeartbeats 2200000 in
/-- The Levi attached to opposite minimal parabolics lies in the descended
centralizer of the face obtained by deleting the marked vertices `α₂` and `α₄`. -/
theorem numberFieldTypeE6QuadraticLeviEnlargement :
    NumberFieldTypeE6QuadraticLeviEnlargementStatement.{u} := by
  classical
  intro F _ _ G _ _ d e _hsc _ha hcart E _ _ _ _ hmarks C t ht
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let b := algebraBaseMap F E
  let B := GroupScheme.baseChange b
  obtain ⟨T, i, _, d', s, e', hmax, _, _, hs, _, hcart', ⟨h₁, h₃⟩, _, _, _,
    S₁, j, r, C₁, c, f, _, _, hj, hrep, hc, hf⟩ :=
    ht.exists_E6LeviFace d e hcart (fun d' e' he => hmarks d' e' he)
  obtain ⟨m, ν, hm, hν⟩ :=
    exists_scaled_cocharacter_of_e6_marks d' e' hcart' h₁ h₃ shortArmAndCenter le_rfl
  obtain ⟨m₁, ν₁, hm₁, hν₁⟩ :=
    exists_scaled_cocharacter_of_e6_marks d' e' hcart' h₁ h₃ {1} (by simp [shortArmAndCenter])
  obtain ⟨m₃, ν₃, hm₃, hν₃⟩ :=
    exists_scaled_cocharacter_of_e6_marks d' e' hcart' h₁ h₃ {3} (by simp [shortArmAndCenter])
  let TE := (CommGroupScheme.baseChange b).obj T
  let : IsAffineHom TE.X.hom := hmax.1.1.isAffineHom
  let : Smooth TE.X.hom := hmax.1.1.smooth
  let : LocallyOfFiniteType TE.X.hom := inferInstance
  let J₀ := d'.simpleRelativeRootsExceptE6Marks e'
  let J := characterLattice.congr s.symm '' J₀
  let : Finite J :=
    ((d'.maximalSplit.1.1.finite_simpleRelativeRoots d'.splitInclusion
      d'.positiveCocharacter).sdiff.image _).to_subtype
  let U := RelativeRoot.connectedCommonKernelTorus (T := TE) J hmax.1.1
  let a : U.toGrp ⟶ B.obj G := RelativeRoot.connectedCommonKernelι J ≫ B.map i
  have hrepE : (torusCentralizer (T := U) a).IsRepresentedBy (B.map c) := by
    have he : (torusCentralizer (T := (CommGroupScheme.baseChange b).obj S₁)
        (B.map (j ≫ i))).IsRepresentedBy (B.map c) := by
      rw [torusCentralizer_baseChange]
      exact hrep.baseChange b
    have hmap : SubgroupFunctor.range (B.map (j ≫ i)) = SubgroupFunctor.range a := by
      rw [B.map_comp, hj, Category.assoc, SubgroupFunctor.range_iso_comp]
    rwa [torusCentralizer_eq_centralizer_range, hmap,
      ← torusCentralizer_eq_centralizer_range (T := U)] at he
  have hG := d'.isSemisimple.isConnectedReductive
  have hC₁ := IsConnectedReductive.of_fieldExtension (k := F) (K := E)
    (splitTorusCentralizerReductive E (B.obj G) hG U a
      (RelativeRoot.isSplitTorus_connectedCommonKernel J hmax.1.1) _ _ hrepE)
  let νT : cocharacterLattice TE := ν ≫ s.inv
  have hpair (χ : characterLattice TE) :
      latticePairing TE χ νT = latticePairing d'.splitTorus (characterLattice.congr s χ) ν := by
    change _ = latticePairing d'.splitTorus (s.inv ≫ χ) ν
    rw [latticePairing_precomp]
  have hνs := isStandardCocharacter_of_e6_mark_pairings d' e' ν hm hν
  have hchar (α : characterLattice d'.splitTorus) :
      characterLattice.congr s (characterLattice.congr s.symm α) = α := by
    change s.inv ≫ s.hom ≫ α = α
    simp
  have hJ (χ : characterLattice TE) (hχ : χ ∈ J) : latticePairing TE χ νT = 0 := by
    obtain ⟨α, hα, rfl⟩ := hχ
    rw [hpair, hchar]
    exact hνs.2.1 α hα
  have hspan (χ : characterLattice TE) (hχ : χ ∈ relativeRoots (T := TE) (B.map i))
      (hz : latticePairing TE χ νT = 0) : χ ∈ Submodule.span ℤ J := by
    have he : B.map i ≫ (Iso.refl (B.obj G)).hom = CommGroupScheme.groupHom s.hom ≫
        d'.splitInclusion := by simpa only [Iso.refl_hom, Category.comp_id] using hs.symm
    have hα := Set.mem_image_of_mem (characterLattice.congr s) hχ
    rw [relativeRoots_image_of_transport s (Iso.refl _) he] at hα
    have hmem := root_mem_span_of_standardCocharacter_pairing_eq_zero d' hνs hα
      ((hpair χ).symm.trans hz)
    let L := (characterLattice.congr s.symm).toAddMonoidHom.toIntLinearMap
    have hback : L (characterLattice.congr s χ) ∈ Submodule.span ℤ J := by
      change _ ∈ Submodule.span ℤ (L '' J₀)
      rw [← Submodule.map_span]
      exact Submodule.mem_map_of_mem hmem
    have hL : L (characterLattice.congr s χ) = χ := by
      change s.hom ≫ s.inv ≫ χ = χ
      simp
    exact hL ▸ hback
  have hZ := connectedCommonKernel_centralizer_eq J hmax.1.1 hG (B.map i) νT hJ hspan
  have hνcomp : CommGroupScheme.groupHom νT ≫ B.map i =
      CommGroupScheme.groupHom ν ≫ d'.splitInclusion := by
    rw [← hs, ← Category.assoc]
    change CommGroupScheme.groupHom (νT ≫ s.hom) ≫ d'.splitInclusion = _
    simp [νT]
  refine ⟨C₁, c, f, hc, hC₁, hf, d', e', ν, ν₁, ν₃, m, m₁, m₃, hcart', hm, hm₁, hm₃,
    hν, ?_, ?_, ?_⟩
  · simpa only [Finset.mem_singleton] using hν₁
  · simpa only [Finset.mem_singleton] using hν₃
  · rw [← hνcomp, ← hZ]
    exact hrepE

end Langlands.GroupScheme
