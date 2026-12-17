import Langlands.Ngo.Hitchin.FirstJetStatement
import Langlands.AlgebraicGeometry.Modules.FaithfullyFlatPullbackDescent
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import WeilConjectures.AlgebraicGeometry.ClosedImmersionUnitKernel
import WeilConjectures.AlgebraicGeometry.Hilbert.Curve
import WeilConjectures.AlgebraicGeometry.FiniteOverField
import WeilConjectures.AlgebraicGeometry.Cohomology.DualityPairing
import WeilConjectures.AlgebraicGeometry.Cohomology.AcyclicResolution
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Interpolating Hitchin coefficients on subschemes of length at most two

The proof of `Langlands.Ngo.Hitchin.firstJet` uses a connected component of the
splitting cover to test the vanishing of the Serre dual obstruction.
-/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.Ngo.Hitchin.FirstJet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

section Curve
variable [X.Over (Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

/-- A nonzero functional on a positive line would have a zero divisor of negative degree. -/
lemma noFunctional [IsIntegral X] (L : X.Modules) [L.IsInvertible]
    (hd : 0 < L.degree k) : Subsingleton (L ⟶ 𝟙_ X.Modules) := by
  suffices ∀ s : L ⟶ 𝟙_ X.Modules, s = 0 from ⟨fun a b => (this a).trans (this b).symm⟩
  intro s
  by_contra hs
  have := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (.of k))
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible L
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ X.Modules)
  have hJ : s.zeroLocus.IsInvertible :=
    (Scheme.Modules.Hom.isLocallyPrincipal_zeroLocus s).isInvertible
      fun h => hs ((Scheme.Modules.Hom.zeroLocus_eq_bot_iff s).mp h)
  obtain ⟨e⟩ := Scheme.Modules.Hom.nonempty_iso_dual_toModules_tensorObj s hJ
  have hD := hJ.degree_dual_toModules (k := k)
  have h := Scheme.Modules.degree_congr k e
  have hu : Scheme.Modules.degree k (𝟙_ X.Modules) = 0 := Scheme.Modules.degree_unit k
  have := hJ.isInvertible_toModules
  rw [hu, Scheme.Modules.degree_tensorObj, hD] at h
  omega

lemma positivePullback [IsIntegral X] [Scheme.GlobalSectionsBijective k X]
    (p : Y ⟶ X) [IsIntegral Y] [IsFinite p] [Etale p] [Surjective p]
    (L : X.Modules) [L.IsInvertible] (hd : 0 < L.degree k) :
    letI : Y.Over (Spec (.of k)) := ⟨p ≫ X ↘ Spec (.of k)⟩
    0 < ((Scheme.Modules.pullback p).obj L).degree k := by
  let f := X ↘ Spec (.of k)
  have hdim : topologicalKrullDim X = 1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension f 1
  have hdim' := p.topologicalKrullDim_eq_of_surjective.trans hdim
  have hr : 0 < p.finrank (genericPoint X) := by
    rw [p.finrank_eq_fiberDegree]
    obtain ⟨y, hy⟩ := p.surjective (genericPoint X)
    rw [← hy]
    have : Nonempty (p.fiber (p y)) := ⟨p.asFiber y⟩
    exact (p.fiberToSpecResidueField (p y)).finrankΓ_pos_of_isFinite
  have ha := Scheme.isAmple_of_degree_pos (k := k) L hd
  have he := Scheme.Hom.degree_pullback (p ≫ f) f p rfl L ha
  rw [Scheme.Hom.degree_eq_degree_of_topologicalKrullDim_eq_one _ hdim',
      Scheme.Hom.degree_eq_degree_of_topologicalKrullDim_eq_one _ hdim] at he
  exact he.symm ▸ mul_pos (Int.natCast_pos.mpr hr) hd

end Curve

abbrev Free (X : Scheme.{u}) (r : ℕ) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin r))

/-- A nonempty connected component still covers the connected base. -/
lemma connectedSplit [IsLocallyNoetherian X] [ConnectedSpace X]
    (E : X.Modules) (r : ℕ) (p : Y ⟶ X) [IsFinite p] [Etale p] [Surjective p]
    (e : (Scheme.Modules.pullback p).obj E ≅ Free Y r) :
    ∃ (V : Scheme.{u}) (q : V ⟶ X), ConnectedSpace V ∧ IsFinite q ∧ Etale q ∧
      Surjective q ∧ Nonempty ((Scheme.Modules.pullback q).obj E ≅ Free V r) := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨y, _⟩ := p.surjective (Classical.arbitrary X)
  let V := Langlands.AlgebraicGeometry.connectedComponentOpen Y y
  have hcl : IsClosed (V : Set Y) := isClosed_connectedComponent
  have : IsClosedImmersion V.ι := IsClosedImmersion.of_isOpenImmersion V.ι (by simpa using hcl)
  let q := V.ι ≫ p
  have hc : IsClopen (Set.range q) := ⟨q.isClosedMap.isClosed_range, q.isOpenMap.isOpen_range⟩
  have hq : Surjective q := ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))⟩
  refine ⟨V, q, inferInstance, inferInstance, inferInstance, hq, ⟨?_⟩⟩
  have : (Scheme.Modules.pullback V.ι).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction V.ι).isLeftAdjoint
  exact ((Scheme.Modules.pullbackComp V.ι p).app E).symm ≪≫
    (Scheme.Modules.pullback V.ι).mapIso e ≪≫
    (SheafOfModules.mapFreeIso (Scheme.Modules.pullback V.ι) (ULift.{u} (Fin r))
      (Scheme.Modules.pullbackObjUnitIso V.ι).symm).symm

/-- Compare the monoidal product with the sheafification used in the presentation. -/
def tensorIso (L M : X.Modules) : L ⊗ M ≅ Langlands.Scheme.Modules.tensorObj L M :=
  SheafOfModules.tensorObjIsoSheafification (R := X.sheaf) L M

def powerIso (L : X.Modules) (n : ℕ) :
    L.tensorPow n ≅ Langlands.Scheme.Modules.tensorPow L n := by
  induction n with
  | zero => exact Iso.refl _
  | succ n ih => exact (Iso.refl L ⊗ᵢ ih) ≪≫ tensorIso L _

lemma freeTwist (L : X.Modules) [L.IsInvertible] (r : ℕ)
    (h : Subsingleton (L ⟶ 𝟙_ X.Modules)) :
    Subsingleton (Free X r ⊗ L ⟶ 𝟙_ X.Modules) := by
  let F := tensorRight L
  have : F.IsEquivalence := Scheme.Modules.isEquivalence_tensorRight L
  let e : Free X r ⊗ L ≅ ∐ (fun _ : ULift.{u} (Fin r) => L) :=
    PreservesCoproduct.iso F (fun _ : ULift.{u} (Fin r) => 𝟙_ X.Modules) ≪≫
      Sigma.mapIso (fun _ => λ_ L)
  have : Subsingleton ((∐ (fun _ : ULift.{u} (Fin r) => L)) ⟶ 𝟙_ X.Modules) :=
    ⟨fun f g => Sigma.hom_ext f g (fun _ => h.elim _ _)⟩
  exact (Iso.homCongr e (Iso.refl _)).subsingleton

section Curve
variable [X.Over (Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [Scheme.GlobalSectionsBijective k X]

/-- Test a functional after faithfully flat pullback to a connected splitting cover. -/
lemma splitTwist (E L : X.Modules) [L.IsInvertible] (hd : 0 < L.degree k)
    (r : ℕ) (p : Y ⟶ X) [IsFinite p] [Etale p] [Surjective p]
    (e : (Scheme.Modules.pullback p).obj E ≅ Free Y r) :
    Subsingleton (E ⊗ L ⟶ 𝟙_ X.Modules) := by
  have := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (.of k))
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have := IsRegular.of_smooth (X ↘ Spec (.of k))
  have := Scheme.GlobalSectionsBijective.connectedSpace (k := k) (X := X)
  have := IsRegular.isIntegral X
  obtain ⟨V, q, _, _, _, _, ⟨a⟩⟩ := connectedSplit E r p e
  let : V.Over (Spec (.of k)) := ⟨q ≫ X ↘ Spec (.of k)⟩
  have : IsProper (V ↘ Spec (.of k)) := inferInstanceAs (IsProper (q ≫ X ↘ Spec (.of k)))
  have : SmoothOfRelativeDimension 1 (V ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (q ≫ X ↘ Spec (.of k)))
  have : Smooth (V ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have := LocallyOfFiniteType.isLocallyNoetherian (V ↘ Spec (.of k))
  have := IsRegular.of_smooth (V ↘ Spec (.of k))
  have := IsRegular.isIntegral V
  let F := Scheme.Modules.pullback q
  have : F.Faithful := Langlands.AlgebraicGeometry.Modules.faithful_pullback_of_flat_surjective q
  have hz := freeTwist (F.obj L) r (noFunctional _ (positivePullback q L hd))
  obtain ⟨b⟩ := Scheme.Modules.nonempty_pullback_tensorObj_iso q E L
  let c : F.obj (E ⊗ L) ≅ Free V r ⊗ F.obj L := b ≪≫ (a ⊗ᵢ Iso.refl _)
  let d : F.obj (𝟙_ X.Modules) ≅ 𝟙_ V.Modules := Scheme.Modules.pullbackObjUnitIso q
  exact ⟨fun f g => F.map_injective ((Iso.homCongr c d).injective (hz.elim _ _))⟩

omit [Scheme.GlobalSectionsBijective k X] in
include k in
lemma serreVanishing (A : X.Modules) [SheafOfModules.IsFiniteLocallyFree A]
    (h : Subsingleton (A ⟶ (X ↘ Spec (.of k)).relativeDifferentials)) :
    Subsingleton (A.H 1) := by
  let ω := (X ↘ Spec (.of k)).relativeDifferentials
  have := (X ↘ Spec (.of k)).isInvertible_relativeDifferentials
  have := Scheme.Modules.IsInvertible.of_sheafOfModules ω
  have := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation A
  have := SheafOfModules.IsFiniteLocallyFree.isLocallyFree A
  have := SheafOfModules.instIsQuasicoherentOfIsLocallyFree A
  have := Scheme.Modules.finiteDimensional_H_of_isProper (k := k) A 1
  obtain ⟨e⟩ := Scheme.serreDuality (k := k) (X := X) 0 1 rfl
  let B : (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).FullSubcategory :=
    ⟨A, inferInstanceAs (SheafOfModules.IsFiniteLocallyFree A)⟩
  have hdim : Module.finrank k (Module.Dual k (A.H 1)) =
      Scheme.Modules.finrankH k (Aᵛ ⊗ ω) 0 := (e.app (op B)).toLinearEquiv.finrank_eq
  have h₀ : Subsingleton (Scheme.Modules.H (A.homObj ω) 0) :=
    (Scheme.Modules.homObjHZeroAddEquiv A ω).toEquiv.subsingleton
  rw [Subspace.dual_finrank_eq, Scheme.Modules.finrankH_congr k
    (asIso (Scheme.Modules.dualTensorHom A ω))] at hdim
  exact (Module.finrank_zero_iff (R := k)).mp (hdim.trans Module.finrank_zero_of_subsingleton)

/-- The degree bound kills the obstruction to lifting sections of one weighted term. -/
lemma twistedVanishing (J : X.IdealSheafData) (hJ : J.IsInvertible)
    (hl : (J.subschemeι ≫ X ↘ Spec (.of k)).finrankΓ ≤ 2)
    (D : X.Modules) [D.IsInvertible] (hd : 2 * (Scheme.arithmeticGenus k X : ℤ) < D.degree k)
    (E : X.Modules) (r w : ℕ) (hE : Langlands.Scheme.Modules.IsLocallyFreeOfRank E r)
    (hw : 0 < w) (p : Y ⟶ X) [IsFinite p] [Etale p] [Surjective p]
    (e : (Scheme.Modules.pullback p).obj E ≅ Free Y r) :
    Subsingleton ((J.toModules ⊗ Langlands.Scheme.Modules.tensorObj E
      (Langlands.Scheme.Modules.tensorPow D w)).H 1) := by
  let M := Langlands.Scheme.Modules.tensorObj E (Langlands.Scheme.Modules.tensorPow D w)
  let P := J.toModules ⊗ D.tensorPow w
  let ω := (X ↘ Spec (.of k)).relativeDifferentials
  have := (X ↘ Spec (.of k)).isInvertible_relativeDifferentials
  have := Scheme.Modules.IsInvertible.of_sheafOfModules ω
  have := hJ.isInvertible_toModules
  have hpos : 0 < (P ⊗ ωᵛ).degree k := by
    have hj := hJ.degree_dual_toModules (k := k)
    rw [Scheme.Modules.degree_dual] at hj
    unfold P ω
    rw [Scheme.Modules.degree_tensorObj, Scheme.Modules.degree_dual,
      Scheme.degree_relativeDifferentials, Scheme.Modules.degree_tensorObj,
      Scheme.Modules.degree_tensorPow]
    have hmul := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ w by omega)
      (show 0 ≤ D.degree k by omega)
    rw [one_mul] at hmul
    omega
  let a : E ⊗ D.tensorPow w ≅ M := (Iso.refl E ⊗ᵢ powerIso D w) ≪≫ tensorIso E _
  let b : J.toModules ⊗ M ≅ E ⊗ P :=
    (Iso.refl _ ⊗ᵢ a.symm) ≪≫ (α_ _ _ _).symm ≪≫ ((β_ _ _) ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _
  have : SheafOfModules.IsFiniteLocallyFree E := by
    obtain ⟨q, hq, hr⟩ := hE
    exact ⟨q, hq, ⟨fun i => ⟨Finite.of_equiv _ (hr i).some.symm⟩⟩⟩
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible P
  have := Scheme.Modules.IsFiniteLocallyFree.tensorObj E P
  have := SheafOfModules.IsFiniteLocallyFree.of_iso b.symm
  apply serreVanishing (k := k)
  let F := tensorRight ωᵛ
  have : F.IsEquivalence := Scheme.Modules.isEquivalence_tensorRight ωᵛ
  let c := (b ⊗ᵢ Iso.refl ωᵛ) ≪≫ α_ E P ωᵛ
  obtain ⟨d⟩ := Scheme.Modules.nonempty_tensorObj_dual_iso_unit ω
  have hz := splitTwist E (P ⊗ ωᵛ) hpos r p e
  exact ⟨fun f g => F.map_injective ((Iso.homCongr c d).injective (hz.elim _ _))⟩

end Curve

lemma divisor (π : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 π]
    (R : Type u) [CommRing R] [Algebra k R] [Module.Finite k R] (hl : Module.finrank k R ≤ 2)
    (j : Spec (.of R) ⟶ X) [IsClosedImmersion j]
    (hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    j.ker.IsInvertible ∧ (j.ker.subschemeι ≫ π).finrankΓ ≤ 2 := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have he : j.imageι ≫ π = inv j.toImage ≫ f := by
    rw [← cancel_epi j.toImage, IsIso.hom_inv_id_assoc, ← Category.assoc,
      Scheme.Hom.toImage_imageι, hj]
  have hfin : IsFinite (j.ker.subschemeι ≫ π) := by
    change IsFinite (j.imageι ≫ π)
    rw [he]
    infer_instance
  refine ⟨Scheme.IdealSheafData.isInvertible_of_isFinite_of_flat π hfin inferInstance
    inferInstance, ?_⟩
  have hlen := Scheme.Hom.finrankΓ_eq_of_iso (j.imageι ≫ π) f (asIso j.toImage).symm
    (Iso.refl _) (by simpa using he.symm)
  exact hlen.trans_le ((Scheme.Hom.finrankΓ_SpecMap k R).trans_le hl)

/-- Pass vanishing to the image of ideal multiplication using the vanishing of `H²`,
then lift sections across the unit of the pullback adjunction. -/
lemma unitSurjective [IsNoetherian X] (hdim : topologicalKrullDim X ≤ 1)
    (j : Y ⟶ X) [IsClosedImmersion j] (M : X.Modules)
    (h : Subsingleton ((j.ker.toModules ⊗ M).H 1)) :
    Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).app ⊤).hom := by
  let μ := j.ker.toModulesι ▷ M ≫ (λ_ M).hom
  let adj := Classical.choice (Scheme.Modules.nonempty_tensorPullbackAdjunction j)
  obtain ⟨he, w, ⟨hk⟩⟩ := Scheme.Modules.closedImmersion_unit_kernel j M
  let T := ShortComplex.kernelSequence (factorThruImage μ)
  have ht : T.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _)
    inferInstance (inferInstanceAs (Epi (factorThruImage μ)))
  have : Subsingleton (T.X₁.H (1 + 1)) :=
    Scheme.Modules.subsingleton_H_of_topologicalKrullDim_lt _ (hdim.trans_lt (by decide))
  have him : Subsingleton ((image μ).H 1) := by
    have hs := Scheme.Modules.H.surjective_map_g ht 1
    constructor
    intro a b
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    exact congrArg _ (h.elim x y)
  let S := ShortComplex.mk (image.ι μ) (adj.unit.app M) w
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S hk)
    (inferInstanceAs (Mono (image.ι μ))) he
  have : Subsingleton (S.X₁.H 1) := him
  have hg := Scheme.Modules.surjective_app_g_of_subsingleton hs
  let adj' := Scheme.Modules.pullbackPushforwardAdjunction j
  let e := (Scheme.Modules.pushforward j).mapIso ((Adjunction.leftAdjointUniq adj adj').app M)
  rw [← Adjunction.unit_leftAdjointUniq_hom_app adj adj' M]
  intro t
  obtain ⟨s, hs'⟩ := hg (e.inv.app ⊤ t)
  refine ⟨s, ?_⟩
  change e.hom.app ⊤ ((S.g.app ⊤).hom s) = t
  rw [hs']
  change (e.inv ≫ e.hom).app ⊤ t = t
  rw [e.inv_hom_id]
  rfl

open Langlands.Scheme.Modules in
lemma restriction [IsNoetherian X] (hdim : topologicalKrullDim X ≤ 1)
    (j : Y ⟶ X) [IsClosedImmersion j] (M : X.Modules)
    (h : Subsingleton ((j.ker.toModules ⊗ M).H 1)) :
    Function.Surjective (PulledSection.map M
      (Over.homMk j (by simp) : Over.mk j ⟶ Over.mk (𝟙 X))) := by
  intro t
  obtain ⟨s, hs⟩ := unitSurjective hdim j M h t
  refine ⟨sectionPullbackLE (𝟙 X) M (U := ⊤) (V := ⊤) le_rfl s, ?_⟩
  change ((Scheme.Modules.pullbackCongr (Category.comp_id j)).hom.app M).app ⊤
    (((Scheme.Modules.pullbackComp j (𝟙 X)).hom.app M).app ⊤
      (sectionPullbackLE j _ (U := ⊤) (V := ⊤) le_rfl
        (sectionPullbackLE (𝟙 X) M (U := ⊤) (V := ⊤) le_rfl s))) = t
  rw [pullbackComp_hom_sectionPullbackLE j (𝟙 X) M (W := ⊤) (U := ⊤) (V := ⊤)
      le_rfl le_rfl le_rfl s,
    pullbackCongr_hom_sectionPullbackLE (Category.comp_id j) M (U := ⊤) (V := ⊤)
      le_rfl le_rfl s]
  exact (sectionPullbackLE_self j M ⊤ s).trans hs

end Langlands.Ngo.Hitchin.FirstJet

namespace Langlands.Ngo.Hitchin

/-- Sections of the coefficient scheme interpolate every closed subscheme of length at
most two for `deg D > 2g`, including first infinitesimal neighbourhoods of rational points. -/
theorem firstJet : FirstJetStatement.{u} := by
  intro k _ X _ _ _ D hd C hC R _ _ _ hl j _ hj y
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) :=
    ‹SmoothOfRelativeDimension 1 X.hom›
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  have := Curve.constants X
  have := Scheme.GlobalSectionsBijective.connectedSpace (k := k) (X := X.left)
  have := Curve.invertible X D
  have := isNoetherian_of_locallyOfFiniteType X.hom
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom 1
  obtain ⟨hJ, hlen⟩ := FirstJet.divisor X.hom R hl j hj
  obtain ⟨I, _, E, r, w, hE, hw, ⟨Y, p, _, _, _, e⟩, ⟨L⟩⟩ := hC
  let g : Over.mk j ⟶ Over.mk (𝟙 X.left) := Over.homMk j (by simp)
  let M := fun i => Langlands.Scheme.Modules.tensorObj (E i)
    (Langlands.Scheme.Modules.tensorPow D.obj (w i))
  have surj (i : I) := FirstJet.restriction hdim.le j (M i)
    (FirstJet.twistedVanishing (k := k) j.ker hJ hlen D.obj hd (E i) (r i) (w i)
      (hE i) (hw i) p (e i).some)
  choose s hs using fun i => surj i (L.equiv (Over.mk j) y i)
  refine ⟨(L.equiv (Over.mk (𝟙 X.left))).symm s, (L.equiv _).injective ?_⟩
  funext i
  rw [L.natural g, Equiv.apply_symm_apply]
  exact hs i

end Langlands.Ngo.Hitchin
