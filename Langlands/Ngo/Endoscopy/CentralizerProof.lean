import Langlands.Ngo.Endoscopy.Centralizer
import Langlands.GroupScheme.FieldFixedSubgroupRepresentabilityProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Torus.MultiplicativeTypeSubgroups
import Langlands.GroupScheme.Torus.MultiplicativeTypeCentralizerReductiveProof
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.Cartan.LieInduction
import Langlands.GroupScheme.Lie.WeightImagePullback
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.RootDatumSubgroupCoroots
import Langlands.GroupScheme.Reductive.SplitIsomorphismProof

/-! # The neutral centralizer of a point in the complex dual torus -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace DualCentralizer

universe u

variable {k : Type u} [Field k] {G C : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
  (s : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ T.X) (j : C ⟶ G)

theorem torus_le : SubgroupFunctor.range i ≤ G.pointCentralizer (s ≫ i.hom.hom) := by
  intro U x hx
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [mem_pointCentralizer, ← Category.assoc, ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

/-- The centralizer of the full centralizer is a closed subgroup of the torus.
It contains the original section, so centralizing it recovers the full centralizer. -/
theorem exists_multiplicative (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hr : (G.pointCentralizer (s ≫ i.hom.hom)).IsRepresentedBy j)
    (ha : IsAffineHom C.X.hom) :
    ∃ (H : CommGroupScheme (Spec (CommRingCat.of k))) (p : H.toGrp ⟶ G),
      IsMultiplicativeType H.toGrp ∧ (torusCentralizer p).IsRepresentedBy j := by
  obtain ⟨H, p, hp, hpcl⟩ := fieldFixedSubgroupRepresentability k C G ha
    (AutomorphicAction.conjugation j)
  have hsub : SubgroupFunctor.range p ≤ SubgroupFunctor.range i := by
    rw [hp.2, ← maximalTorusCentralizer k G hG T i hi]
    intro U x hx V f t
    have ht := torus_le i s V (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩)
    rw [← hr.2] at ht
    obtain ⟨c, hc⟩ := SubgroupFunctor.mem_range.mp ht
    have h := hx V f c
    rw [AutomorphicAction.conjugation_act, hc, mul_inv_eq_iff_eq_mul] at h
    exact h.symm
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have hir : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨Over.mono_of_mono_left _, rfl⟩
  let q := hir.factorHom p hsub
  have hq : IsClosedSubgroup q := IsClosedSubgroup.of_comp hi.2.1
    (by rw [show q ≫ i = p from hir.factorHom_comp p hsub]; exact hpcl)
  have : IsClosedImmersion q.hom.hom.left := hq
  have : Mono q.hom.hom := Over.mono_of_mono_left _
  let H' : CommGroupScheme (Spec (CommRingCat.of k)) :=
    { toGrp := H, comm := isCommMonObj_of_mono q }
  refine ⟨H', p, hi.1.isMultiplicativeType.of_isClosedSubgroup q hq, hr.1, le_antisymm ?_ ?_⟩
  · intro U x hx V f y
    obtain ⟨c, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ p.hom.hom ∈ (AutomorphicAction.conjugation j).fixedSubgroup.carrier V := by
      rw [← hp.2]
      exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    have h := hy V (𝟙 V) (f ≫ c)
    rw [AutomorphicAction.conjugation_act, Category.id_comp, Category.assoc,
      mul_inv_eq_iff_eq_mul] at h
    exact h
  · have hs : s ≫ i.hom.hom ∈ (AutomorphicAction.conjugation j).fixedSubgroup.carrier _ := by
      intro V f c
      have hc : c ≫ j.hom.hom ∈ (G.pointCentralizer (s ≫ i.hom.hom)).carrier V := by
        rw [← hr.2]
        exact SubgroupFunctor.mem_range.mpr ⟨c, rfl⟩
      rw [AutomorphicAction.conjugation_act, mul_inv_eq_iff_eq_mul, toUnit_unique f (toUnit V)]
      exact (mem_pointCentralizer _ _ _).mp hc
    rw [← hp.2] at hs
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hs
    rw [hr.2]
    intro U x hx
    rw [mem_pointCentralizer, ← hy, ← Category.assoc]
    simpa only [Category.id_comp] using (hx U (𝟙 U) (toUnit U ≫ y)).eq

/-- A split maximal torus factors through the neutral component of the
centralizer of any of its sections. -/
theorem structure_of_centralizer (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus T.toGrp)
    (hr : (G.pointCentralizer (s ≫ i.hom.hom)).IsRepresentedBy j) (hj : IsClosedSubgroup j) :
    ∃ hs : Smooth C.X.hom, ∃ ha : IsAffineHom C.X.hom,
      letI := hs
      letI := ha
      IsConnectedReductive (identityComponent C) ∧
      ∃ t : T.toGrp ⟶ identityComponent C, t ≫ identityComponentι C ≫ j = i := by
  have := hG.isAffineHom
  have : IsClosedImmersion j.hom.hom.left := hj
  have ha : IsAffineHom C.X.hom := by
    have h : IsAffineHom (j.hom.hom.left ≫ G.X.hom) := inferInstance
    simpa only [Over.w] using h
  obtain ⟨H, p, hH, hr'⟩ := exists_multiplicative i s j hG hi hr ha
  obtain ⟨hs, hred⟩ := multiplicativeTypeCentralizerReductive k G hG H p hH C j hr' hj
  obtain ⟨t, ht, -⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus C hT
    (hr.factorHom i (torus_le i s))
  exact ⟨hs, ha, hred, t, by rw [← Category.assoc, ht, hr.factorHom_comp]⟩

open Opposite

/-- A character takes value one at a section precisely when the composite
section of the multiplicative group is trivial. -/
theorem value_eq_one (χ : characterLattice T) :
    Lie.characterValue (A := k) χ (toUnit _ ≫ s) = 1 ↔
      s ≫ (CommGroupScheme.groupHom χ).hom.hom = 1 := by
  let U := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  let f : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ U := Over.homMk (𝟙 _) (by
    change (𝟙 (Spec (CommRingCat.of k))) ≫ Spec.map (𝟙 _) = 𝟙 _
    simp)
  have hf : f ≫ toUnit U = 𝟙 _ := toUnit_unique _ _
  rw [Lie.characterValue, map_eq_one_iff _ (MulEquiv.injective _)]
  change (toUnit U ≫ s) ≫ (CommGroupScheme.groupHom χ).hom.hom = 1 ↔ _
  rw [Category.assoc]
  constructor
  · intro h
    simpa only [← Category.assoc, hf, Category.id_comp, MonObj.comp_one] using
      congrArg (fun g => f ≫ g) h
  · intro h
    rw [h, MonObj.comp_one]

variable [IsAffineHom G.X.hom]

/-- For a nonzero weight vector, the dual-number point commutes with the
section if and only if its weight evaluates to one. -/
theorem weight_fixed_iff (χ : characterLattice T) (X : Additive (lieKernel G k))
    (hX : X ∈ weightSpace i χ) (hne : X ≠ 0) :
    X ∈ (G.pointCentralizer (s ≫ i.hom.hom)).lie k ↔
      s ≫ (CommGroupScheme.groupHom χ).hom.hom = 1 := by
  let t : Lie.AffinePoints T.toGrp k := toUnit _ ≫ s
  have hid : lieKernelMapLinear G (Algebra.ofId (CommRingCat.of k) k) X = X := by
    apply Additive.toMul.injective
    rw [lieKernelMapLinear_toMul]
    have h : Algebra.ofId (CommRingCat.of k) k = AlgHom.id (CommRingCat.of k) k := by ext
    rw [h, lieKernelMap_id]
  have hχ := hX k t
  rw [hid] at hχ
  have hc : Lie.constant G (t ≫ i.hom.hom) = toUnit _ ≫ s ≫ i.hom.hom := by
    rw [Lie.constant, Lie.affineMap_apply, show t = toUnit _ ≫ s from rfl,
      Category.assoc, ← Category.assoc _ (toUnit _) (s ≫ i.hom.hom), toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  have he : X ∈ (G.pointCentralizer (s ≫ i.hom.hom)).lie k ↔
      adjoint G k (t ≫ i.hom.hom) X = X := by
    rw [SubgroupFunctor.mem_lie, mem_pointCentralizer, ← Additive.toMul.injective.eq_iff,
      ← Subtype.val_injective.eq_iff, adjoint_val, hc, mul_inv_eq_iff_eq_mul, eq_comm]
  rw [he, hχ, ← value_eq_one s χ]
  change (Lie.characterValue χ t : k) • X = X ↔ Lie.characterValue χ t = 1
  constructor
  · intro h
    apply Units.ext
    exact (smul_left_injective k hne) (h.trans (one_smul k X).symm)
  · intro h
    rw [h, Units.val_one, one_smul]

/-- Recover the root support in any subgroup with the tangent image of
the centralizer and the same torus. -/
theorem root_support {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    (p : H ⟶ G) [Mono p.hom.hom] (t : T.toGrp ⟶ H) (ht : t ≫ p = i)
    (hlie : (G.pointCentralizer (s ≫ i.hom.hom)).lie k =
      LinearMap.range (Lie.targetMapLinear p k)) :
    roots t = {χ ∈ roots i | s ≫ (CommGroupScheme.groupHom χ).hom.hom = 1} := by
  subst i
  ext χ
  constructor
  · intro h
    refine ⟨roots_subset_comp p t h, ?_⟩
    obtain ⟨Y, hY, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
    have hne : Lie.targetMapLinear p k Y ≠ 0 := by
      intro h0
      exact hY0 (Lie.targetMapLinear_injective p k (h0.trans (map_zero _).symm))
    apply (weight_fixed_iff (t ≫ p) s χ _ (lieKernelHomLinear_mem_weightSpace p t χ hY) hne).mp
    rw [hlie]
    exact ⟨Y, rfl⟩
  · rintro ⟨⟨hne, hχ⟩, he⟩
    obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
    have h := (weight_fixed_iff (t ≫ p) s χ X hX hX0).mpr he
    rw [hlie] at h
    obtain ⟨Y, rfl⟩ := h
    have hY := (lieKernelHomLinear_mem_weightSpace_iff p t χ Y).mp hX
    refine ⟨hne, fun hbot => hX0 ?_⟩
    rw [hbot, Submodule.mem_bot] at hY
    rw [hY, map_zero]

/-- Split classification on the common torus. The supplied group has precisely
the roots trivial on the section, with their ambient coroots. -/
theorem iso_of_support (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus T.toGrp)
    {J : Type u} (P : RootDatum J (characterLattice T) (cocharacterLattice T))
    (hP : IsRootDatumOf i P)
    {B H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom B.X.hom] [IsAffineHom H.X.hom]
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H)
    (v : T.toGrp ⟶ B) (hv : IsMaximalTorus v)
    {L : Type u} (Q : RootDatum L (characterLattice T) (cocharacterLattice T))
    (hQ : IsRootDatumOf v Q)
    (hroots : Set.range Q.root = {χ ∈ roots i | s ≫ (CommGroupScheme.groupHom χ).hom.hom = 1})
    (hmatch : ∀ l, ∃ a, P.root a = Q.root l ∧ P.coroot a = Q.coroot l)
    (p : H ⟶ G) (hp : IsClosedSubgroup p) (t : T.toGrp ⟶ H) (ht : t ≫ p = i)
    (hlie : (G.pointCentralizer (s ≫ i.hom.hom)).lie k =
      LinearMap.range (Lie.targetMapLinear p k)) :
    ∃ e : B ≅ H, v ≫ e.hom = t := by
  have hmt : IsMaximalTorus t := IsMaximalTorus.of_comp hp (ht ▸ hi)
  have : IsClosedImmersion p.hom.hom.left := hp
  have : Mono p.hom.hom := Over.mono_of_mono_left _
  obtain ⟨K, _, R, hR, -⟩ := rootDatumExistence k H hH T hT t hmt
  have heq : Set.range Q.root = Set.range R.root := by
    rw [hR.2.1, root_support i s p t ht hlie, hroots]
  let e : L ≃ K := (Equiv.ofInjective Q.root Q.root.injective).trans
    ((Set.equivOfEq heq).trans (Equiv.ofInjective R.root R.root.injective).symm)
  have he (l : L) : R.root (e l) = Q.root l :=
    congrArg Subtype.val ((Equiv.ofInjective R.root R.root.injective).apply_symm_apply
      ((Set.equivOfEq heq) ((Equiv.ofInjective Q.root Q.root.injective) l)))
  refine splitCommonTorusIsomorphism k B H hB hH T hT v t hv hmt L K Q R hQ hR e (funext he) ?_
  have := hG.smooth
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : Finite (weylImage i) := splitTorusWeylImageFinite k G T hT i hi.2.1
  funext l
  obtain ⟨a, ha, ha'⟩ := hmatch l
  exact (hP.coroot_eq_of_comp_of_finite_weylImage i t p ht hR
    (ha.trans (he l).symm)).symm.trans ha'

variable (D : BasedDatum.{0,0,0}) (κ : DualTorus D)

/-- Evaluation on the pinned torus agrees with the abstract dual torus point. -/
theorem section_trivial (y : D.Y) :
    dualTorusSections D κ ≫ (CommGroupScheme.groupHom (charOf ℂ y)).hom.hom = 1 ↔
      κ (Multiplicative.ofAdd y) = 1 := by
  let e := Units.mapEquiv
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm.toMulEquiv
  rw [← map_eq_one_iff (Gm.pointsEquiv (Spec (CommRingCat.of ℂ))
    (𝟙_ (Over (Spec (CommRingCat.of ℂ))))) (MulEquiv.injective _), gmPoints_charOf]
  simp only [dualTorusSections, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact map_eq_one_iff e e.injective

/-- Passing to the dual exchanges roots with coroots, and the subsystem
retains exactly the indices with trivial character on the given section. -/
theorem selected_range :
    Set.range (chevDatum ℂ (kappaRootDatum D κ).flip).root =
      {χ ∈ Set.range (chevDatum ℂ D.datum.flip).root |
        dualTorusSections D κ ≫ (CommGroupScheme.groupHom χ).hom.hom = 1} := by
  ext χ
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨⟨l.val, rfl⟩, ?_⟩
    rw [chevDatum_root]
    exact (section_trivial D κ (D.datum.coroot l.val)).mpr l.property
  · rintro ⟨⟨a, rfl⟩, ha⟩
    rw [chevDatum_root] at ha
    exact ⟨⟨a, (section_trivial D κ (D.datum.coroot a)).mp ha⟩, rfl⟩

end DualCentralizer

open DualCentralizer in
/-- The complex dual of the selected subsystem is the neutral centralizer,
with the identity on the common dual torus. -/
theorem dualCentralizerStatement : DualCentralizerStatement := by
  intro D κ b _ C j hr hj
  let i := dualTorusInclusion D
  let v := dualTorusInclusion (kappaDatum D κ b)
  let s := dualTorusSections D κ
  let A := splitPinning (dualDatum D) ℂ
  let B := splitPinning (dualDatum (kappaDatum D κ b)) ℂ
  have hG : IsConnectedReductive (complexDual D) := A.isConnectedReductive
  have hB : IsConnectedReductive (complexDual (kappaDatum D κ b)) := B.isConnectedReductive
  have hi : IsMaximalTorus i := A.isMaximalTorus
  have hv : IsMaximalTorus v := B.isMaximalTorus
  have hT : IsSplitTorus (Tk (X := D.Y) ℂ).toGrp := A.isSplitTorus
  have := hG.isAffineHom
  have := hB.isAffineHom
  have hP : IsRootDatumOf i (chevDatum ℂ D.datum.flip) := A.isRootDatum
  have hQ : IsRootDatumOf v (chevDatum ℂ (kappaRootDatum D κ).flip) := B.isRootDatum
  obtain ⟨hs, ha, hred, t, ht⟩ := structure_of_centralizer i s j hG hi hT hr hj
  have := hred.isAffineHom
  have hroots := selected_range D κ
  rw [hP.2.1] at hroots
  obtain ⟨e, he⟩ := iso_of_support i s hG hi hT _ hP hB hred v hv _ hQ hroots
    (fun l => ⟨l.val, rfl, rfl⟩) (identityComponentι C ≫ j)
    ((IdentityComponent.isClosedSubgroup_identityComponentι C).comp hj) t ht
    (hr.lie_eq_range_identityComponent ℂ)
  refine ⟨hs, ha, hred, e, ?_⟩
  exact (Category.assoc v e.hom (identityComponentι C ≫ j)).symm.trans
    ((congrArg (fun f => f ≫ (identityComponentι C ≫ j)) he).trans ht)

end Langlands.Ngo
