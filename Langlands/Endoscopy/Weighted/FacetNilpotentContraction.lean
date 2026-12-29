import Langlands.Algebra.NilpotentAdjointEulerElement
import Langlands.Endoscopy.Weighted.EigenvectorContraction
import Langlands.Endoscopy.Weighted.WaldspurgerCorootLength
import Langlands.GroupScheme.Reductive.SplitKillingForm
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.UnipotentUnipotenceProof
import Langlands.GroupScheme.Lie.SemisimpleNilpotentMatrix
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Rational.SmallSplitRankNormOneMap
import Langlands.GroupScheme.Lie.DynamicPointCount
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # Contraction detected by a faithful differential in good characteristic -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.Facet.NilpotentContraction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

section Algebra

open LieAlgebra Langlands.Algebra Langlands.Algebra.WeightKilling

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An injective representation reflects nilpotence of the adjoint action. -/
private theorem nilpotent_ad {A : Type*} [Ring A] [Algebra K A]
    (f : L →ₗ⁅K⁆ A) (hf : Function.Injective f) {X : L} (hX : IsNilpotent (f X)) :
    IsNilpotent (ad K L X) := by
  obtain ⟨m, hm⟩ := ad_nilpotent_of_nilpotent (R := K) hX
  have hpow (Y : L) (n : ℕ) : f ((ad K L X ^ n) Y) = (ad K A (f X) ^ n) (f Y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        ad_apply, ad_apply, LieHom.map_lie, ih]
  refine ⟨m, LinearMap.ext fun Y => hf ?_⟩
  rw [hpow, hm, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- The Euler relation modulo the center yields an actual eigenvector differing
from the given element by a central summand. -/
private theorem euler_mod_center [FiniteDimensional K L] [IsKilling K (L ⧸ LieAlgebra.center K L)]
    {X : L} (hX : IsNilpotent (ad K L X)) :
    ∃ D Y : L, Y - X ∈ LieAlgebra.center K L ∧ ⁅D, Y⁆ = (2 : K) • Y := by
  let π := centerQuotientLieHom (K := K) (L := L)
  have hq : IsNilpotent (ad K _ (π X)) := by
    obtain ⟨m, hm⟩ := hX
    refine ⟨m, LinearMap.ext fun z => ?_⟩
    obtain ⟨y, rfl⟩ := centerQuotientLieHom_surjective (K := K) (L := L) z
    rw [← centerQuotientLieHom_ad_pow, hm, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  obtain ⟨d, hd⟩ := Langlands.exists_lie_eq_of_isNilpotent_ad (π X) hq
  obtain ⟨D, rfl⟩ := centerQuotientLieHom_surjective (K := K) (L := L) d
  have hZ : ⁅D, X⁆ - X ∈ LieAlgebra.center K L := by
    rw [← centerQuotientLieHom_eq_zero_iff, map_sub, LieHom.map_lie, hd, sub_self]
  refine ⟨(2 : K) • D, ⁅D, X⁆, hZ, ?_⟩
  have h : ⁅D, ⁅D, X⁆ - X⁆ = 0 := hZ D
  rw [lie_sub, sub_eq_zero] at h
  rw [smul_lie, h]

end Algebra

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} {n : ℕ}

local notation "L" => Additive (lieKernel G k)

/-- A contracted vector lies in the Lie algebra of a unipotent subgroup. -/
private theorem nilpotent_of_contracted (ρ : MatrixRepresentation G (Fin n))
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (X : L)
    (hX : X ∈ Geometry.Building.cocharacterPositiveLie ν) :
    IsNilpotent (ρ.kernelDifferential k X) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hrep := Dynamic.Affine.isRepresentedBy_unipotentHom ν
  have hU := dynamicUnipotentUnipotence k G ν _ _ hrep
  have : IsClosedImmersion (Dynamic.Affine.unipotentHom ν).hom.hom.left :=
    Dynamic.Affine.isClosedSubgroup_unipotentHom ν
  have : IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom := by
    rw [← Over.w (Dynamic.Affine.unipotentHom ν).hom.hom]
    infer_instance
  rw [Geometry.Building.cocharacterPositiveLie_eq_iSup_succ] at hX
  have hx : X ∈ (Dynamic.unipotent ν).lie k := (dynamicLie k G ν X.toMul).2.2.mpr hX
  rw [SubgroupFunctor.lie_eq_range _ k _ hrep] at hx
  obtain ⟨s, rfl⟩ := hx
  change IsNilpotent (ρ.tangentMatrix k (Lie.targetMap (Dynamic.Affine.unipotentHom ν) k s.toMul))
  rw [← MatrixRepresentation.tangentMatrix_restrict]
  exact MatrixRepresentation.isNilpotent_tangentMatrix_of_isUnipotent hU _ k _

omit [LocallyOfFiniteType G.X.hom] in
/-- A vector in the torus tangent space with nilpotent image is zero. -/
private theorem eq_zero_of_zero_weight (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    (ρ : MatrixRepresentation G (Fin n)) (hρ : Function.Injective (ρ.kernelDifferential k))
    {X : L} (hw : X ∈ weightSpace i 0) (hn : IsNilpotent (ρ.kernelDifferential k X)) :
    X = 0 := by
  have : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have hx := AbsoluteBorelOvergroup.weightSpace_zero_le_tangentSubmodule hG hT i hi le_rfl hw
  rw [RelativeRoot.tangentSubmodule_range] at hx
  obtain ⟨ξ, rfl⟩ := hx
  have hs := (Lie.isSemisimpleElement_of_isSplitTorus hT ξ.toMul).map i n ρ
  apply hρ
  rw [map_zero]
  exact hs.eq_zero_of_isNilpotent hn

/-- A central vector has no root component. Indeed, each root coroot acts by
the nonzero scalar two on its own root space. -/
private theorem zero_weight_of_central (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G)
    {J : Type u} (P : RootDatum J (characterLattice T) (cocharacterLattice T))
    (hP : IsRootDatumOf i P) (h2 : (2 : k) ≠ 0) {X : L}
    (hc : X ∈ LieAlgebra.center k L) : X ∈ weightSpace i 0 := by
  classical
  let W := weightSpace i
  have hI := isInternal_weightSpace_of_isSplitTorus k G T hT i
  have htop : X ∈ ⨆ χ, W χ := hI.submodule_iSup_eq_top.ge Submodule.mem_top
  obtain ⟨f, hf, hfSum⟩ := (Submodule.mem_iSup_iff_exists_finsupp W X).mp htop
  have hSum : ∑ χ ∈ f.support, f χ = X := hfSum
  rw [← hSum]
  refine Submodule.sum_mem _ fun χ hχ => ?_
  by_cases h0 : χ = 0
  · subst χ
    exact hf 0
  have hne := Finsupp.mem_support_iff.mp hχ
  have hr : χ ∈ roots i := by
    refine ⟨h0, fun h => hne ?_⟩
    simpa only [Submodule.mem_bot] using h.le (hf χ)
  rw [← hP.2.1] at hr
  obtain ⟨j, rfl⟩ := hr
  let H := cocharacterLieVector (CommGroupScheme.groupHom (P.coroot j) ≫ i)
  let v := fun a : characterLattice T => (latticePairing T a (P.coroot j) : k)
  have hsum : ∑ a ∈ f.support, v a • f a = ∑ _a ∈ f.support, (0 : L) := by
    calc
      _ = ∑ a ∈ f.support, ⁅H, f a⁆ := Finset.sum_congr rfl fun a _ =>
        (lie_cocharacterLieVector_of_mem_torusWeight i (P.coroot j) a (hf a)).symm
      _ = ⁅H, X⁆ := by rw [← lie_sum, hSum]
      _ = _ := by rw [Finset.sum_const_zero]; exact hc H
  have heq := (iSupIndep_iff_finsetSum_eq_imp_eq W).mp hI.submodule_iSupIndep f.support
    (fun a => v a • f a) (fun _ => (0 : L))
    (fun a _ => ⟨(W a).smul_mem _ (hf a), (W a).zero_mem⟩) hsum (P.root j) hχ
  have hv : v (P.root j) = 2 := by
    unfold v
    rw [SplitKillingForm.latticePairing_root_coroot hP, RootPairing.pairing_same]
    norm_num
  rw [hv] at heq
  have : Module.IsTorsionFree k L := DivisionSemiring.to_moduleIsTorsionFree
  exact False.elim (hne ((smul_eq_zero.mp heq).resolve_left h2))

/-- In good characteristic a nilpotent tangent matrix in a representation with
injective differential suffices for contraction. The rank bound is measured
on the character lattice of the pinned torus. -/
theorem of_nilpotent_differential [IsAlgClosed k] (p : SplitPinning G)
    {N : ℕ} (hg : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ (characterLattice p.torus) ≤ N)
    (ρ : MatrixRepresentation G (Fin n)) (hρ : Function.Injective (ρ.kernelDifferential k))
    {X : L} (hx : IsNilpotent (ρ.kernelDifferential k X)) :
    ∃ ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G,
      X ∈ Geometry.Building.cocharacterPositiveLie ν := by
  classical
  have hG := p.isConnectedReductive
  have hT := p.isSplitTorus
  have hi := p.isMaximalTorus
  have hP := p.isRootDatum
  have heq {Z : L} := eq_zero_of_zero_weight hG hT p.inclusion hi ρ hρ (X := Z)
  rcases isEmpty_or_nonempty p.rootIndex with hempty | hne
  · have hI := isInternal_weightSpace_of_isSplitTorus k G p.torus hT p.inclusion
    have hle : (⨆ χ, weightSpace p.inclusion χ) ≤ weightSpace p.inclusion 0 := by
      refine iSup_le fun χ => ?_
      by_cases h0 : χ = 0
      · rw [h0]
      by_cases hb : weightSpace p.inclusion χ = ⊥
      · exact hb.le.trans bot_le
      have hroot : χ ∈ roots p.inclusion := ⟨h0, hb⟩
      rw [← hP.2.1] at hroot
      obtain ⟨j, _⟩ := hroot
      exact isEmptyElim j
    have hw : X ∈ weightSpace p.inclusion 0 := hle (hI.submodule_iSup_eq_top.ge Submodule.mem_top)
    refine ⟨CommGroupScheme.groupHom (0 : cocharacterLattice p.torus) ≫ p.inclusion, ?_⟩
    rw [heq hw hx]
    exact Submodule.zero_mem _
  have : IsAffineHom p.torus.toGrp.X.hom := hT.isAffineHom
  have : Module.Free ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hT).1
  have : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hT).2
  have : p.rootDatum.IsReduced := p.isReduced
  let := Fintype.ofFinite p.rootIndex
  have hp : 3 < ringChar k := by
    obtain ⟨a⟩ := hne
    have hb := ContractedAdNilpotence.three_mul_coxeterBound_lt hg p.rootDatum p.base hr
      (Module.finBasis ℤ (characterLattice p.torus)).equivFun
    have ha := Ngo.natAbs_height_add_one_le_coxeterBound p.base a
    have hne := p.base.height_ne_zero a
    omega
  have h2 : (2 : k) ≠ 0 := by
    have hnd : ¬ ringChar k ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using (CharP.cast_eq_zero_iff k (ringChar k) 2).not.mpr hnd
  have hrank : splitRank G ≤ (N : ℕ∞) := by
    rw [splitRank_eq_torusDimension_of_split_maximalTorus p.inclusion hT hi hG,
      ← hT.finrank_characterLattice_eq_lieDimension]
    exact_mod_cast hr
  have hK := SplitKillingForm.isKilling_centerQuotient hG hT p.inclusion hi p.rootDatum hP
    (WaldspurgerCorootLength.intCast_corootForm_coroot_ne_zero hg p.rootDatum hr)
  have had : IsNilpotent (LieAlgebra.ad k L X) :=
    nilpotent_ad (ρ.kernelDifferentialLieHom k) hρ hx
  obtain ⟨D, Y, hZ, hY⟩ := euler_mod_center had
  obtain ⟨ν, hν⟩ := GradedNilpotent.eigenvectorContraction k G hG N hg hp hrank D Y hY
  have hnY := nilpotent_of_contracted ρ ν Y hν
  have hcomm : Commute (ρ.kernelDifferential k Y) (ρ.kernelDifferential k X) := by
    have hh : ⁅Y, Y - X⁆ = 0 := hZ Y
    rw [lie_sub, lie_self, zero_sub, neg_eq_zero] at hh
    apply sub_eq_zero.mp
    rw [← ρ.kernelDifferential_commutator, hh, map_zero]
  have hnZ : IsNilpotent (ρ.kernelDifferential k (Y - X)) := by
    rw [map_sub]
    exact hcomm.isNilpotent_sub hnY hx
  have hz := heq (zero_weight_of_central hT p.inclusion p.rootDatum hP h2 hZ) hnZ
  rw [← sub_eq_zero.mp hz]
  exact ⟨ν, hν⟩

end Langlands.Endoscopy.Weighted.Facet.NilpotentContraction
