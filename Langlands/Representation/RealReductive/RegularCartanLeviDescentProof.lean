import Langlands.Representation.RealReductive.RegularCartanLeviDescentStatement
import Langlands.Representation.RealReductive.InnerTypeRegularCartanProof
import Langlands.Representation.RealReductive.EllipticCartanPhase
import Langlands.Representation.RealReductive.CartanCuspidalParabolic
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.ParabolicDiscriminant
import Langlands.Representation.RealReductive.LeviWeylDiscriminant

/-! # Descent of a regular element in a θ-stable Cartan subgroup -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup Module

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- The centralizer is closed and contained in finitely many translates of a compact Cartan. -/
theorem RealReductiveGroup.isEllipticRegular_of_mem_ellipticCartan (hI : R.IsInnerType)
    (hh : R.IsEllipticCartan 𝔥) {γ : R.zeroGroup} (hγ : γ ∈ R.cartanSubgroup 𝔥)
    (hr : R.IsRegular (γ : G)) : R.IsEllipticRegular (γ : G) := by
  have := R.t2Space
  have he := R.fixedSubalgebra_eq_of_isRegular_of_adjoint_fixes hr hh.1.1
    (R.mem_cartanSubgroup.mp hγ)
  have hn := R.centralizer_le_normalizer_fixed_of_innerType hI hr
  rw [he] at hn
  let N := Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)
  let W := R.cartanWeylGroup 𝔥
  have : Finite W := R.finite_cartanWeylGroup_of_innerType hI hh.1.1
  let coset (q : W) := (fun y : R.zeroGroup => (((q.out : N) : R.zeroGroup) : G) * (y : G)) ''
    (R.cartanSubgroup 𝔥 : Set R.zeroGroup)
  have hc : IsCompact (⋃ q : W, coset q) := isCompact_iUnion fun q =>
    (isCompact_cartanSubgroup_of_isEllipticCartan hI hh).image
      (continuous_const.mul continuous_subtype_val)
  refine ⟨hr, hc.of_isClosed_subset ((Set.isClosed_centralizer _).inter R.isClosed_zeroGroup) ?_⟩
  rintro x ⟨hcomm, hz⟩
  let z : R.zeroGroup := ⟨x, hz⟩
  have hzc : z ∈ Subgroup.centralizer {γ} := Subgroup.mem_centralizer_singleton_iff.mpr
    (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hcomm))
  let w : N := ⟨z, hn hzc⟩
  let q : W := QuotientGroup.mk w
  have hq : q.out⁻¹ * w ∈ (R.cartanSubgroup 𝔥).subgroupOf N :=
    QuotientGroup.eq.mp (Quotient.out_eq' q)
  exact Set.mem_iUnion.mpr ⟨q, ⟨(q.out⁻¹ * w : N), hq,
    congrArg (fun c : N => ((c : R.zeroGroup) : G)) (mul_inv_cancel_left q.out w)⟩⟩

namespace ParabolicPair

section Lang

open Filter Function Langlands.LinearLieGroup Langlands.Shimura

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable (P : ParabolicPair R)

/-- The differential used to move the nilradical variable to the left of a regular
Levi element is injective. -/
theorem injective_nilradicalLangLinear_inv_of_innerType (hI : R.IsInnerType)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) :
    Injective (P.nilradicalLangLinear z⁻¹) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  have hle : P.nilradical ≤ R.lieAlgebra.toSubmodule := by
    rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
    exact inf_le_left
  let Y : R.lieAlgebra := ⟨X, hle X.property⟩
  have hY : Y ∈ R.fixedSubalgebra (z : G) := by
    apply Subtype.ext
    change unitConjugation (R.toUnits (z : G)) (X : A) = X
    rw [nilradicalLangLinear, inv_inv] at hX
    exact congrArg Subtype.val (sub_eq_zero.mp (show P.nilradicalLeviAd z X - X = 0 from hX))
  have hH : P.regularLie ∈ R.fixedSubalgebra (z : G) := by
    apply Subtype.ext
    rw [R.coe_adjoint_apply, ← R.ad_apply]
    exact z.property _ P.regular_mem
  have hc : Commute P.regular (X : A) :=
    R.commute_of_mem_cartan (R.isCartanSubalgebra_fixedSubalgebra_of_innerType hI hz) hH hY
  have hcq : Commute (P.regularUnit : A) (X : A) := by
    rw [P.coe_regularUnit]
    exact hc.exp_left
  have hseq (m : ℕ) : unitConjugation (P.regularUnit ^ m)⁻¹ (X : A) = X := by
    apply unitConjugation_eq_self
    exact Commute.units_inv_left (by simpa only [Units.val_pow_eq_pow_val] using hcq.pow_left m)
  have ht := mem_contractionSpace.mp (P.nilradical_le_contractionSpace X.property)
  simp only [hseq] at ht
  exact Subtype.ext (tendsto_nhds_unique tendsto_const_nhds ht)

/-- The nilradical Jacobian is constant on Levi conjugacy classes. -/
theorem nilradicalLangJacobian_conjugate (a z : P.leviSubgroup) :
    P.nilradicalLangJacobian (a * z * a⁻¹) = P.nilradicalLangJacobian z := by
  have he : (P.nilradicalLeviAd a).conj (P.nilradicalLangLinear z) =
      P.nilradicalLangLinear (a * z * a⁻¹) := by
    ext X : 1
    obtain ⟨X, rfl⟩ := (P.nilradicalLeviAd a).surjective X
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    simp only [nilradicalLangLinear, LinearMap.sub_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply, map_sub, sub_left_inj]
    apply Subtype.ext
    simp only [coe_nilradicalLeviAd, unitConjugation_comp, ← map_mul, Subgroup.coe_inv, Subgroup.coe_mul]
    congr 2
    group
  rw [nilradicalLangJacobian, ← he, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
  rfl

end Lang

open private natTrailingDegree_adjointDifference_levi from
  Langlands.Representation.RealReductive.ParabolicDiscriminant

variable (P : ParabolicPair R) (hh : R.IsThetaStableCartan 𝔥)
  (hs : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

include hh hs

/-- The common Cartan subalgebra gives equality of the ranks. -/
theorem rank_leviGroup_of_cartan :
    LieAlgebra.rank ℝ P.leviGroup.lieAlgebra = LieAlgebra.rank ℝ R.lieAlgebra := by
  have ht := P.leviCartan_isElliptic hh hs
  rw [← P.leviGroup.finrank_cartan_eq_rank ht.1.1, ← R.finrank_cartan_eq_rank hh.1]
  let e : P.leviCartan 𝔥 ≃ₗ[ℝ] 𝔥 :=
    { toFun := fun X => ⟨P.leviLieInclusion X, X.2⟩
      invFun := P.toLeviCartan hh hs
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq

/-- In a Levi attached to a Cartan, ambient regularity implies Levi regularity. -/
theorem leviGroup_isRegular_of_cartan (hI : R.IsInnerType) {z : P.leviSubgroup}
    (hz : R.IsRegular (z : G)) : P.leviGroup.IsRegular z := by
  have hL := P.leviGroup_isInnerType adjointTorusCentralizerStatement hI
  have hu := R.natTrailingDegree_adjointDifference_le_rank_of_isRegular hz
  rw [natTrailingDegree_adjointDifference_levi P, ← P.rank_leviGroup_of_cartan hh hs] at hu
  have hl := P.leviGroup.rank_le_natTrailingDegree_of_innerType hL z
  have he : LieAlgebra.rank ℝ P.leviGroup.lieAlgebra =
      (P.leviGroup.adjointDifference z).charpoly.natTrailingDegree := by omega
  unfold RealReductiveGroup.IsRegular
  rw [P.leviGroup.weylDiscriminant_eq_coeff_adjointDifference_at_rank, he]
  exact _root_.Polynomial.coeff_natTrailingDegree_ne_zero.mpr (LinearMap.charpoly_monic _).ne_zero

/-- The split factor has trivial effect on the Levi discriminant. -/
theorem isEllipticRegular_leviCartan_factor (hI : R.IsInnerType) {t : P.leviGroup.zeroGroup}
    (ht : t ∈ P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) (y : P.splitPartSlice)
    (hr : R.IsRegular ((P.leviZeroInclusion t * P.splitSliceExp y : R.zeroGroup) : G)) :
    P.leviGroup.IsEllipticRegular (t : P.leviSubgroup) := by
  have hL := P.leviGroup_isInnerType adjointTorusCentralizerStatement hI
  apply isEllipticRegular_of_mem_ellipticCartan hL (P.leviCartan_isElliptic hh hs) ht
  let z := (t : P.leviSubgroup) * P.splitPartExp y.val.toAdd
  have hz : P.leviGroup.IsRegular z := P.leviGroup_isRegular_of_cartan hh hs hI hr
  have he : P.zeroLeviPart z = P.zeroLeviPart (t : P.leviSubgroup) := by
    change P.zeroLeviPart z = P.zeroLeviPart
      ⟨P.leviZeroGroupEquiv t, P.zeroLeviSubgroup_le_leviSubgroup (P.leviZeroGroupEquiv t).2⟩
    rw [P.zeroLeviPart_of_mem]
    exact Subtype.ext (P.zeroLeviPart_mul_splitPartExp_of_mem (m := (t : P.leviSubgroup))
      (P.leviZeroGroupEquiv t).2 _)
  rw [P.leviGroup_isRegular_iff, he, ← P.leviGroup_isRegular_iff] at hz
  exact hz

end ParabolicPair

/-- Descent from a regular element in a θ-stable Cartan to an elliptic regular Levi element. -/
theorem regularCartanLeviDescent (R : RealReductiveGroup A G) : RegularCartanLeviDescentStatement R := by
  intro hI 𝔥
  refine ⟨fun hh _ => isEllipticRegular_of_mem_ellipticCartan hI hh, ?_⟩
  intro hh
  obtain ⟨X, hX, hreg⟩ := exists_cartan_splitRegular hh
  obtain ⟨P, hc, _, hs⟩ := exists_cuspidalParabolic_of_cartan_splitRegular hh hX hreg
  refine ⟨P, hc, hs, ?_⟩
  intro γ hγ hr
  obtain ⟨⟨t, y⟩, he⟩ := (P.cartanLeviSplitEquiv hh hs).surjective ⟨γ, hγ⟩
  have he' : P.leviZeroInclusion t * P.splitSliceExp y = γ := congrArg Subtype.val he
  refine ⟨t, y, t.2, P.isEllipticRegular_leviCartan_factor hh hs hI t.2 y ?_, he'.symm⟩
  rwa [he']

end Langlands.RealReductive
