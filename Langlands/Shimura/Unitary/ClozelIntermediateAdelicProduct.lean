import Langlands.Shimura.Unitary.ClozelIntermediateAdelicClosed
import Langlands.Global.AdelicGroupPolish
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # The topology of Clozel's intermediate adelic product -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option quotPrecheck false

local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec (CommRingCat.of ℚ))).toGrp
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "Γ" => rationalSubgroup ℚ G
local notation "Sₐ" => AdelicGroupPoints ℚ S₀
local notation "Uₐ" => AdelicGroupPoints ℚ U
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "J" => D.clozelIntermediateAdelicSubgroup
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G S
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion

private theorem scalar_commute (a : Sₐ) (x : Gₐ) : Commute (scalar a) x := by
  have h := AlgebraInvolution.SchemeModel.scalarTorus_isCentral D.rationalBasis
    D.rationalInvolution
  exact commute_of_mem_center (h ((algSpec (CommRingCat.of ℚ)).obj
    (op (CommAlgCat.of ℚ (Adeles ℚ)))) a) x

private theorem scalar_mem_intermediate (a : Sₐ) : scalar a ∈ J :=
  (show (scalar).toMonoidHom.range ≤ J from le_sup_left.trans le_sup_left) ⟨a, rfl⟩

private theorem principal_mem_intermediate (q : Γ) : (q : Gₐ) ∈ J :=
  (show Γ ≤ J from le_sup_right.trans le_sup_left) q.property

private theorem unitary_mem_intermediate (u : Uₐ) : unitary u ∈ J :=
  (show (unitary).toMonoidHom.range ≤ J from le_sup_right) ⟨u, rfl⟩

/-- The factor map from scalar adeles, principal similitudes and unitary adeles
onto Clozel's intermediate adelic subgroup. -/
def clozelIntermediateProduct (x : (Sₐ × Γ) × Uₐ) : J :=
  ⟨(scalar x.1.1 * (x.1.2 : Gₐ)) * unitary x.2, Subgroup.mul_mem _
    (Subgroup.mul_mem _ (D.scalar_mem_intermediate x.1.1) (D.principal_mem_intermediate x.1.2))
    (D.unitary_mem_intermediate x.2)⟩

@[simp] theorem clozelIntermediateProduct_val (x : (Sₐ × Γ) × Uₐ) :
    (D.clozelIntermediateProduct x : Gₐ) = (scalar x.1.1 * (x.1.2 : Gₐ)) * unitary x.2 :=
  rfl

/-- The factor map is surjective by the intermediate subgroup's product formula. -/
theorem clozelIntermediateProduct_surjective : Function.Surjective D.clozelIntermediateProduct := by
  intro x
  obtain ⟨a, q, u, h⟩ := (D.mem_clozelIntermediateAdelicSubgroup (x : Gₐ)).mp x.property
  exact ⟨((a, ⟨rational ℚ G q, ⟨q, rfl⟩⟩), u), Subtype.ext h⟩

/-- The product formula uses the actual adelic and principal subgroup topologies. -/
theorem continuous_clozelIntermediateProduct : Continuous D.clozelIntermediateProduct := by
  apply Continuous.subtype_mk
  exact (((scalar).continuous.comp (continuous_fst.comp continuous_fst)).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).mul
    ((unitary).continuous.comp continuous_snd)

private def scalarPrincipalHom : Sₐ × Γ →* J where
  toFun x := ⟨scalar x.1 * (x.2 : Gₐ),
    Subgroup.mul_mem _ (D.scalar_mem_intermediate x.1) (D.principal_mem_intermediate x.2)⟩
  map_one' := Subtype.ext (by change scalar 1 * 1 = 1; rw [map_one, one_mul])
  map_mul' x y := Subtype.ext (by
    change scalar (x.1 * y.1) * ((x.2 : Gₐ) * (y.2 : Gₐ)) =
      (scalar x.1 * (x.2 : Gₐ)) * (scalar y.1 * (y.2 : Gₐ))
    rw [map_mul]
    exact ((D.scalar_commute y.1 x.2).symm.mul_mul_mul_comm (scalar x.1) (y.2 : Gₐ)).symm)

private def unitaryHom : Uₐ →* J :=
  (unitary).toMonoidHom.codRestrict J D.unitary_mem_intermediate

/-- The continuous product in (5.15) presents the intermediate group with its
subspace topology. It is the orbit map for commuting left and right translations,
composed with inversion on the last factor. -/
theorem isOpenMap_clozelIntermediateProduct : IsOpenMap D.clozelIntermediateProduct := by
  let : LocallyCompactSpace J := D.isClosed_clozelIntermediateAdelicSubgroup.locallyCompactSpace
  let P := (Sₐ × Γ) × Uₐ
  let l := D.scalarPrincipalHom
  let r := D.unitaryHom
  let : MulAction P J :=
    { smul := fun p x => l p.1 * x * (r p.2)⁻¹
      one_smul := fun x => by change l 1 * x * (r 1)⁻¹ = x; simp
      mul_smul := fun p q x => by
        change l (p.1 * q.1) * x * (r (p.2 * q.2))⁻¹ =
          l p.1 * (l q.1 * x * (r q.2)⁻¹) * (r p.2)⁻¹
        simp only [map_mul, mul_inv_rev, mul_assoc] }
  have hs (p : P) (x : J) : p • x = l p.1 * x * (r p.2)⁻¹ := rfl
  have hl : Continuous l := by
    apply Continuous.subtype_mk
    exact ((scalar).continuous.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  have hr : Continuous r := (unitary).continuous.subtype_mk _
  have : ContinuousSMul P J := ⟨by
    simp only [hs]
    exact ((hl.comp (continuous_fst.comp continuous_fst)).mul continuous_snd).mul
      (hr.comp (continuous_snd.comp continuous_fst)).inv⟩
  let invLast : P ≃ₜ P := (Homeomorph.refl (Sₐ × Γ)).prodCongr (Homeomorph.inv Uₐ)
  have he (p : P) : (invLast p) • (1 : J) = D.clozelIntermediateProduct p := by
    rw [hs]
    change l p.1 * 1 * (r p.2⁻¹)⁻¹ = _
    rw [map_inv, inv_inv, mul_one]
    rfl
  have hsurj : Function.Surjective (fun p : P => p • (1 : J)) := by
    intro x
    obtain ⟨p, hp⟩ := D.clozelIntermediateProduct_surjective x
    exact ⟨invLast p, (he p).trans hp⟩
  have : MulAction.IsPretransitive P J := ⟨fun x y => by
    obtain ⟨p, rfl⟩ := hsurj x
    obtain ⟨q, rfl⟩ := hsurj y
    exact ⟨q * p⁻¹, by rw [← mul_smul, inv_mul_cancel_right]⟩⟩
  have ho : IsOpenMap (fun p : P => p • (1 : J)) := isOpenMap_smul_of_sigmaCompact 1
  convert ho.comp invLast.isOpenMap using 1
  exact funext fun p => (he p).symm

/-- Continuity of a function on the intermediate group can be checked on the
three factors of the adelic product. -/
theorem isQuotientMap_clozelIntermediateProduct :
    IsQuotientMap D.clozelIntermediateProduct :=
  D.isOpenMap_clozelIntermediateProduct.isQuotientMap D.continuous_clozelIntermediateProduct
    D.clozelIntermediateProduct_surjective

end Langlands.Shimura.CentralSimpleUnitaryData
