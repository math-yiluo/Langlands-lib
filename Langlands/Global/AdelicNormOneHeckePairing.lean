import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Langlands.Global.AdelicNormOneCuspidalPairing
import Langlands.Global.AdelicCompactHeightWavePacketHecke

/-! # Adjoint finite sums on the norm-one rational quotient -/
noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)

local notation "H" => normOneSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "ν" => normOneRationalQuotientHaarMeasure F G
local notation "V" => Lp ℂ 2 ν

include hG in
private theorem normOne_preserving (u : H) :
    MeasurePreserving (LeftCosetSpace.rightTranslate Γ u) ν ν := by
  let := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  exact measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G u

/-- Right translation on the norm-one rational quotient in `L²`. -/
def normOneL2RightTranslate (u : H) : V →ₗᵢ[ℂ] V :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (normOne_preserving hG u)

local notation "R" => normOneL2RightTranslate hG

theorem normOneL2RightTranslate_ae (u : H) (x : V) :
    R u x =ᵐ[ν] x ∘ LeftCosetSpace.rightTranslate Γ u :=
  Lp.coeFn_compMeasurePreserving x (normOne_preserving hG u)

theorem normOneL2RightTranslate_mul (u v : H) (x : V) : R u (R v x) = R (u * v) x := by
  apply Lp.ext
  refine (normOneL2RightTranslate_ae hG u _).trans ?_
  refine ((normOne_preserving hG u).quasiMeasurePreserving.ae_eq_comp
    (normOneL2RightTranslate_ae hG v x)).trans ?_
  filter_upwards [normOneL2RightTranslate_ae hG (u * v) x] with q hq
  simp only [Function.comp_apply, LeftCosetSpace.rightTranslate_mul, hq]

theorem normOneL2RightTranslate_one (x : V) : R 1 x = x := by
  apply Lp.ext
  filter_upwards [normOneL2RightTranslate_ae hG 1 x] with q hq
  simpa only [Function.comp_apply, LeftCosetSpace.rightTranslate_one] using hq

theorem inner_normOneL2RightTranslate (u : H) (x y : V) :
    ⟪x, R u y⟫_ℂ = ⟪R u⁻¹ x, y⟫_ℂ := by
  simpa only [normOneL2RightTranslate_mul, mul_inv_cancel, normOneL2RightTranslate_one]
    using (R u).inner_map_map (R u⁻¹ x) y

variable {Idx : Type*} (s : Finset Idx) (w : Idx → ℂ) (u : Idx → normOneSubgroup F G)

theorem inner_normOneL2RightTranslate_difference (c : ℂ) (x y : V)
    (hx : ∑ i ∈ s, conj (w i) • R (u i)⁻¹ x = conj c • x) :
    ⟪x, (∑ i ∈ s, w i • R (u i) y) - c • y⟫_ℂ = 0 := by
  have he := congrArg (fun z : V => ⟪z, y⟫_ℂ) hx
  simp only [sum_inner, inner_smul_left, starRingEnd_self_apply] at he
  rw [inner_sub_right, inner_sum, inner_smul_right, sub_eq_zero]
  simp_rw [inner_smul_right, inner_normOneL2RightTranslate]
  exact he

/-- Translation of an `L²` class represented by a rationally invariant function
can be computed on any chosen representatives of the quotient. -/
theorem normOneL2RightTranslate_ae_of_invariant (v : H) (y : V)
    {f : AdelicGroupPoints F G → ℂ} (hf : IsLeftInvariantUnder F G (rationalSubgroup F G) f)
    (hy : y =ᵐ[ν] normOneRationalRestriction f) :
    R v y =ᵐ[ν] fun q : Q => f (q.out.val * v.val) := by
  refine (normOneL2RightTranslate_ae hG v y).trans ?_
  refine ((normOne_preserving hG v).quasiMeasurePreserving.ae_eq_comp hy).trans ?_
  refine Eventually.of_forall fun q => ?_
  change normOneRationalRestriction f (LeftCosetSpace.rightTranslate Γ v q) = f (q.out.val * v.val)
  conv_lhs => rw [← Quotient.out_eq q]
  exact normOneRationalRestriction_mk hf (q.out * v)

/-- Pass a finite translate difference computed on the ambient group to its
`L²` class on the quotient. -/
theorem normOneL2RightTranslate_difference_eq (c : ℂ) (y z : V)
    {f : AdelicGroupPoints F G → ℂ} (hf : IsLeftInvariantUnder F G (rationalSubgroup F G) f)
    (hy : y =ᵐ[ν] normOneRationalRestriction f)
    (hz : z =ᵐ[ν] fun q : Q => finiteRightTranslateSum s w (fun i => (u i).val) f q.out.val -
      c * f q.out.val) : z = (∑ i ∈ s, w i • R (u i) y) - c • y := by
  have hw (i : Idx) : (w i • R (u i) y : V) =ᵐ[ν] fun q : Q => w i * f (q.out.val * (u i).val) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [normOneL2RightTranslate_ae_of_invariant hG (u i) y hf hy] with q hq
    exact congrArg (w i * ·) hq
  have he : ⇑(∑ i ∈ s, w i • R (u i) y) =ᵐ[ν]
      ∑ i ∈ s, fun q : Q => w i * f (q.out.val * (u i).val) :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => hw i)
  apply Lp.ext
  refine hz.trans (EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm)
  filter_upwards [he, Lp.coeFn_smul c y, hy] with q hq hc hyq
  simp only [Pi.sub_apply, hq, hc, Pi.smul_apply, smul_eq_mul, hyq, Finset.sum_apply]
  rfl

end Langlands.Global.AdelicGroupPoints
