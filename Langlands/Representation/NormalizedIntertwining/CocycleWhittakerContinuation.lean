import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Representation.NormalizedIntertwining.CocyclePrinciple

/-! # Continuation of coefficient equations in the compact model -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance whittakerContinuationTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

variable {n : ℕ} {B C : BlockShape n}
  {ρ : Blocks.{uF, uV} (F := F) F.canonicalTopologicalData B}
  {η : Blocks.{uF, uV} (F := F) F.canonicalTopologicalData C}
  {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin C.length → ℂ}

set_option maxHeartbeats 850000 in
/-- The numerator of a rational family, applied to the flat section of a fixed vector and
transported back to the parameter zero, is an entire family: a finite sum of fixed vectors
with entire coefficients. -/
private theorem isEntireFamily_transportedNumerator (P : RationalFamily ρ η θ θ')
    (f : induced T₀ B ρ 0) :
    IsEntireFamily (fun t => extendParameterEquiv η (θ' t) 0
      (P.num t (extendParameterEquiv ρ 0 (θ t) f))) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
    (compactRestriction (π := η) (s := 0))
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective 0))
  have hE := (P.isEntireFamily_chartNumerator (compactRestriction f)).map r
  convert hE using 1
  funext t
  let g := P.num t (extendParameterEquiv ρ 0 (θ t) f)
  let g₀ := extendParameterEquiv η (θ' t) 0 g
  have hchart : compactRestriction g₀ = P.chartNumerator (parameterPoint T₀ t)
      (compactRestriction f) :=
    (compactRestriction_extendParameterEquiv (θ' t) 0 g).trans
      ((P.chart t (extendParameterEquiv ρ 0 (θ t) f)).trans
        (congrArg (P.chartNumerator (parameterPoint T₀ t))
          (compactRestriction_extendParameterEquiv 0 (θ t) f)))
  exact (DFunLike.congr_fun hr g₀).symm.trans (congrArg r hchart)

set_option maxHeartbeats 900000 in
/-- A family of functionals that is entire on flat sections is entire on the numerator of a
rational family applied to a flat section. -/
private theorem isEntire_numeratorFunctional (P : RationalFamily ρ η θ θ')
    (L : ∀ t, induced T₀ C η (θ' t) →ₗ[ℂ] ℂ)
    (hL : ∀ v : induced T₀ C η 0,
      IsEntire (fun t => L t (extendParameterEquiv η 0 (θ' t) v)))
    (f : induced T₀ B ρ 0) :
    IsEntire (fun t => L t (P.num t (extendParameterEquiv ρ 0 (θ t) f))) := by
  obtain ⟨m, c, w, hc, hw⟩ := isEntireFamily_transportedNumerator P f
  have hE := IsEntire.finsetSum Finset.univ (fun i _ => (hc i).mul (hL (w i)))
  convert hE using 1
  funext t
  let g := P.num t (extendParameterEquiv ρ 0 (θ t) f)
  let e := extendParameterEquiv η 0 (θ' t)
  have hsplit : e.symm g = ∑ i, c i t • w i := hw t
  change L t g = ∑ i, c i t * L t (e (w i))
  calc
    _ = L t (e (e.symm g)) := congrArg (L t) (e.apply_symm_apply g).symm
    _ = _ := by rw [hsplit, map_sum, map_sum]; simp only [map_smul, smul_eq_mul]

set_option maxHeartbeats 1300000 in
/-- A coefficient equation with entire scalar factors and entire evaluations
on fixed compact sections extends from an open convergence set to every
regular parameter of the rational intertwiner. -/
theorem continuedCoefficientEquation (P : RationalFamily ρ η θ θ')
    (J : ∀ t, induced T₀ B ρ (θ t) →ₗ[ℂ] ℂ)
    (L : ∀ t, induced T₀ C η (θ' t) →ₗ[ℂ] ℂ)
    (hJ : ∀ v : induced T₀ B ρ 0,
      IsEntire (fun t => J t (extendParameterEquiv ρ 0 (θ t) v)))
    (hL : ∀ v : induced T₀ C η 0,
      IsEntire (fun t => L t (extendParameterEquiv η 0 (θ' t) v)))
    {a b : (ι → ℂ) → ℂ} (ha : IsEntire a) (hb : IsEntire b)
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hne : U.Nonempty) (hreg : ∀ t ∈ U, P.IsRegularAt t)
    (h : ∀ t ∈ U, ∀ f : induced T₀ B ρ (θ t), a t * L t (P.value t f) = b t * J t f)
    (t : ι → ℂ) (ht : P.IsRegularAt t) (f : induced T₀ B ρ (θ t)) :
    a t * L t (P.value t f) = b t * J t f := by
  have hclear (u : ι → ℂ) (hu : P.IsRegularAt u) (g : induced T₀ B ρ (θ u)) :
      L u (P.num u g) = P.denAt u * L u (P.value u g) := by
    change _ = _ * L u ((P.denAt u)⁻¹ • P.num u g)
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  let f₀ := extendParameterEquiv ρ (θ t) 0 f
  let v (u : ι → ℂ) := extendParameterEquiv ρ 0 (θ u) f₀
  have hv : v t = f := (extendParameterEquiv ρ 0 (θ t)).apply_symm_apply f
  let E (u : ι → ℂ) := a u * L u (P.num u (v u)) - P.denAt u * (b u * J u (v u))
  have hE : IsEntire E := (ha.mul (isEntire_numeratorFunctional P L hL f₀)).sub
    ((isEntire_regularEval T₀ P.den).mul (hb.mul (hJ f₀)))
  have hzero : ∀ u ∈ U, E u = 0 := by
    intro u hu
    dsimp only [E]
    rw [hclear u (hreg u hu), mul_left_comm (a u), h u hu, sub_self]
  have htE := hE.eq_zero_of_eqOn_open hU hne hzero t
  dsimp only [E] at htE
  rw [hv, hclear t ht, mul_left_comm (a t), sub_eq_zero] at htE
  exact mul_left_cancel₀ ht htE

end Langlands.NormalizedIntertwining
