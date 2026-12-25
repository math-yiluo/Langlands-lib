import Langlands.Endoscopy.Weighted.UnitDeformation
import Langlands.Endoscopy.Weighted.LeviWeightProof

/-! # The deformed sum of twisted unit integrals: integral comparison and reduction -/

noncomputable section
open Classical Filter Topology MeasureTheory Module Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight BasisRestriction

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e v y z

section Generic

variable {F : Type t} [Field F] [TopologicalSpace F] {I : Type} [Fintype I]
  {S : Finset (I → ℤ)}

private theorem genericEq_trans {f g k : Torus F I → ℂ} (h₁ : GenericEq S f g)
    (h₂ : GenericEq S g k) : GenericEq S f k := by
  filter_upwards [h₁, h₂] with a ha hb hp
  exact (ha hp).trans (hb hp)

private theorem genericEq_of_eventually {f g : Torus F I → ℂ}
    (h : ∀ᶠ a in 𝓝[positions F S] 1, f a = g a) : GenericEq S f g :=
  eventually_nhdsWithin_iff.mp h

end Generic

/-- Multiply the signed Levi expansion of the modified weight by the common
test and character, integrate term by term and multiply by the common
discriminant factor. -/
theorem unitIntegralComparison : UnitIntegralComparisonStatement.{t,e,v} := by
  intro F _ _ _ _ I _ S G _ _ _ _ _ X B Z dg _ U P M D hint
  apply genericEq_of_eventually
  filter_upwards [hint, D.scalar, D.weight] with h hI hδ hw
  -- the integrand of `P` is the signed sum of the intermediate integrands
  have hpt : P.integrand h = fun q => ∑ L : leviSpaces D.Φ D.a, (D.coefficient L).value h *
      twistedIntegrand B (P.p h) Z (P.hp h) P.ω P.hω (U.test B)
        (fun x => twistedWeight D.Φ L.val (D.T L x)) (D.invariant L) q := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      simp only [MovingOrbit.integrand, twistedIntegrand, descend_mk]
      rw [← D.test]
      by_cases hf : P.f (B.conj g (P.p h)) = 0
      · simp [hf]
      · rw [hw g hf, signedLevi _ D.Φ D.a D.roots D.levi (D.H g) (D.positive g)
          (fun L => D.T L g) (fun L => D.projects g L) D.Ω I D.α D.mem D.χ D.c S D.allowed F h,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro L _
        simp only [UnitDeformation.coefficient]
        ring
  have hint' : (∫ q, P.integrand h q ∂M.ν) = ∑ L : leviSpaces D.Φ D.a,
      (D.coefficient L).value h * ∫ q, twistedIntegrand B (P.p h) Z (P.hp h) P.ω P.hω
        (U.test B) (fun x => twistedWeight D.Φ L.val (D.T L x)) (D.invariant L) q ∂M.ν := by
    rw [hpt, integral_finsetSum _ (fun L _ => (hI L).const_mul _)]
    apply Finset.sum_congr rfl
    intro L _
    exact integral_const_mul _ _
  simp only [MovingOrbit.integral, UnitDeformation.value, twistedUnitIntegral, hδ, hint',
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  ring

/-- For a single orbit, the sum of the reindexed family is generically a
finite combination of corrected orbital integrals. -/
private theorem unitTerms_corrected (hO : OuterFiberStatement.{t,m,e,t,v,t,y,t,z})
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {I : Type} [Fintype I] {S : Finset (I → ℤ)} {ι : Type} [Fintype ι]
    {k J : ι → Torus F I → ℂ} (hJ : J ∈ unitTerms.{t,m,e,v,y,z} S k) :
    ∃ g ∈ Submodule.span ℂ (correctedTerms.{t,m,e} F I S),
      GenericEq S (fun h => ∑ i, k i h * J i h) g := by
  obtain ⟨G, _, _, _, _, _, _, _, _, X, B, U, Z, H, dg, _, M, P, D, i, O, C, _, _, _, _, _, _,
    _, _, A, dc, _, L, j, N, hout, hint, hkJ⟩ := hJ
  obtain ⟨-, g, hg, hPg⟩ := hO F I S P N hout
  refine ⟨g, hg, genericEq_trans ?_ (genericEq_trans
    (unitIntegralComparison F I S D hint) hPg)⟩
  have hall : ∀ᶠ a in 𝓝 (1 : Torus F I), ∀ R : leviSpaces D.Φ D.a,
      (∀ α ∈ S, eval α a ≠ 1) → k (i R) a = (D.coefficient R).value a ∧
        J (i R) a = D.value R a := by
    refine eventually_all.mpr fun R => ?_
    filter_upwards [(hkJ R).1, (hkJ R).2] with a h₁ h₂ hp
    exact ⟨h₁ hp, h₂ hp⟩
  filter_upwards [hall] with a ha hp
  rw [← Equiv.sum_comp i (fun x => k x a * J x a)]
  apply Finset.sum_congr rfl
  intro R _
  rw [(ha R hp).1, (ha R hp).2]

/-- For fixed coefficients the sum depends linearly on the family, so the
generic expansion by corrected orbital integrals passes to the complex span. -/
private theorem span_corrected (hO : OuterFiberStatement.{t,m,e,t,v,t,y,t,z})
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {I : Type} [Fintype I] {S : Finset (I → ℤ)} {ι : Type} [Fintype ι]
    {k J : ι → Torus F I → ℂ} (hJ : J ∈ Submodule.span ℂ (unitTerms.{t,m,e,v,y,z} S k)) :
    ∃ g ∈ Submodule.span ℂ (correctedTerms.{t,m,e} F I S),
      GenericEq S (fun h => ∑ i, k i h * J i h) g := by
  induction hJ using Submodule.span_induction with
  | mem J hJ => exact unitTerms_corrected hO hJ
  | zero =>
    refine ⟨0, Submodule.zero_mem _, Eventually.of_forall fun a _ => ?_⟩
    simp
  | add J₁ J₂ _ _ h₁ h₂ =>
    obtain ⟨g₁, hg₁, he₁⟩ := h₁
    obtain ⟨g₂, hg₂, he₂⟩ := h₂
    refine ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, ?_⟩
    filter_upwards [he₁, he₂] with a ha hb hp
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha hp, hb hp]
  | smul c J _ h =>
    obtain ⟨g, hg, he⟩ := h
    refine ⟨c • g, Submodule.smul_mem _ c hg, ?_⟩
    filter_upwards [he] with a ha hp
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ha hp]

/-- The limit of the combined sum, from the outer descent and the
assembly limit for corrected orbital integrals. -/
theorem unitSum_of (hO : OuterFiberStatement.{t,m,e,t,v,t,y,t,z})
    (hA : AssemblyLimitStatement.{t,m,e}) : UnitSumStatement.{t,m,e,v,y,z} := by
  intro F _ _ _ _ _ I _ S hS ι _ k J hJ
  exact hA F I S hS _ (span_corrected hO hJ)

/-- `UnitDeformationStatement` from the outer descent and the assembly limit. -/
theorem unitDeformation_of (hO : OuterFiberStatement.{t,m,e,t,v,t,y,t,z})
    (hA : AssemblyLimitStatement.{t,m,e}) : UnitDeformationStatement.{t,m,e,v,y,z} :=
  ⟨unitIntegralComparison, unitSum_of hO hA⟩

end Langlands.Endoscopy.Weighted.Unramified
