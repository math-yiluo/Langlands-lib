import Langlands.Covering.KazhdanPatterson.KPSelectedSphericalContinuation
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatCompactFiniteCocycle

/-! # Comparison of long intertwining normalizations -/

noncomputable section

open AlgebraicGeometry Filter MeasureTheory NumberField Set TopologicalSpace Topology
open scoped Classical commutatorElement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme.GeneralLinear Langlands.CompactRepresentativeWeights
open Langlands.Global.PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ} {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)
local notation "Ω" => (kpPowerCenterPreimage D c →* ℂˣ)
local notation "conjugate" => kpEisensteinWeylCharacter D c σ hσ

private local instance : TopologicalSpace E := D.adelicTopology

namespace LongKFinite
open HeckeFunctionalEquation

local notation "R" => Finset.univ.filter (fun ij : Fin r × Fin r => Prod.fst ij < Prod.snd ij)
local notation "w₀" => (Fin.revPerm : W)

private theorem positive (p : R) : p.val.1 < p.val.2 := (Finset.mem_filter.mp p.property).2

private theorem analytic_affine {L : ℂ → ℂ} (h : MeromorphicOn L univ)
    (u : ℂ → ℂ) (hc : Continuous u) (hi : Function.Injective u) :
    ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ L (u z) := by
  apply mem_codiscrete_iff_forall_mem_nhdsNE.mpr
  intro a
  have ht : Tendsto u (𝓝[≠] a) (𝓝[≠] (u a)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (hc.tendsto a).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun he => hz (hi he)
  exact ht.eventually (h _ trivial).eventually_analyticAt

private abbrev gap (n : ℕ) (p : Fin r × Fin r) (ν : V) : ℂ := n * (ν p.1 - ν p.2)
private theorem exists_eventually_root_predicate (n : ℕ) [NeZero n]
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) (J : ↥(R) → ℂ → Prop)
    (hP : ∀ p, ∀ᶠ z in codiscrete ℂ, J p z) :
    ∃ ν ∈ U, ∀ᶠ η in 𝓝 ν, η ∈ U ∧ ∀ p, J p (gap n p.val η) := by
  let T : Set V := {ν | ∀ p, J p (gap n p.val ν)}
  have hT : Dense T := by
    intro ν
    let v := NormalizedConstantTerm.genericDirection r
    have ht : Tendsto (fun t : ℂ => ν + t • v) (𝓝[≠] (0 : ℂ)) (𝓝 ν) := by
      have hc : Continuous fun t : ℂ => ν + t • v := by fun_prop
      simpa only [zero_smul, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht (Filter.eventually_all.2 fun p => ?_)
    have hv := NormalizedConstantTerm.genericDirection_sub_ne_zero n (NeZero.ne n)
      (positive p).ne
    have hmap := NormalizedConstantTerm.tendsto_add_mul_nhdsNE (gap n p.val ν) _ hv
    simpa only [gap, NormalizedConstantTerm.root_add_smul] using
      hmap.eventually ((hP p).filter_mono (nhdsNE_le_codiscrete _))
  obtain ⟨ν, hνT, hνU⟩ := hT.exists_mem_open hU hne
  have hνU' : ∀ᶠ η in 𝓝 ν, η ∈ U := hU.mem_nhds hνU
  refine ⟨ν, hνU, hνU'.and (Filter.eventually_all.2 fun p => ?_)⟩
  have ho : IsOpen {z | J p z} := (mem_codiscrete'.mp (hP p)).1
  exact ((by fun_prop : Continuous (gap n p.val)).tendsto ν).eventually (ho.mem_nhds (hνT p))

set_option maxHeartbeats 1200000 in
omit [Finite A] in
/-- On an open subset of any given open part of the dominant chamber, the scalar
relating the two normalizations is a quotient of completed products times a unit. -/
theorem comparison (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    {ω : Ω} {l : Fin r → ℝ} (hω : IsKPEisensteinCharacter D c σ ε ω)
    (hl : IsKPEisensteinExponent D c ω l) {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    {Λ : Fin r → Fin r → ℂ → ℂ} (hΛ : ∀ i j, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    {U : Set V} (ho : IsOpen U) (hne : U.Nonempty) (hU : U ⊆ kpEisensteinConvergenceSet l) :
    ∃ (q : V → ℂ) (T : Set V), Differentiable ℂ q ∧ q 0 ≠ 0 ∧ IsOpen T ∧ T.Nonempty ∧ T ⊆ U ∧
      ∀ ν ∈ T, ∀ f ∈ S ω, ∀ g,
        (∏ p ∈ R, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) *
            kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w₀ (flatBorelFamily P f ν) ν g =
          (∏ p ∈ R, Λ p.1 p.2 (n * (ν p.1 - ν p.2))) *
            (q ν * kpNormalizedFlatSection D N w₀ (flatBorelFamily P f) ν g) := by
  choose L hL using fun i j => HeckeCharacter.exists_isCompletedLFunction (χ i j)⁻¹
  choose e hd hn he using fun p : R =>
    (hΛ _ _ (positive p)).exists_functionalEquation (hL _ _)
  let q (ν : V) := ∏ p : R, (e p (gap n p.val ν))⁻¹
  have hq : Differentiable ℂ q := by
    apply differentiableOn_univ.mp
    refine Langlands.Analysis.SeveralComplex.differentiableOn_finset_prod_apply Finset.univ
      fun p _ => ?_
    have hg : Differentiable ℂ (gap n p.val) := by fun_prop
    exact ((hd p).comp hg).differentiableOn.inv fun ν _ => hn p _
  have hq0 : q 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => inv_ne_zero (hn p _)
  obtain ⟨ν₀, -, hnear⟩ := exists_eventually_root_predicate n ho hne
    (fun p z => Λ p.val.1 p.val.2 z = e p z * L p.val.1 p.val.2 (1 - z) ∧
      AnalyticAt ℂ (Λ p.val.1 p.val.2) (1 + z) ∧ AnalyticAt ℂ (L p.val.1 p.val.2) (1 - z))
    (fun p => (he p).and ((analytic_affine (hΛ _ _ (positive p)).1 (1 + ·) (by fun_prop)
      (fun _ _ h => add_left_cancel h)).and (analytic_affine (hL _ _).1 (1 - ·) (by fun_prop)
      (fun _ _ h => by simpa using h))))
  obtain ⟨T, hT, hTo, hν₀⟩ := mem_nhds_iff.mp hnear
  refine ⟨q, T, hq, hq0, hTo, ⟨ν₀, hν₀⟩, fun ν hν => (hT hν).1, ?_⟩
  intro ν hν f hf g
  obtain ⟨hu, hreg⟩ := hT hν
  have h := (hN ω l hω hl χ hχ Λ L hΛ (fun i j _ => hL i j) w₀ f hf _
    (isFlatBorelFamily_flatBorelFamily P f) g).2 ν (hU hu)
  have hw : Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w₀ p.2 < w₀ p.1) = R := by
    ext p
    simp [Fin.rev_lt_rev]
  rw [hw] at h
  specialize h (fun p hp => (hreg ⟨p, hp⟩).2)
  have hprodAttach (f : Fin r × Fin r → ℂ) :
      (∏ p ∈ R, f p) = ∏ p : R, f p.val := (Finset.prod_attach _ _).symm
  have hp : (∏ p ∈ R, L p.1 p.2 (1 - n * (ν p.1 - ν p.2))) =
      (∏ p ∈ R, Λ p.1 p.2 (n * (ν p.1 - ν p.2))) * q ν := by
    unfold q
    rw [hprodAttach, hprodAttach (fun p => Λ p.1 p.2 (n * (ν p.1 - ν p.2))),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [(hreg p).1, mul_comm (e p _), mul_assoc, mul_inv_cancel₀ (hn p _), mul_one]
  rw [hp] at h
  unfold kpNormalizedIntertwining kpNormalizedFlatSection kpWeylParameter flatBorelFamily
  unfold flatBorelFamily at h
  rw [mul_left_comm, h]
  ring

end LongKFinite
end Langlands.KazhdanPatterson
