import Langlands.Endoscopy.Weighted.UnitDeformationProof
import Langlands.Endoscopy.Weighted.UnitSpecializationProof

/-! # The graph of the unit value from moving orbital integrals -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e v y z
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]

/-- Record the generic family together with the value of its single modified
orbital integral at the limit, on the same quotient and with the same test. -/
def unitIntegralPairs (S : Finset (I → ℤ)) {ι : Type} (k : ι → Torus F I → ℂ) :
    Set ((ι → Torus F I → ℂ) × ℂ) :=
  {z | ∃ (G : Type t) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : MeasurableSpace G) (_ : BorelSpace G) (_ : T2Space G) (_ : LocallyCompactSpace G)
      (_ : SecondCountableTopology G) (X : Type v) (B : TwistedSpace G X) (U : TwistedUnit B)
      (Z H : Subgroup G) (dg : Measure G) (_ : dg.IsHaarMeasure) (M : OrbitMeasure dg Z)
      (P : MovingOrbit F I B Z) (D : UnitDeformation.{t,e,v} S P U M)
      (i : leviSpaces D.Φ D.a ≃ ι) (O : OrbitMeasure dg H)
      (C : Type t) (_ : Group C) (_ : TopologicalSpace C) (_ : IsTopologicalGroup C)
      (_ : MeasurableSpace C) (_ : BorelSpace C) (_ : T2Space C) (_ : LocallyCompactSpace C)
      (_ : SecondCountableTopology C) (A : Subgroup C) (dc : Measure C) (_ : dc.IsHaarMeasure)
      (L : OrbitMeasure dc A) (j : C ≃ₜ* H) (N : OuterMeasures O j M L),
      P.Outer.{t,m,e,t,v,t,y,t,z} S N ∧ (∀ᶠ h in 𝓝[positions F S] 1, D.IntegrableAt h) ∧
      z.2 = limUnder (𝓝[positions F S] 1) (P.integral M.ν) ∧
      ∀ R, GenericEq S (k (i R)) (D.coefficient R).value ∧ GenericEq S (z.1 (i R)) (D.value R)}

variable {S : Finset (I → ℤ)} {ι : Type} {k : ι → Torus F I → ℂ}

/-- Projection forgets exactly the last scalar. -/
theorem unitIntegralPairs_fst :
    LinearMap.fst ℂ _ _ '' unitIntegralPairs.{t,m,e,v,y,z} (F := F) S k =
      unitTerms.{t,m,e,v,y,z} S k := by
  ext J
  constructor
  · rintro ⟨⟨J, u⟩, h, rfl⟩
    obtain ⟨G, _, _, _, _, _, _, _, _, X, B, U, Z, H, dg, _, M, P, D, i, O, C, _, _, _, _, _, _,
      _, _, A, dc, _, L, j, N, hout, hint, -, hkJ⟩ := h
    exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, X, B, U, Z, H, dg, inferInstance, M, P, D, i, O, C,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, A, dc, inferInstance, L, j, N, hout, hint, hkJ⟩
  · intro h
    obtain ⟨G, _, _, _, _, _, _, _, _, X, B, U, Z, H, dg, _, M, P, D, i, O, C, _, _, _, _, _, _,
      _, _, A, dc, _, L, j, N, hout, hint, hkJ⟩ := h
    exact ⟨(J, limUnder (𝓝[positions F S] 1) (P.integral M.ν)),
      ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, X, B, U, Z, H, dg, inferInstance, M, P, D, i, O, C,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, A, dc, inferInstance, L, j, N, hout, hint, rfl, hkJ⟩, rfl⟩

variable [Fintype ι] [CharZero F]

private theorem tendsto_pair (hS : SeparatesConstants F S)
    {p : (ι → Torus F I → ℂ) × ℂ} (h : p ∈ unitIntegralPairs.{t,m,e,v,y,z} S k) :
    Tendsto (fun a => ∑ i, k i a * p.1 i a) (𝓝[positions F S] 1) (𝓝 p.2) := by
  have hJ : p.1 ∈ unitTerms.{t,m,e,v,y,z} S k := by
    rw [← unitIntegralPairs_fst]
    exact ⟨p, h, rfl⟩
  have ht := (unitDeformation.{t,m,e,v,y,z}.2 F I S hS ι k p.1 (Submodule.subset_span hJ)).2
  obtain ⟨G, _, _, _, _, _, _, _, _, X, B, U, Z, H, dg, _, M, P, D, i, O, C, _, _, _, _, _, _,
    _, _, A, dc, _, L, j, N, _, hint, hu, hkJ⟩ := h
  have he : (fun a => ∑ r, k r a * p.1 r a) =ᶠ[𝓝[positions F S] 1] P.integral M.ν := by
    have hall : ∀ᶠ a in 𝓝[positions F S] 1, ∀ R : leviSpaces D.Φ D.a,
        k (i R) a = (D.coefficient R).value a ∧ p.1 (i R) a = D.value R a := by
      refine eventually_all.mpr fun R => ?_
      exact (eventually_nhdsWithin_iff.mpr (hkJ R).1).and (eventually_nhdsWithin_iff.mpr (hkJ R).2)
    filter_upwards [hall, eventually_nhdsWithin_iff.mpr (unitIntegralComparison F I S D hint)]
      with a ha heq
    rw [← heq, ← Equiv.sum_comp i (fun x => k x a * p.1 x a)]
    exact Finset.sum_congr rfl fun R _ => congrArg₂ (· * ·) (ha R).1 (ha R).2
  have := nhdsWithin_positions_neBot hS (1 : Torus F I)
  rw [hu, (ht.congr' he).limUnder_eq]
  exact ht

/-- The graph is closed under finite linear combinations of orbital data. -/
theorem tendsto_unitIntegralPairs (hS : SeparatesConstants F S)
    {p : (ι → Torus F I → ℂ) × ℂ}
    (h : p ∈ Submodule.span ℂ (unitIntegralPairs.{t,m,e,v,y,z} S k)) :
    Tendsto (fun a => ∑ i, k i a * p.1 i a) (𝓝[positions F S] 1) (𝓝 p.2) := by
  induction h using Submodule.span_induction with
  | mem p h => exact tendsto_pair hS h
  | zero => simpa using (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[positions F S] 1))
  | add p q _ _ hp hq =>
    simpa only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      using hp.add hq
  | smul c p _ hp =>
    simpa only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
      using hp.const_smul c

/-- The limiting scalar is uniquely determined by the simultaneous family. -/
theorem mem_span_unitIntegralPairs_iff (hS : SeparatesConstants F S)
    {J : ι → Torus F I → ℂ} {u : ℂ} :
    (J, u) ∈ Submodule.span ℂ (unitIntegralPairs.{t,m,e,v,y,z} S k) ↔
      J ∈ Submodule.span ℂ (unitTerms.{t,m,e,v,y,z} S k) ∧
      u = limUnder (𝓝[positions F S] 1) (fun a => ∑ i, k i a * J i a) := by
  have := nhdsWithin_positions_neBot hS (1 : Torus F I)
  rw [← unitIntegralPairs_fst, ← Submodule.map_span]
  constructor
  · intro h
    exact ⟨⟨(J, u), h, rfl⟩, (tendsto_unitIntegralPairs hS h).limUnder_eq.symm⟩
  · rintro ⟨⟨⟨J, v⟩, h, rfl⟩, rfl⟩
    exact (show limUnder (𝓝[positions F S] 1) (fun a => ∑ i, k i a * J i a) = v from
      (tendsto_unitIntegralPairs hS h).limUnder_eq).symm ▸ h

/-- For fixed coefficient functions, taking the unit value is linear on
the space generated by the simultaneous families of orbital integrals. -/
def unitValue (hS : SeparatesConstants F S) (k : ι → Torus F I → ℂ) :
    Submodule.span ℂ (unitTerms.{t,m,e,v,y,z} S k) →ₗ[ℂ] ℂ where
  toFun J := limUnder (𝓝[positions F S] 1) (fun a => ∑ i, k i a * J.val i a)
  map_add' J K := by
    have hJ := (mem_span_unitIntegralPairs_iff hS).mpr ⟨J.property, rfl⟩
    have hK := (mem_span_unitIntegralPairs_iff hS).mpr ⟨K.property, rfl⟩
    exact ((mem_span_unitIntegralPairs_iff hS).mp
      (Submodule.add_mem _ hJ hK)).2.symm
  map_smul' c J := by
    have hJ := (mem_span_unitIntegralPairs_iff hS).mpr ⟨J.property, rfl⟩
    exact ((mem_span_unitIntegralPairs_iff hS).mp
      (Submodule.smul_mem _ c hJ)).2.symm

end Langlands.Endoscopy.Weighted.Unramified
