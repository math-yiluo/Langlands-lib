import Langlands.BushnellKutzko.SupercuspidalClassMaximalTypeStatement
import Langlands.BushnellKutzko.SupercuspidalSimpleTypeExistenceProof
import Langlands.BushnellKutzko.SupercuspidalSimpleTypeMaximalityProof
import Langlands.BushnellKutzko.PrincipalOrderConjugacy
import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.HarmonicAnalysis.PadicAdditiveConductorProof

/-! # Maximal simple types in supercuspidal classes -/

noncomputable section

open ValuativeRel
open scoped WithZero

namespace Langlands.BushnellKutzko

universe uK uV uT

private local instance {p : ℕ} [Fact p.Prime] (K : PadicField p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology

private local instance {p : ℕ} [Fact p.Prime] (K : PadicField p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel

private local instance {p : ℕ} [Fact p.Prime] (K : PadicField p) :
    IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField

/-- Shift the largest fractional ideal of triviality to the maximal ideal. -/
private theorem exists_bkAdditiveCharacter {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) :
    ∃ ψ : AddChar K.Carrier ℂ, IsBKAdditiveCharacter ψ := by
  let T := K.canonicalTopologicalData
  obtain ⟨χ⟩ := HarmonicAnalysis.nonempty_unitaryAdditiveCharacter K.Carrier
  let d := T.additiveConductor χ
  let a := T.uniformizer ^ (-(d + 1))
  have hπ : T.uniformizer ≠ 0 := by
    apply T.discreteValuation.ne_zero_iff.mp
    rw [T.discreteValuation_uniformizer]
    exact WithZero.exp_ne_zero
  have ha : a ≠ 0 := zpow_ne_zero _ hπ
  have hord : T.ord a = -(d + 1) := by
    rw [show a = T.uniformizer ^ (-(d + 1)) from rfl, T.ord_zpow, T.ord_uniformizer, mul_one]
  refine ⟨χ.complex.mulShift a, ?_, ?_⟩
  · intro x hx
    have hval : T.discreteValuation (x : K.Carrier) < 1 := by
      have hx' := (valuation K.Carrier).mem_maximalIdeal_iff.mp hx
      let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K.Carrier
      change e (valuation K.Carrier x) < 1
      simpa only [map_one] using e.strictMono hx'
    have hlat : (x : K.Carrier) ∈ T.additiveLattice (-1) := by
      rw [T.mem_additiveLattice]
      by_cases h0 : T.discreteValuation (x : K.Carrier) = 0
      · simp [h0]
      · have hlog := (WithZero.log_lt_iff_lt_exp h0).mpr
          (show T.discreteValuation (x : K.Carrier) < WithZero.exp (0 : ℤ) by simpa using hval)
        exact (WithZero.log_le_iff_le_exp h0).mp (by omega)
    have hmul : a * (x : K.Carrier) ∈ T.additiveLattice d := by
      apply (T.mul_mem_additiveLattice_iff ha _ _).mpr
      rwa [hord, show d + -(d + 1) = -1 by omega]
    have hχ := (T.additiveConductor_spec χ).1 _ hmul
    simpa using congrArg (fun z : Circle => (z : ℂ)) hχ
  · obtain ⟨x, hx, hχ⟩ := T.exists_nontrivial_at_conductor_succ χ
    obtain ⟨z, rfl⟩ := (T.mem_additiveLattice_iff_exists_integer (d + 1) x).mp hx
    exact ⟨z, fun h => hχ (Subtype.ext h)⟩

/-- Exhaustion and period-one maximality give the two families of types in the class space. -/
theorem supercuspidalClassMaximalType :
    SupercuspidalClassMaximalTypeStatement.{uK, uV, uT} := by
  intro p _ K k π
  obtain ⟨A, rfl⟩ := Quotient.exists_rep π
  obtain ⟨ψ, hψ⟩ := exists_bkAdditiveCharacter K
  obtain ⟨J, ρ, hsimple, hcontains⟩ :=
    supercuspidalSimpleTypeExistence.{uK, uV, uT} K.Carrier (k + 1) (Nat.succ_pos k)
      ψ hψ A.obj A.property
  obtain ⟨d⟩ := isGLSimpleType_iff.mp hsimple
  have hperiod := supercuspidalSimpleTypeMaximality.{uK, uT, uV} K.Carrier (k + 1) (Nat.succ_pos k)
    ψ J ρ d A.obj A.property hcontains
  cases d with
  | positiveDepth S q e h =>
      change e = 1 at hperiod
      subst e
      have hdvd : S.chain.period ∣ k + 1 := by
        simpa only [Module.finrank_pi, Fintype.card_fin] using
          S.chain.period_dvd_finrank_of_isPrincipalOrder h.2.2.1
      have hlevel : 0 < S.n := by
        rw [← h.2.1]
        exact S.r_lt_n
      exact Or.inl ⟨S.chain.period, S.n.toNat, S.chain.period_pos, hdvd,
        Int.pos_iff_toNat_pos.mp hlevel, ⟨J, ρ⟩,
        ⟨ψ, S, q, rfl, (Int.toNat_of_nonneg hlevel.le).symm, h⟩, ⟨A, rfl, hcontains⟩⟩
  | levelZero L e h =>
      change e = 1 at hperiod
      subst e
      exact Or.inr ⟨⟨J, ρ⟩, ⟨L, h⟩, ⟨A, rfl, hcontains⟩⟩

end Langlands.BushnellKutzko
