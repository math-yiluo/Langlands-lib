import Langlands.BaseChange.LeviTwistedTemperedOrbitalDensity
import Langlands.BaseChange.ProperInducedTraceBridge
import Langlands.BaseChange.TwistedTemperedTraceVanishing
import Langlands.BaseChange.TwoBlockTwistedOrbitalDescentStatement
import Langlands.TraceFormula.SigmaEllipticTemperedOrbitalVanishing

/-! # Twisted tempered orbital density from adelic localization and two-block descent

See `TwistedTemperedOrbitalDensityReduction.md`.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.ProductLeviChamber

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uW

/-- Both blocks of the two-block shape `(k, N - k)` have size less than `N`. -/
theorem twoBlock_size_lt (N k : ℕ) (hk : 0 < k) (hkN : k < N)
    (i : Fin (twoBlock N k hk hkN).length) : (twoBlock N k hk hkN).size i < N := by
  have hi : i.val < 2 := i.isLt
  rcases i with ⟨i, hi'⟩
  interval_cases i
  · simpa [twoBlock] using hkN
  · simp only [twoBlock, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega

set_option maxHeartbeats 1000000 in
/-- Twisted tempered orbital density on `GL_n(E)` for every positive `n`, by strong induction
on `n`, from the adelic localization statement and pointwise two-block descent. -/
theorem twistedTemperedOrbitalDensityAt_of_localization_of_descent
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{0})
    (hD : TwoBlockTwistedOrbitalDescentStatement.{u, v})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [Field E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l : ℕ)
    (hE : IsCyclicAlgebra σ l) :
    ∀ n, 0 < n → TwistedTemperedOrbitalDensityAt.{u, v, uW} F E σ l n hE := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  intro μ _ φ hzero δ hreg μδ _ _ νδ hν
  by_cases hell : IsSigmaElliptic σ l δ
  · exact sigmaEllipticOrbitalIntegral_eq_zero_of_tempered hL F E σ l r hE μ φ hzero δ hell
      μδ νδ hν
  have : FiniteDimensional F E := hE.1
  let := LocalField.FiniteExtension.valuativeRel F E
  have := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  have : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  have : TotallyDisconnectedSpace (GeneralLinear (r + 1) E) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
  obtain ⟨k, hk, hkn, m, d, x, -, -, hmreg, hnorm, μHM, _, _, νM, hνM, -, hO⟩ :=
    exists_levi_twistedOrbitalIntegral_of_not_sigmaElliptic hD hE (Nat.succ_pos r) δ
      hreg hell μ μδ νδ hν φ
  rw [hO]
  let B := twoBlock (r + 1) k hk hkn
  let : MeasurableSpace (B.Levi E) := borel _
  have : BorelSpace (B.Levi E) := ⟨rfl⟩
  -- Every irreducible admissible twisted trace of `φ` vanishes, in every carrier universe.
  have hH : ∀ (X : Type uW) [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi E) X),
      IsAdmissible Ξ → Ξ.IsIrreducible → IsLeviSigmaStable σ B Ξ →
      (Induction.smoothInduced (B.parabolic E)
        (Ξ.comp (B.leviProjection E))).IsIrreducible →
      ∀ (h : IsAdmissible
          (Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E))))
        (A' : SigmaIntertwiner σ (r + 1)
          (Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E)))),
        twistedDistribution μ
          (Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E))) h
          A'.toLinearMap φ = 0 :=
    fun X _ _ Ξ _ _ _ hInd h A' =>
      twistedDistribution_eq_zero_of_tempered σ (Nat.succ_pos r) hE.pos hE.pow_eq_one μ φ
        hzero _ h hInd A'
  have hzero' := leviTwistedTemperedOrbitalDensity_of_blocks F E σ l (r + 1) hE B
    (fun i => ih (B.size i) (twoBlock_size_lt (r + 1) k hk hkn i) (B.positive i))
    (orbitalDescentLeviHaar E B) (normalizedTwistedParabolicConstantTerm E B σ φ)
    (twistedDistribution_blockTensor_constantTerm_eq_zero hE B μ φ hH
      (orbitalDescentLeviHaar E B))
    d (fun i => ⟨m i, ⟨1, by rw [inv_one, one_mul, mul_one]; exact hnorm i⟩, hmreg i⟩)
    μHM νM hνM
  rw [hzero', mul_zero]

/-- `TwistedTemperedOrbitalDensityStatement` from the adelic localization statement and
pointwise two-block descent. -/
theorem twistedTemperedOrbitalDensity_of_localization_of_descent
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{0})
    (hD : TwoBlockTwistedOrbitalDescentStatement.{u, v}) :
    TwistedTemperedOrbitalDensityStatement.{u, v, uW} :=
  twistedTemperedOrbitalDensityStatement_iff.mpr fun F _ _ _ _ _ E _ _ _ _ _ σ l n hE hn =>
    twistedTemperedOrbitalDensityAt_of_localization_of_descent hL hD F E σ l hE n hn

end Langlands.BaseChange
