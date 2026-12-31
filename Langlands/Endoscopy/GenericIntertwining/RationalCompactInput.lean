import Langlands.Endoscopy.GenericIntertwining.BlockValuation
import Langlands.Endoscopy.GenericIntertwining.CompactTesting
import Langlands.Endoscopy.GenericIntertwining.UnramifiedContinuation
import Langlands.Representation.Plancherel.UnramifiedOperatorFamilies

/-! # Rational compact restrictions of common-Levi integrals -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Plancherel

universe u v w t

namespace BlockValuation

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{w} p} {n : ℕ}
  (B : GeneralLinear.BlockShape n) (T : F.TopologicalData)
  {G : Type u} [Group G] (f : G →* Langlands.GeneralLinear n F.Carrier)

/-- The normalized absolute values of the block determinants on the
preimage of the embedded block Levi. -/
def normOfComap (i : Fin B.length) : (B.leviSubgroup F.Carrier).comap f →* ℝ≥0ˣ :=
  (T.determinantNorm (B.size i)).comp ((Pi.evalMonoidHom _ i).comp
    ((B.leviEquiv F.Carrier).symm.toMonoidHom.comp (f.subgroupComap (B.leviSubgroup F.Carrier))))

/-- A block height vanishes exactly when each block determinant has norm one. -/
theorem ker_ofComap : (ofComap B T.ordUnits f).ker = commonNormKernel (normOfComap B T f) := by
  ext g
  rw [MonoidHom.mem_ker, mem_commonNormKernel]
  let m := (B.leviEquiv F.Carrier).symm (f.subgroupComap (B.leviSubgroup F.Carrier) g)
  have hi (i : Fin B.length) :
      (ofComap B T.ordUnits f g).toAdd i = 0 ↔ normOfComap B T f i g = 1 := by
    change Matrix.GeneralLinearGroup.det (m i) ∈ T.ordUnits.ker ↔
      Matrix.GeneralLinearGroup.det (m i) ∈ T.normalizedAbsUnits.ker
    rw [T.ker_ordUnits]
  constructor
  · exact fun h i => (hi i).mp (by rw [h]; rfl)
  · exact fun h => Multiplicative.toAdd.injective (funext fun i => (hi i).mpr (h i))

end BlockValuation

/-- For one pair of parabolics, the integral on a nonempty open set of
characters admits a rational description on fixed spaces of compact restrictions. -/
def LeviParabolic.RationalOnCompact {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {M : Subgroup G}
    {V : Type v} [AddCommGroup V] [Module ℂ V] {I : Type t} (P Q : LeviParabolic M) (K : Subgroup G)
    (π : Representation ℂ M V) (ν : I → M →* ℝ≥0ˣ)
    [MeasurableSpace (WeylQuotient P.N Q.N 1)] (μ : Measure (WeylQuotient P.N Q.N 1)) : Prop :=
  ∃ (Ω : Set (unramifiedCharacters ν)) (U W : Submodule ℂ (K → V)) (B : Ω → U →ₗ[ℂ] W),
    IsOpen Ω ∧ Ω.Nonempty ∧ UnramifiedOperatorFamily.IsRationalOperatorOn Ω B ∧
    ∀ χ : Ω, let ρ := Langlands.twist χ.val.val.toMonoidHom π
      ∃ A : (P.toParabolic.ind ρ).IntertwiningMap (Q.toParabolic.ind ρ),
        P.Realizes Q ρ μ A ∧ ∀ f : P.toParabolic.sections ρ,
          ∃ u : U, P.toParabolic.restrictTo K ρ f = u.val ∧
            Q.toParabolic.restrictTo K ρ (A f) = (B χ u).val

/-- A single Iwasawa compact subgroup and system of invariant quotient measures
for which each pair admits rational compact integral operators. -/
def HasRationalCompactIntegrals {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {ι : Type w}
    (std : ι → Parabolic G) (i : ι) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (std i).M V) {I : Type t} (η : I → (std i).M →* ℝ≥0ˣ) : Prop :=
  ∃ K₀ : Subgroup G, IsCompact (K₀ : Set G) ∧ IsOpen (K₀ : Set G) ∧
    (∀ Q ∈ parabolicsWithLevi std (std i).M, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K₀, g = p * k) ∧
    ∃ (_m : ∀ Q Q' : LeviParabolic (std i).M, MeasurableSpace (WeylQuotient Q.N Q'.N 1))
      (_b : ∀ Q Q' : LeviParabolic (std i).M, BorelSpace (WeylQuotient Q.N Q'.N 1))
      (ν : ∀ Q Q' : LeviParabolic (std i).M, Measure (WeylQuotient Q.N Q'.N 1)),
      (∀ Q ∈ parabolicsWithLevi std (std i).M, ∀ Q' ∈ parabolicsWithLevi std (std i).M,
        ν Q Q' ≠ 0 ∧ IsFiniteMeasureOnCompacts (ν Q Q') ∧
          ∀ n : Q'.N, MeasurePreserving
            (QuotientIntegration.rightTranslate ((movedRadical Q.N 1).subgroupOf Q'.N) n)
            (ν Q Q') (ν Q Q')) ∧
      ∀ P ∈ parabolicsWithLevi std (std i).M, ∀ Q ∈ parabolicsWithLevi std (std i).M,
        P.RationalOnCompact Q K₀ π η (ν P Q)

end Langlands.Endoscopy.GenericIntertwining
