import Langlands.Endoscopy.Classification.LocalPrincipalTransport
import Langlands.Representation.Jacquet.ContractingDoubleCoset
import Langlands.BaseChange.Unitary.SaturatedOrbitMass

/-! # Strict levels for principal orbital descent -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open MeasureTheory HarmonicAnalysis
universe g b

namespace Descent
variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}
    (P : Descent G θ M τ)

/-- The subgroup of the level in Levi coordinates. -/
def level (K : OpenSubgroup G.X) : OpenSubgroup M.X :=
  OpenSubgroup.comap P.chart.i.toMonoidHom P.chart.i.continuous K

/-- Strict contraction and separation at the translated representative `m`.
The filtration may depend on `m`. -/
def StrictAt (K : OpenSubgroup G.X) (m : M.X) : Prop :=
  let L := P.chart.i.toMonoidHom.range
  let N := P.chart.U
  let t := P.chart.i m
  L ≤ Subgroup.normalizer (N : Set G.X) ∧ L ⊓ N = ⊥ ∧
    (∀ u, θ u ∈ N ↔ u ∈ N) ∧
    (∃ B : Subgroup G.X, B ⊓ (L ⊔ N) = ⊥ ∧
      Nonempty (Jacquet.StrictIwahoriFiltration K.toSubgroup N L B t θ)) ∧
    BaseChange.Unitary.LeviDescent θ.toMonoidHom K.toSubgroup L t

/-- Rational class correspondence at a central translate, with the transported
centralizer measure and the ratio of discriminant multipliers. -/
def Corresponds (z h : M.X) (x : Orbit G θ) (y : Orbit M τ) : Prop :=
  x.discriminant * (P.chart.root (z * h) : ℝ) = y.discriminant ∧
    ∃ t : G.X, (TwistedSpace.ofAut θ).conj t x.point = P.chart.i (z * y.point) ∧
      ∃ e : (TwistedSpace.ofAut τ).centralizer y.point ≃ₜ*
          (TwistedSpace.ofAut θ).centralizer x.point,
        (∀ m, (e m).val * t = t * P.chart.i m.val) ∧
          MeasurePreserving e y.measure.dh x.measure.dh

/-- A strict filtration at the translated Levi representative suffices for
the level and conjugator comparison of a corresponding pair of classes. -/
def StrictOrbitStatement : Prop :=
  ∀ {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}
    [NonarchimedeanGroup G.X] [NonarchimedeanGroup M.X]
    [G.haar.IsMulRightInvariant] [M.haar.IsMulRightInvariant]
    (P : Descent G θ M τ) (K : OpenSubgroup G.X) (hK : IsCompact (K : Set G.X))
    (hL : IsCompact (P.level K : Set M.X)) (z h : M.X) (x : Orbit G θ),
    z ∈ Subgroup.center M.X → P.StrictAt K (z * h) →
    let f := ((P.chart.root (z * h) : ℂ)⁻¹) •
      Jacquet.DeepLevel.coset G.haar K hK (P.chart.i (z * h))
    let φ := Jacquet.DeepLevel.coset M.haar (P.level K) hL h
    (x.Meets f ↔ ∃ m, φ m ≠ 0 ∧
      ∃ t, (TwistedSpace.ofAut θ).conj t x.point = P.chart.i (z * m)) ∧
    ∀ y : Orbit M τ, P.Corresponds z h x y → y.Meets φ → P.Transports z x y f φ

end Descent
end Langlands.Endoscopy.Classification.PrincipalCuts
