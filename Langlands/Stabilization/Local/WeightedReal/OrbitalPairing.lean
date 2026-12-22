import Langlands.Stabilization.Local.WeightedReal.OrbitalSpan
import Langlands.HarmonicAnalysis.HaarLine.Orbital

/-! # Orbital distributions and the pairing with tests and Haar lines

MW V.1.3, p. 474: `D_orb(M̃(ℝ), ω)` is the span of the orbital integrals of
the points of `M̃(ℝ)`, and the weighted orbital integrals give a pairing on
`D_orb(M̃(ℝ), ω) ⊗ Mes(M(ℝ))*`. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.HarmonicAnalysis TensorProduct
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w x

section Data

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type v}

/-- A point with a Haar measure `dg` on the group and an orbit measure on the
quotient by the chosen centralizer subgroup `N point`. The orbit measure
holds a Haar measure on `N point` and a quotient measure compatible with
both. -/
structure OrbitalDatum (N : X → Subgroup G) where
  point : X
  dg : Measure G
  [haar : dg.IsHaarMeasure]
  orbit : OrbitMeasure dg (N point)

attribute [instance] OrbitalDatum.haar

/-- The function `Hx ↦ ω(x) f(x⁻¹ p x)` of a test `f`, read through `ev`, with
the zero convention of `weightedOrbit` when `ω` is nontrivial on `H`. -/
def orbitalRestriction (B : TwistedSpace G X) (p : X) {H : Subgroup G}
    (h : H ≤ B.centralizer p) (ω : G →* ℂˣ) {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ev : V →ₗ[ℂ] (X → ℂ)) : V →ₗ[ℂ] (LeftQuotient H → ℂ) where
  toFun f := weightedOrbit B p h ω (ev f)
  map_add' f g := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a =>
        change (ω a : ℂ) * ev (f + g) (B.conj a p) =
          (ω a : ℂ) * ev f (B.conj a p) + (ω a : ℂ) * ev g (B.conj a p)
        rw [map_add, Pi.add_apply, mul_add]
    · exact (zero_add _).symm
  map_smul' c f := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a =>
        change (ω a : ℂ) * ev (c • f) (B.conj a p) = c * ((ω a : ℂ) * ev f (B.conj a p))
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    · exact (smul_zero _).symm

/-- The orbital integral `f ↦ ∫_{N(γ)\G} ω(x) f(x⁻¹ γ x)` of a datum as a linear
form on tests, given absolute convergence for every datum and test. -/
def orbitalForm (B : TwistedSpace G X) (N : X → Subgroup G)
    (hN : ∀ p, N p ≤ B.centralizer p) (ω : G →* ℂˣ) {V : Type w} [AddCommGroup V]
    [Module ℂ V] (ev : V →ₗ[ℂ] (X → ℂ))
    (hint : ∀ (t : OrbitalDatum N) (f : V),
      Integrable (weightedOrbit B t.point (hN t.point) ω (ev f)) t.orbit.ν)
    (t : OrbitalDatum N) : V →ₗ[ℂ] ℂ :=
  integrateForms t.orbit.ν (orbitalRestriction B t.point (hN t.point) ω ev) (hint t)

/-- `D_orb`: the span of the orbital forms of all points, in the space of all
linear forms on tests. It is not the space of geometric distributions
`D_géom`, which consists of continuous forms on the invariant quotient with
support in finitely many classes (`realGeom`). -/
abbrev orbitalDistributions (B : TwistedSpace G X) (N : X → Subgroup G)
    (hN : ∀ p, N p ≤ B.centralizer p) (ω : G →* ℂˣ) {V : Type w} [AddCommGroup V]
    [Module ℂ V] (ev : V →ₗ[ℂ] (X → ℂ))
    (hint : ∀ (t : OrbitalDatum N) (f : V),
      Integrable (weightedOrbit B t.point (hN t.point) ω (ev f)) t.orbit.ν) :
    Submodule ℂ (V →ₗ[ℂ] ℂ) :=
  orbitalSpan (orbitalForm B N hN ω ev hint)

end Data

/-- The pairing of MW V.1.3 on `D_orb ⊗ Mes(G)*`.

The family `J p dh ∈ Q` stands for the weighted orbital integral at the point
`p` with Haar measure `dh` on `N p`, as a form on the tests of the ambient
space tensored with its Haar line. It scales by `c(dh', dh)⁻¹` in `dh`. It
changes by `ω(y)⁻¹` under conjugation by `y` with the transported measure. It
vanishes when `ω` is nontrivial on the full centralizer.

The orbital side needs these inputs. The classes are locally closed. `N` is
conjugation equivariant. When `ω` is trivial on the full centralizer, the
orbital form is detected by tests supported near its point. When `ω` is
nontrivial on the full centralizer, the orbital form vanishes.

Then there is exactly one linear map on `D_orb ⊗ Mes(G)*` sending
`O_t ⊗ dg*` to `J` at the point and centralizer measure of `t`, where `O_t`
uses the measure `dg` of `t` and `dg*` is the dual vector of `dg`. -/
def OrbitalPairingStatement {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X]
    (B : TwistedSpace G X) (N : X → Subgroup G) (hN : ∀ p, N p ≤ B.centralizer p)
    (ω : G →* ℂˣ) {V : Type w} [AddCommGroup V] [Module ℂ V] (ev : V →ₗ[ℂ] (X → ℂ))
    (hint : ∀ (t : OrbitalDatum N) (f : V),
      Integrable (weightedOrbit B t.point (hN t.point) ω (ev f)) t.orbit.ν)
    {Q : Type x} [AddCommGroup Q] [Module ℂ Q]
    (J : (p : X) → (dh : Measure (N p)) → [dh.IsHaarMeasure] → Q) : Prop :=
  let O := orbitalForm B N hN ω ev hint
  B.IsTopological →
    (∀ p : X, IsLocallyClosed {q : X | B.IsConjugate ⊤ p q}) →
    (∀ (p : X) (y : G), ∃ e : N p ≃ₜ* N (B.conj y p),
      ∀ a : N p, (e a : G) = y⁻¹ * (a : G) * y) →
    (∀ t : OrbitalDatum N, B.centralizer t.point ≤ ω.ker → ∀ U ∈ 𝓝 t.point,
      ∃ f : V, Function.support (ev f) ⊆ U ∧ O t f ≠ 0) →
    (∀ t : OrbitalDatum N, ¬ B.centralizer t.point ≤ ω.ker → O t = 0) →
    (∀ (p : X) (dh dh' : Measure (N p)) [dh.IsHaarMeasure] [dh'.IsHaarMeasure],
      J p dh' = ((haarScalarFactor dh' dh : ℂ))⁻¹ • J p dh) →
    (∀ (p : X) (y : G) (e : N p ≃ₜ* N (B.conj y p)),
      (∀ a : N p, (e a : G) = y⁻¹ * (a : G) * y) →
      ∀ (dh : Measure (N p)) (dh' : Measure (N (B.conj y p)))
        [dh.IsHaarMeasure] [dh'.IsHaarMeasure], MeasurePreserving e dh dh' →
        J (B.conj y p) dh' = (((ω y)⁻¹ : ℂˣ) : ℂ) • J p dh) →
    (∀ (p : X) (dh : Measure (N p)) [dh.IsHaarMeasure],
      ¬ B.centralizer p ≤ ω.ker → J p dh = 0) →
    ∃! Φ : orbitalSpan O ⊗[ℂ] HaarLine.Dual G →ₗ[ℂ] Q,
      ∀ t : OrbitalDatum N,
        Φ (⟨O t, mem_orbitalSpan O t⟩ ⊗ₜ HaarLine.dualVec G t.dg) = J t.point t.orbit.dh

end Langlands.Stabilization.Local.WeightedReal
