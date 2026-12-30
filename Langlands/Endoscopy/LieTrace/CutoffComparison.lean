import Langlands.Endoscopy.LieTrace.CutoffLattice
import Langlands.Endoscopy.LieTrace.CartanHeight
import Langlands.Endoscopy.LieTrace.FixedCartanTrace
import Langlands.Endoscopy.LieKernel.OrbitalBound

/-! # Exponential comparison from the height fibers of a relative cutoff -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances CompactlySupported
universe u

/-- Compare a truncated Cartan density with a polynomially bounded weight.
Only short representatives need a geometric description of the cutoff fibers. -/
def CutoffComparisonStatement : Prop :=
  OrbitalBoundStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (x : Space G) (hx : Regular G x), ∃ ε : ℝ, 0 < ε ∧
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), CoherentMeasures G P.dg P.measures →
    ∀ {A : Subgroup (rationalPoints G)} (h : A ≤ torus G x),
      A ≤ Subgroup.center (rationalPoints G) →
    ∀ (m : OrbitMeasure P.dg.val A) (r : OrbitMeasure (P.measures x hx).dh (A.subgroupOf (torus G x))),
      MeasurePreserving (Subgroup.subgroupOfEquivOfLe h) r.dh m.dh →
    ∀ (d : ℕ) (H : LeftQuotient (A.subgroupOf (torus G x)) → Fin d → ℤ), Function.Surjective H →
    (∀ s t : torus G x, H (leftQuotientMap (A.subgroupOf (torus G x)) (s * t)) =
      H (leftQuotientMap (A.subgroupOf (torus G x)) s) +
      H (leftQuotientMap (A.subgroupOf (torus G x)) t)) →
    IsCompact {q | H q = 0} →
    ∀ L : rationalPoints G → ℕ, (∀ p q, L (p * q) ≤ L p + L q) →
    (∀ (t : torus G x) i, (H (leftQuotientMap (A.subgroupOf (torus G x)) t) i).natAbs ≤ L t.val) →
    ∀ (f g : SchwartzBruhat (Space G)) (dZ : Measure (Cartan G x)), dZ.IsAddHaarMeasure →
    let π := leftQuotientMap (torus G x)
    let c := r.ν.real {q | H q = 0}
    ∀ a : ℝ, 0 < a →
    (∀ z : Cartan G x, Regular G z.val → ∀ p : rationalPoints G,
      f (p⁻¹ • z.val) ≠ 0 ∨ g (p⁻¹ • z.val) ≠ 0 →
      ∃ p', π p' = π p ∧ (L p' : ℝ) ≤ a * logScale z.val) →
    ∀ (D : ℝ) (e : ℕ), 0 ≤ D → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (R : ℝ) (N : ℕ), 1 ≤ R → (N : ℝ) ≤ D * R →
    ∀ (U : Set (LeftQuotient A)) (b : C_c(rationalPoints G, ℝ)), IsCutoffLift A m.dh U b →
    (∀ p, leftQuotientMap A p ∈ U → L p ≤ N ∧ L p⁻¹ ≤ N) →
    ∀ V : LeftQuotient (torus G x) × LeftQuotient (torus G x) → ℂ, Measurable V →
    (∀ p q, ‖V (π p, π q)‖ ≤ D * (R + L p + L q) ^ e) →
    (∀ p q, (L p : ℝ) ≤ a * R → (L q : ℝ) ≤ a * R →
      ∃ S : Finset (Fin d → ℤ), V (π p, π q) = S.card * (c : ℂ) ∧
        ∀ t : torus G x, leftQuotientMap A (p⁻¹ * t.val * q) ∈ U ↔
          H (leftQuotientMap (A.subgroupOf (torus G x)) t) ∈ S) →
    let ν := (P.measures x hx).ν
    let J := fixedCutoffPair P x hx b f g
    let J' := fixedCartanPair x (torus G x) ν V f.val g.val
    (∀ z : Cartan G x, Regular G z.val →
      Integrable (fixedOrbitPair (torus G x) (fixedCutoff P x hx b) f.val g.val z.val) (ν.prod ν) ∧
      Integrable (fixedOrbitPair (torus G x) V f.val g.val z.val) (ν.prod ν)) ∧
    Integrable J dZ ∧ Integrable J' dZ ∧
    (∫ z, ‖J z - J' z‖ ∂dZ) ≤ B * Real.exp (-(ε * R))

end Langlands.Endoscopy.LieTrace
