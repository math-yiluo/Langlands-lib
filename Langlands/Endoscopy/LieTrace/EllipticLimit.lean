import Langlands.Endoscopy.LieTrace.FixedCartanTrace
import Langlands.Endoscopy.LieKernel.OrbitalBound

/-! # The elliptic Cartan contribution for exhausting truncations -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances CompactlySupported _root_.Topology
universe u

/-- For an elliptic Cartan the truncation disappears in `L¹` for every
pointwise exhaustion, with the mass of the centralizer modulo the center. -/
def EllipticLimitStatement : Prop :=
  OrbitalBoundStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), CoherentMeasures G P.dg P.measures →
    ∀ (x : Space G) (hx : Regular G x) {A : Subgroup (rationalPoints G)}
      (h : A ≤ torus G x), A ≤ Subgroup.center (rationalPoints G) →
    ∀ (m : OrbitMeasure P.dg.val A) (r : OrbitMeasure (P.measures x hx).dh (A.subgroupOf (torus G x))),
      MeasurePreserving (Subgroup.subgroupOfEquivOfLe h) r.dh m.dh →
      IsCompact (Set.univ : Set (LeftQuotient (A.subgroupOf (torus G x)))) →
    ∀ (U : ℕ → Set (LeftQuotient A)) (b : ℕ → C_c(rationalPoints G, ℝ)),
      (∀ k, IsCutoffLift A m.dh (U k) (b k)) → (∀ q, ∀ᶠ k in atTop, q ∈ U k) →
    ∀ (f g : SchwartzBruhat (Space G)) (dZ : Measure (Cartan G x)), dZ.IsAddHaarMeasure →
      let J := fun k => fixedCutoffPair P x hx (b k) f g
      let V := fun z : Cartan G x => (r.ν.real Set.univ : ℂ) * P.J z.val f * P.J z.val g
      (∀ k, Integrable (J k) dZ) ∧ Integrable V dZ ∧
      (∀ z, Tendsto (fun k => J k z) atTop (𝓝 (V z))) ∧
      Tendsto (fun k => ∫ z, ‖J k z - V z‖ ∂dZ) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ z, J k z ∂dZ) atTop (𝓝 (∫ z, V z ∂dZ))

end Langlands.Endoscopy.LieTrace
