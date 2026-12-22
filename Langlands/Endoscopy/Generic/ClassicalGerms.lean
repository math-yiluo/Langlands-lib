import Langlands.Endoscopy.Generic.AdjointChart
import Langlands.Endoscopy.Generic.PreparedExpansion
import Langlands.Endoscopy.Generic.EvenPreparation
import Langlands.Endoscopy.Generic.UnitaryPreparation

/-! # Character coefficients at prescribed regular nilpotent matrices -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation HarmonicAnalysis.Distribution
open MeasureTheory Filter Whittaker
universe i v r w

/-- The concrete geometry, the expansion under local Howe bounds, and the
regular coefficient formula at each orbit admitting Whittaker lattices. -/
def ClassicalGerms {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [DistribMulAction G Y] (β : LinearMap.BilinForm F Y)
    (chart : OpenPartialHomeomorph Y G → Prop) (N : Set Y) (P : Y → Prop) (d : ℕ) : Prop :=
  ∃ (_ : LocallyCompactSpace G) (_ : SecondCountableTopology G) (_ : NonarchimedeanGroup G)
    (_ : TotallyDisconnectedSpace G) (_ : IsModuleTopology F Y) (_ : ContinuousSMul G Y)
    (_ : SMulCommClass G F Y) (_ : μ.IsMulRightInvariant) (_ : μ.Regular)
    (hs : β.IsSymm) (hn : β.Nondegenerate),
    (∀ (g : G) x y, β (g • x) (g • y) = β x y) ∧
    (∃ e : OpenPartialHomeomorph Y G, 0 ∈ e.source ∧ e 0 = 1 ∧ chart e) ∧
    (∀ y ∈ N, ∃ R, QuotientOrbital μ y R) ∧
    ∀ (X : Y) (R₀ : Distribution Y), P X → QuotientOrbital μ X R₀ →
      ∀ I : Type i, ∃ (O : Type) (_ : Fintype O) (a₀ : O) (x : O → Y)
        (b : ℕ) (χ : Y → Fin b → F) (D : CharacterGerm.{i,0,0,0} I Y O),
        x a₀ = X ∧ (∀ a, P (x a)) ∧ χ ⁻¹' {χ 0} = N ∧ D.dim = d ∧ D.regular a₀ = R₀ ∧
        D.InvariantFiber (G := G) χ ∧
        ∀ [MeasurableSpace Y] [BorelSpace Y] (ψ : UnitaryAdditiveCharacter F)
          (dY : AdditiveHaarMeasure Y) (π : CharacterFamily.{0,i,v} G I)
          (e : OpenPartialHomeomorph Y G) (h0 : 0 ∈ e.source) (h1 : e 0 = 1) (t : ℕ → Fˣ),
          let T := pairingFourierSB ψ hs hn dY
          chart e → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
          (∀ i (Q : Distribution Y),
            (∀ (φ : SchwartzBruhat Y) f, InChart e φ f →
              Character.distribution μ (π.rep i) (π.adm i) f = Q (T φ)) →
            let R n := dilateDistribution (t n ^ 2) Q
            LatticeInvariance G R → LocalHoweBounds N R) →
          ∃ (c : I → O → ℂ) (c' : I → D.K → ℂ)
            (hc : (D.withCoefficients c c').AtOne μ π e T)
            (hr : ∀ a, SquareHomogeneous F (D.regular a) D.dim)
            (hl : ∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)),
            let A : GermModel.{0,i,v,0,0} ψ μ π O :=
              { Y := Y, β := β, symm := hs, nondeg := hn, dY := dY, D := D.withCoefficients c c',
                x := x, e := e, zero := h0, one := h1, germ := hc, reg := hr, lower := hl }
            A.OrbitFiber χ ∧ A.Orbital ∧ (∀ a, InvariantOrbital G (x a) (D.regular a)) ∧
            ∀ a U ξ, GermModel.Lattices.{0,i,v,0,0,r} A a U ξ →
              GermModel.AtOrbit.{0,i,v,0,0,r} A a U ξ ∧
              ∀ i, c i a = indicator (Nontrivial (functionals U ξ (π.rep i)))

open EvenOrthogonal UnitaryRegular QuasiSplitUnitary TraceCartan
open scoped _root_.Matrix

/-- Specialization to the even orthogonal and quasi-split unitary Lie algebras
with a prescribed normalization of the trace and of the regular distribution. -/
def ClassicalGermsStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] {K : PadicField.{0} p} (T : K.TopologicalData),
    let F := K.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
    letI := t2Space_of_finiteDimensional F F
    ∀ (m : ℕ) (d c : Fˣ),
    let G := evenPoints m d
    let Y := EvenOrthogonal.lieSpace m d
    letI := evenLinearAdjoint m d
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
      ClassicalGerms.{i,v,r} μ ((c : F) • EvenOrthogonal.lieTrace m d)
        (fun e => ∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val)
        {y : Y | IsNilpotent y.val}
        (fun X => IsNilpotent X.val ∧ X.val ^ (2*m) ≠ 0 ∧ EvenNegative.{w} m d X.val)
        (2*m*(m+1))) ∧
  (∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) (c : Fˣ),
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    let G := groupOf (conjugation a) (n+1)
    let Y := UnitaryRegular.lieSpace a (n+1)
    letI := unitaryLinearAdjoint a (n+1)
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
      ClassicalGerms.{i,v,r} μ ((c : F) • UnitaryRegular.lieTrace a (n+1))
        (fun e => ∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val)
        {y : Y | IsNilpotent y.val}
        (fun X => IsNilpotent X.val ∧ X.val ^ n ≠ 0 ∧
          ∃ t : Fin n → Extension a, (∀ k, t k ≠ 0) ∧ X.val = (upper t)ᵀ)
        ((n+1)*n))

end Langlands.Endoscopy.Generic
