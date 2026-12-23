import Langlands.Endoscopy.Generic.UnitaryFiltration
import Langlands.Endoscopy.Generic.ClassicalPatch
import Langlands.Endoscopy.Generic.ClassicalGerms

/-! # Character expansion at the unitary Whittaker orbit -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Tempered Whittaker
open UnitaryRegular QuasiSplitUnitary TraceCartan GeneralLinear
universe i v

/-- A character expansion on the specified Lie algebra, with the given
orbital distribution at the Whittaker point. The coefficient conclusion
uses multiplicity one for the individual representations. -/
def WhittakerExpansion {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction G Y] (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F Y)
    (dY : AdditiveHaarMeasure Y) (U : Subgroup G) (χ : U →* ℂˣ)
    (e : OpenPartialHomeomorph Y G) (X : Y) (R : Distribution Y) (N : Set Y) (dim : ℕ) : Prop :=
  ∃ (hs : β.IsSymm) (hn : β.Nondegenerate) (h₀ : 0 ∈ e.source) (h₁ : e 0 = 1),
    WhittakerLattices.{0,0,0,0} μ U χ ψ hs hn dY e X R dim ∧
    ∀ (I : Type i) (π : CharacterFamily.{0,i,v} G I),
      ∃ (O : Type) (_ : Fintype O) (a₀ : O) (x : O → Y) (b : ℕ) (f : Y → Fin b → F)
        (D : CharacterGerm.{i,0,0,0} I Y O)
        (hc : D.AtOne μ π e (pairingFourierSB ψ hs hn dY))
        (hr : ∀ a, SquareHomogeneous F (D.regular a) D.dim)
        (hl : ∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)),
        let A : GermModel.{0,i,v,0,0} ψ μ π O :=
          { Y := Y, β := β, symm := hs, nondeg := hn, dY := dY, D := D,
            x := x, e := e, zero := h₀, one := h₁, germ := hc, reg := hr, lower := hl }
        x a₀ = X ∧ D.regular a₀ = R ∧ D.dim = dim ∧ f ⁻¹' {f 0} = N ∧
        A.OrbitFiber f ∧ A.Orbital ∧ (∀ a, InvariantOrbital G (x a) (D.regular a)) ∧
        ((∀ j, ∀ Ω ℓ : functionals U χ (π.rep j), Ω.val ≠ 0 → ∃ z : ℂ, ℓ = z • Ω) →
          A.AtOrbit.{0,i,v,0,0,0} a₀ U χ ∧
          ∀ j, D.coeff j a₀ = indicator (Nontrivial (functionals U χ (π.rep j))))

/-- Normalize a single group measure before choosing the additive character
and the scale of the half-trace pairing. For each frame of the stabilizer,
the normalized orbital integral occurs in the actual character expansion. -/
def UnitaryCoefficientStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalGalois.localNormedField F
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    letI := LocalField.FiniteExtension.normedAlgebra F (Extension a)
    letI : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
    let G := groupOf (conjugation a) (n+1)
    let Y := lieSpace a (n+1)
    let U := (upperUnipotent (n+1) (Extension a)).subgroupOf G
    letI := unitaryLinearAdjoint a (n+1)
    ∀ [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [IsModuleTopology F Y]
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      [MeasurableSpace Y] [BorelSpace Y] (dY : AdditiveHaarMeasure Y)
      (e : OpenPartialHomeomorph Y G),
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (e y).val.val = NormedSpace.exp y.val) →
    ∃ (r : ℝ≥0) (_ : (r • μ).IsHaarMeasure), 0 < r ∧ (r • μ).IsMulRightInvariant ∧
      (∃ V ∈ 𝓝 (0 : Y), ∀ W ⊆ V, IsOpen W → IsCompact W →
        ∀ g : G, (r • μ).real ((fun y => g * e y * g⁻¹) '' W) = dY.measure.real W) ∧
      ∀ (ψ : UnitaryAdditiveCharacter F) (c : Fˣ),
      ∃ (x : Y) (L : AddSubgroup Y), x.val = opposite n (Extension a) ∧
        IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
        ∀ {J : Type} [Fintype J] [MeasurableSpace (J → F)] [BorelSpace (J → F)]
          (db : Measure (J → F)) [db.IsAddHaarMeasure] (C : (J → F) →L[F] Y) (w : ℂ),
          Function.Injective C → (∀ z : Y, Commute z.val x.val ↔ z ∈ C.range) →
          let q := (dY.measure.real (L : Set Y) : ℂ) / (db.real (C ⁻¹' (L : Set Y)) : ℂ)
          q ≠ 0 ∧ ∃ T : OrbitTerm (r • μ) Y, T.x = x ∧ T.weight = w ∧ T.FrameMass e C db q ∧
            WhittakerExpansion.{i,v} (r • μ) ψ ((c : F) • lieTrace a (n+1)) dY U
              (unitaryWhittaker (conjugation a) n ψ c) e x T.integral
              {y : Y | IsNilpotent y.val} ((n+1)*n)

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.WhittakerExpansion
#check Langlands.Endoscopy.Generic.UnitaryCoefficientStatement
