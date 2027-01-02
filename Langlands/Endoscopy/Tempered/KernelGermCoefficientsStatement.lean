import Langlands.Endoscopy.Tempered.RationalGermSlicesStatement
import Langlands.Endoscopy.Tempered.CompactKernelsStatement

/-! # Regular coefficients with the Fourier transform of the orbital kernel -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel KernelRows
open Generic Whittaker
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped NNReal _root_.Matrix.Norms.Elementwise

universe i v o k

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 120000

/-- `W` records which matrix characters can be used at a given nilpotent.
Require a polar filtration for one of these characters at every regular
nilpotent, uniformly in the Haar measures. -/
def RegularMatrixTests {F E Idx : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [NontriviallyNormedField E] [NormedAlgebra F E]
    [FiniteDimensional F E] [Fintype Idx] [DecidableEq Idx]
    {H : Subgroup (Matrix Idx Idx E)ˣ} {Z : Submodule F (Matrix Idx Idx E)}
    [MulAction H Z] (ψ : UnitaryAdditiveCharacter F) (R : Z → Prop) (dim : ℕ)
    (β : LinearMap.BilinForm F Z) (e : OpenPartialHomeomorph Z H)
    (W : Z → (V : Subgroup H) → (V →* ℂˣ) → Prop) : Prop :=
  letI : IsModuleTopology F Z := isModuleTopologyOfFiniteDimensional
  ∀ [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Z] [BorelSpace Z]
    (d : Z → Module.End F Z), (∀ y z, (d y z).val = y.val * z.val - z.val * y.val) →
    ∀ y, R y → IsNilpotent y.val ∧ Module.finrank F (LinearMap.range (d y)) = dim ∧
      ∃ (V : Subgroup H) (ξ : V →* ℂˣ), W y V ξ ∧
        ∀ (dh : Measure H) [dh.IsHaarMeasure] (dZ : AdditiveHaarMeasure Z),
          PolarFiltration.{0,0} dh V ξ ψ β dZ e y (d y)

/-- The germ for a compact normalized kernel, with explicit changes of
measure and Whittaker characters pulled back to the rational group. -/
def KernelGermCoefficients {F E Idx : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CompleteSpace F] [CharZero F]
    [NontriviallyNormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
    [Fintype Idx] [DecidableEq Idx]
    (K : Type) [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {H : Subgroup (Matrix Idx Idx E)ˣ} {Z : Submodule F (Matrix Idx Idx E)}
    [MulAction H Z] (b : rationalPoints G ≃ₜ* H) (L : Space G ≃L[F] Z)
    (ψ : UnitaryAdditiveCharacter F) (R : Z → Prop) (dim : ℕ)
    (B : Pairing G) (β : LinearMap.BilinForm F Z)
    (u : OpenPartialHomeomorph (Space G) (rationalPoints G))
    (W : Z → (V : Subgroup H) → (V →* ℂˣ) → Prop) : Prop :=
  IsConnectedReductive G →
  ∀ [T2Space (rationalPoints G)] [LocallyCompactSpace (rationalPoints G)]
    [TotallyDisconnectedSpace (rationalPoints G)]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [ContinuousSMul H Z] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Z] [BorelSpace Z]
    {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    {I : Type i} {π : CharacterFamily.{0,i,v} (rationalPoints G) I} {O : Type o} [Fintype O],
    letI : IsModuleTopology F (Space G) := ⟨rfl⟩
    letI : IsModuleTopology F Z := isModuleTopologyOfFiniteDimensional
    ∀ (h₀ : 0 ∈ u.source) (h₁ : u 0 = 1) (dy : AdditiveHaarMeasure (Space G))
      (D : CharacterGerm.{i,0,o,k} I (Space G) O) (Y : O → Space G)
      (hg : D.AtOne dg π u (pairingFourierSB ψ B.symmetric B.nonsingular dy))
      (hr : ∀ r, SquareHomogeneous F (D.regular r) D.dim)
      (hl : ∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j))
      {n : ℕ} (f : Space G → Fin n → F),
      let A : GermModel.{0,i,v,o,k} ψ dg π O :=
        { Y := Space G, β := B.form, symm := B.symmetric, nondeg := B.nonsingular,
          dY := dy, D := D, x := Y, e := u, zero := h₀, one := h₁, germ := hg, reg := hr, lower := hl }
      A.OrbitFiber f → (∀ r, R (L (Y r))) → D.dim = dim →
      ∃ (c l : ℝ≥0) (a : O → ℝ≥0) (P : Kernel G ψ),
        letI := P.dg.property
        let D' : CharacterGerm.{i,0,o,k} I (Space G) O :=
          { D with regular := fun r => (a r : ℂ) • D.regular r,
                   coeff := fun j r => ((c : ℂ) / (l : ℂ)) * D.coeff j r / (a r : ℂ),
                   lowerCoeff := fun j r => ((c : ℂ) / (l : ℂ)) * D.lowerCoeff j r }
        0 < c ∧ 0 < l ∧ (∀ r, a r ≠ 0) ∧ P.pairing = B ∧ P.dg.val = c • dg ∧
        P.dg.val.IsMulRightInvariant ∧ P.dx = l • dy.measure ∧
        P.dx.map L = pairingSelfDualMeasure ψ β ∧ CompactNormalized P.measures ∧ P.IsKernel ∧
        D'.AtOne P.dg.val π u P.hat ∧ (∀ r, SquareHomogeneous F (D'.regular r) D'.dim) ∧
        StableRowSlices (K := K) ψ P.dg.val P.pairing u D' Y ∧
        ∀ r, ∃ (V : Subgroup H) (ξ : V →* ℂˣ), W (L (Y r)) V ξ ∧
          let U := V.comap b.toMonoidHom
          let χ := ξ.comp (b.toMonoidHom.subgroupComap V)
          (∀ j, ∀ Ω ℓ : functionals U χ (π.rep j), Ω.val ≠ 0 → ∃ z : ℂ, ℓ = z • Ω) →
          ∀ j, D'.coeff j r = indicator (Nontrivial (functionals U χ (π.rep j)))

/-- Choose a compact normalized kernel for the germ measure and its trace
pairing, then compute regular coefficients on that kernel's Fourier side. -/
def KernelGermCoefficientsStatement : Prop :=
  ∀ {F E Idx K : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CompleteSpace F] [CharZero F]
    [NontriviallyNormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
    [Fintype Idx] [DecidableEq Idx] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {H : Subgroup (Matrix Idx Idx E)ˣ} {Z : Submodule F (Matrix Idx Idx E)}
    [MulAction H Z] {b : rationalPoints G ≃ₜ* H} {L : Space G ≃L[F] Z}
    {ψ : UnitaryAdditiveCharacter F} {R : Z → Prop} {dim : ℕ}
    {B : Pairing G} {β : LinearMap.BilinForm F Z}
    {u : OpenPartialHomeomorph (Space G) (rationalPoints G)} {e : OpenPartialHomeomorph Z H}
    {W : Z → (V : Subgroup H) → (V →* ℂˣ) → Prop},
    RationalGermSlices.{i,v,o,k} K b L R dim B β u e →
    RegularMatrixTests ψ R dim β e W →
    KernelGermCoefficients.{i,v,o,k} K b L ψ R dim B β u W

end Langlands.Endoscopy.Tempered
