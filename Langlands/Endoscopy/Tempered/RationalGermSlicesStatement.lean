import Langlands.Endoscopy.Tempered.MatrixKernelSlicesStatement
import Langlands.Endoscopy.Tempered.MatrixWhittakerGermStatement

/-! # One normalization for rational slices and Whittaker coefficients -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel NormedSpace
open Generic Filter Whittaker
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped NNReal _root_.Topology _root_.Matrix.Norms.Elementwise

universe i v o k

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

/-- Every kernel with the indicated Haar measure and pairing yields
weighted regular slices for every regular stable class and its chosen row.
The index is fixed by incidence with the contracting conjugacy classes. -/
def StableRowSlices {F K : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (ψ : UnitaryAdditiveCharacter F)
    (dg : Measure (rationalPoints G)) (B : Pairing G) (u : Space G → rationalPoints G)
    {I : Type i} {O : Type o} (D : CharacterGerm.{i,0,o,k} I (Space G) O)
    (Y : O → Space G) : Prop :=
  ∀ P : Kernel G ψ, P.dg.val = dg → P.pairing = B →
  ∀ (A : OrbitRow P.dg.val (Space G)) (x : Space G),
    let X := fun j => (A.term j).x
    Regular G x → LieOrbitRepresentatives (rationalPoints G) (stable G K x) X →
    (∀ j, Regular G (X j)) →
    ∃ m : Fin A.count → ℝ≥0, (∀ j, lieDiscriminant F (X j) ≠ 0) ∧
      ∀ s : Fˣ, ‖(s : F)‖ < 1 → ∃ J : O → Fin A.count,
        (∀ r j, Y r ∈ closure (Set.range (fun p : ℕ × rationalPoints G =>
          (s ^ 2) ^ p.1 • (p.2⁻¹ • X j))) ↔ j = J r) ∧
        KernelRows.MassSlices P A u D s J (fun j => (m j : ℂ))

/-- The same normalized germ enters the slice calculation and the
Whittaker lattice test. The two Haar scalars and the separate changes of
regular orbital measures are explicit. -/
def RationalGermSlices {F E Idx : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CompleteSpace F] [CharZero F]
    [NontriviallyNormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
    [Fintype Idx] [DecidableEq Idx]
    (K : Type) [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {H : Subgroup (Matrix Idx Idx E)ˣ} {Z : Submodule F (Matrix Idx Idx E)}
    [MulAction H Z] (b : rationalPoints G ≃ₜ* H) (L : Space G ≃L[F] Z)
    (R : Z → Prop) (dim : ℕ) (B : Pairing G) (β : LinearMap.BilinForm F Z)
    (u : OpenPartialHomeomorph (Space G) (rationalPoints G)) (e : OpenPartialHomeomorph Z H) :
    Prop :=
  ∀ [T2Space (rationalPoints G)] [LocallyCompactSpace (rationalPoints G)]
    [TotallyDisconnectedSpace (rationalPoints G)]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [ContinuousSMul H Z] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Z] [BorelSpace Z]
    {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    {ψ : UnitaryAdditiveCharacter F} {I : Type i}
    {π : CharacterFamily.{0,i,v} (rationalPoints G) I} {O : Type o} [Fintype O],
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
      let X := fun r => L (Y r)
      A.OrbitFiber f → (∀ r, R (X r)) → D.dim = dim →
      ∃ (c l : ℝ≥0) (_ : 0 < c) (_ : 0 < l) (_ : (c • dg).IsHaarMeasure)
        (_ : (c • dg).IsMulRightInvariant) (_ : ((c • dg).map b).IsHaarMeasure)
        (ν : AdditiveHaarMeasure (Space G)) (dZ : AdditiveHaarMeasure Z) (a : O → ℝ≥0)
        (d : Z → Z →ₗ[F] Z),
        let D' : CharacterGerm.{i,0,o,k} I (Space G) O :=
          { D with regular := fun r => (a r : ℂ) • D.regular r,
                   coeff := fun j r => ((c : ℂ) / (l : ℂ)) * D.coeff j r / (a r : ℂ),
                   lowerCoeff := fun j r => ((c : ℂ) / (l : ℂ)) * D.lowerCoeff j r }
        ∃ (hg' : D'.AtOne (c • dg) π u (pairingFourierSB ψ B.symmetric B.nonsingular ν))
          (hr' : ∀ r, SquareHomogeneous F (D'.regular r) D'.dim),
          let A' : GermModel.{0,i,v,o,k} ψ (c • dg) π O :=
            { A with dY := ν, D := D', germ := hg', reg := hr' }
          ν.measure = l • dy.measure ∧ ν.measure = pairingSelfDualMeasure ψ B.form ∧
          ν.measure.map L = dZ.measure ∧ dZ.measure = pairingSelfDualMeasure ψ β ∧
          (∀ r, a r ≠ 0) ∧ (∀ y z, (d y z).val = y.val * z.val - z.val * y.val) ∧
          A'.OrbitFiber f ∧ StableRowSlices (K := K) ψ (c • dg) B u D' Y ∧
          ∀ (r : O) (U : Subgroup (rationalPoints G)) (χ : U →* ℂˣ)
            (V : Subgroup H) (ξ : V →* ℂˣ),
            IsNilpotent (X r).val → Module.finrank F (LinearMap.range (d (X r))) = D'.dim →
            (∀ g, b g ∈ V ↔ g ∈ U) → (∀ (w : U) (z : V), b w = z → χ w = ξ z) →
            PolarFiltration.{0,0} ((c • dg).map b) V ξ ψ β dZ e (X r) (d (X r)) →
            WhittakerLattices.{0,0,0,0} (c • dg) U χ ψ B.symmetric B.nonsingular ν u (Y r)
              (D'.regular r) D'.dim ∧
            ((∀ j, ∀ Ω ℓ : functionals U χ (π.rep j), Ω.val ≠ 0 → ∃ z : ℂ, ℓ = z • Ω) →
              ∀ j, D'.coeff j r = indicator (Nontrivial (functionals U χ (π.rep j))))

/-- Matrix incident data give normalized slices and the Whittaker test
over the rational Lie algebra in any compatible matrix coordinates. -/
def RationalGermSlicesStatement : Prop :=
  ∀ {F E Idx J K : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CompleteSpace F] [CharZero F]
    [NontriviallyNormedField E] [NormedAlgebra F E] [FiniteDimensional F E] [IsUltrametricDist E]
    [Fintype Idx] [DecidableEq Idx] [Fintype J] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {H : Subgroup (Matrix Idx Idx E)ˣ} {Z : Submodule F (Matrix Idx Idx E)}
    [MulAction H Z] {R : Z → Prop} {dim : ℕ} {β₀ : LinearMap.BilinForm F Z} {χ : Z → J → F},
    MatrixIncidentData.{i,o,k} H Z R β₀ χ dim →
    ∀ (b : rationalPoints G ≃ₜ* H) (L : Space G ≃L[F] Z) (B : Pairing G) (c : Fˣ)
      (u : OpenPartialHomeomorph (Space G) (rationalPoints G)) (e : OpenPartialHomeomorph Z H)
      (t : E →ₗ[F] F),
      let β := (c : F) • β₀
      (∀ g : rationalPoints G, ∀ y, L (g • y) = b g • L y) →
      (∀ y z, (L ⁅y, z⁆).val = (L y).val * (L z).val - (L z).val * (L y).val) →
      (∀ y z, B.form y z = β (L y) (L z)) → (∀ y, b (u y) = e (L y)) →
      0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
      (∀ (g : H) (y : Z), (g • y).val = g.val.val * y.val * (g⁻¹).val.val) →
      (∀ y z, β y z = t (Matrix.trace (y.val * z.val))) →
      (∀ x, Regular G x → ∀ {s : ℕ} (X : Fin s → Space G),
        LieOrbitRepresentatives (rationalPoints G) (stable G K x) X →
        (∀ j, Regular G (X j)) →
        0 < s ∧ (∀ j, χ (L (X j)) = χ (L x)) ∧
        (∀ j, ∃ p : Polynomial F, p.Separable ∧ Polynomial.aeval (L (X j)).val p = 0) ∧
        ∀ z, χ z = χ (L x) → ∃ j, ∃ h : H, h⁻¹ • L (X j) = z) →
      RationalGermSlices.{i,v,o,k} K b L R dim B β u e

end Langlands.Endoscopy.Tempered
