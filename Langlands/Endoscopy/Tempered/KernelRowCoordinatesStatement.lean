import Langlands.Endoscopy.Tempered.EquivariantRowStatement
import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.Endoscopy.Tempered.KernelRowsStatement

/-! # Measured coordinates of a regular Lie kernel row -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis LieKernel NormedSpace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe i o k

set_option maxHeartbeats 1600000 in
/-- Transport a regular row to linear coordinates. Compute the Lie
discriminant and self-dual Cartan mass there using the conjugated
adjoint endomorphism. Pull back incidence and all regular slices. -/
def KernelRowCoordinatesStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (A : OrbitRow P.dg.val (Space G))
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace F Z] [FiniteDimensional F Z]
    [MeasurableSpace Z] [BorelSpace Z] [MulAction H Z]
    (b : rationalPoints G ≃ₜ* H) (L : Space G ≃L[F] Z) (β : LinearMap.BilinForm F Z)
    (u : Space G → rationalPoints G) (e : Z → H),
    letI : IsModuleTopology F Z := isModuleTopologyOfFiniteDimensional
    (∀ g : rationalPoints G, ∀ y, L (g • y) = b g • L y) →
    (∀ y z, β (L y) (L z) = P.pairing.form y z) → (∀ y, b (u y) = e (L y)) →
    (∀ j, Regular G (A.term j).x) →
    ∃ T : Fin A.count → OrbitTerm (P.dg.val.map b) Z,
      (∀ j, let x := (A.term j).x
            (T j).x = L x ∧
            (∀ (s : Fˣ) y, y ∈ closure (Set.range (fun p : ℕ × rationalPoints G =>
                (s ^ 2) ^ p.1 • (p.2⁻¹ • x))) ↔
              L y ∈ closure (Set.range (fun p : ℕ × H => (s ^ 2) ^ p.1 • (p.2⁻¹ • (T j).x)))) ∧
            ∀ d : Z →ₗ[F] Z, (∀ z, d (L z) = L ⁅x, z⁆) →
              detModuloKernel d = lieDiscriminant F x ∧
              ∀ m, (T j).SelfDualMass ψ β e d m →
                (A.term j).FrameMass u (Cartan G x).subtype (P.dZ x) m) ∧
      ∀ {I : Type i} {O : Type o} (D : CharacterGerm.{i,0,o,k} I (Space G) O)
        (D' : CharacterGerm.{i,0,o,k} I Z O) (s : Fˣ) (Δ : O → ℂ) (w : Fin A.count → ℂ),
        D.dim = D'.dim → (∀ r φ, D'.regular r φ = D.regular r (Hecke.TestFunction.pullback L.toHomeomorph φ)) →
        ((OrbitRow.mk A.count T).withWeights w).RegularSlices D' s Δ →
        (A.withWeights w).RegularSlices D s Δ

end Langlands.Endoscopy.Tempered
