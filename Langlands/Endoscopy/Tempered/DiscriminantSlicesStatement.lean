import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.Endoscopy.Tempered.HomogeneousRayStatement

/-! # Regular slices from self-dual semisimple terms and matched lattices -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Module Weighted HarmonicAnalysis HarmonicAnalysis.UnitConjugation NormedSpace
open LinearMap (BilinForm)

universe f g y v j i o k

/-- The centralizer frame need only be regular near the comparison points.
For the semisimple terms, use the intrinsic self-dual mass convention. -/
def DiscriminantSlicesStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [IsUltrametricDist Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {R : Type v} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R]
    (ι : Y →L[F] R) (ρ : G →* R) (t : R →ₗ[F] F) (e : OpenPartialHomeomorph Y G)
    (ψ : UnitaryAdditiveCharacter F) (β : BilinForm F Y) (d : Y → Y →ₗ[F] Y) (dy : Measure Y)
    {J : Type j} [Fintype J] [DecidableEq J] [MeasurableSpace (J → F)] [BorelSpace (J → F)]
    (db : Measure (J → F)) [db.IsAddHaarMeasure] (χ : Y → J → F) (C : Y → (J → F) →L[F] Y)
    (k : J → ℕ) (s : Fˣ) {I : Type i} {O : Type o}
    (A : OrbitRow μ Y) (D : CharacterGerm.{i,y,o,k} I Y O)
    (N : O → OrbitTerm μ Y) (Δ : O → ℂ) (b : J → F),
    letI : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
    let X := fun j => (A.term j).x
    let x := fun r => (N r).x
    Topology.IsEmbedding ι → Function.Injective ρ → 0 ∈ e.source → e 0 = 1 →
    (∀ z ∈ e.source, ρ (e z) = exp (ι z)) → (∀ g : G, ∀ y, ι (g • y) = ρ g * ι y * ρ g⁻¹) →
    (∀ z u, t (z * u) = t (u * z)) → (∀ y z, ι (d y z) = ι y * ι z - ι z * ι y) →
    (∀ y z, β y z = t (ι y * ι z)) → β.Nondegenerate → dy = pairingSelfDualMeasure ψ β →
    (∀ r, D.regular r = (N r).integral) →
    (∀ r l, ∀ g : G, g • x r = x l → r = l) → (∀ j l, ∀ g : G, g • X j = X l → j = l) →
    (∀ r, ∃ g : G, (s ^ 2) • (g • x r) = x r) →
    ‖(s : F)‖ < 1 → D.dim = ∑ j, 2 * k j → 0 < A.count →
    Continuous χ → (∀ g : G, ∀ y, χ (g • y) = χ y) →
    (∀ (u : Fˣ) y z, χ y = χ z → χ (u • y) = χ (u • z)) →
    (∀ j, χ (X j) = b) → (∀ y, χ y = b → ∃ j, ∃ g : G, g⁻¹ • X j = y) →
    Continuous C → (∀ (g : G) y v, g • C y v = C (g • y) v) →
    (∀ (u : Fˣ) y v, C (u • y) v = C y (fun j => (u : F) ^ k j * v j)) →
    (∀ r, ∃ q : Y →L[F] (J → F), HasStrictFDerivAt χ q (x r) ∧
      q.range = ⊤ ∧ q.ker = (d (x r)).range) →
    (∀ r, Function.Injective (C (x r)) ∧
      ∀ᶠ y in 𝓝 (x r), ∀ z, Commute (ι z) (ι y) ↔ z ∈ (C y).range) →
    (∀ r, finrank F (d (x r)).range = D.dim) →
    (∀ r, ∃ L : AddSubgroup Y, IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
      (∀ y, (∀ z ∈ L, ψ.complex (β z (d (x r) y)) = 1) ↔
        y ∈ L ⊔ (LinearMap.ker (d (x r))).toAddSubgroup) ∧
      let c := (dy.real (L : Set Y) : ℂ) / (db.real ((C (x r)) ⁻¹' (L : Set Y)) : ℂ)
      c ≠ 0 ∧ (N r).FrameMass e (C (x r)) db c) →
    (∀ r j, x r ∈ closure (Set.range (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X j))) →
      detModuloKernel (d (X j)) ≠ 0 ∧ (A.term j).SelfDualMass ψ β e (d (X j)) 1 ∧
      (A.term j).weight = Δ r * (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (detModuloKernel (d (X j)))) : ℂ)) →
    A.RegularSlices D s Δ

end Langlands.Endoscopy.Tempered
