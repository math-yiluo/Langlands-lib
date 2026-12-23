import Langlands.Endoscopy.Weighted.GradedWalls
import Langlands.Endoscopy.Weighted.RaoInverse
import Langlands.Endoscopy.Weighted.RaoLevi
import Langlands.Endoscopy.Weighted.RaoDomain
import Langlands.Endoscopy.Weighted.RaoTerminal
import Langlands.Endoscopy.Weighted.RaoRealization
import Langlands.Endoscopy.Weighted.DensityComponents

/-! # A finite cover of the moving quotient from unipotent and height data -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight TorusCancellation

universe t e u v w z

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

open _root_.CategoryTheory Langlands.AlgebraicGeometry.PointTopology
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.Weighted.RationalLie

variable {I : Type} [Fintype I] {S : Finset (I → ℤ)} {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G} {δ : Torus F I → ℝ≥0}

/-- The weight and vector data on the original radical. The degree-zero
chart is only an index for the types of the Levi and extremal data. -/
def RaoWeights (Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
    (P : MovingOrbit F I B H) {R : RadicalOrbit F S} (j : rationalPoints R.G →* G)
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E) (P₀ : Finset E) (H₀ : G → Finset E → a) : Prop :=
  ∀ W : OrbitChart.{t,max u w} R 0,
    ∃ (L : W.LeviData Φ a) (D : OrbitChart.ExtremalData L),
      (∀ i, L.α i ∉ P₀) ∧
      (∀ ω, R.AlgebraicVector (fun g => D.rep ω g (D.v ω))) ∧
      (∀ n : RationalPoint.unipotent R.χ, ∀ T ∈ parabolics Φ a, ∀ i, let ω := D.index T i
        ‖D.rep ω n.val⁻¹ (D.v ω)‖ ^ D.s = Real.exp (-D.weight ω (H₀ (j n.val) T))) ∧
      (∀ᶠ b in 𝓝[positions F S] 1, ∀ g, P.v b g =
        twistedWeight Φ a (modified a (H₀ g) L.α (parameters L.χ L.c b))) ∧
      GradedWalls Q Φ a P₀ H₀ L.α L.c D.q D.ψ D.s ∧
      ∀ ω, ∃ T ∈ parabolics Φ a, ∃ i, ω = D.index T i ∧
        ∀ β ∈ T, 0 ≤ D.weight ω (restrictedRoot a β)

/-- Geometric hypotheses for a moving orbit. The semisimple point is `o`,
the unipotent factor is `p₀` and the shifted point is `P.p b`. -/
def RaoGeometry (Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
    (P : MovingOrbit F I B H) : Prop :=
  ∃ (R : RadicalOrbit F S) (_ : IsTopologicalGroup (rationalPoints R.G))
    (j : rationalPoints R.G →* G) (d₀ : ℂ),
    ContinuousAt (fun b => (R.a b : rationalPoints R.G)) 1 ∧ Topology.IsClosedEmbedding j ∧
    Q.D.P.U = (RationalPoint.unipotent R.χ).map j ∧
    (∃ (E : Type e) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (_ : FiniteDimensional ℝ E) (Φ : Finset E) (a : Submodule ℝ E)
        (P₀ : Finset E) (H₀ : G → Finset E → a),
      IsRootSet Φ ∧ IsLeviSpace Φ a ∧ IwasawaHeights Q.D.P Φ a P₀ H₀ ∧
        RaoWeights Q P (R := R) j Φ a P₀ H₀) ∧
    ∃ (G₀ : GroupScheme (AlgebraicGeometry.Spec (CommRingCat.of F)))
      (_ : AlgebraicGeometry.IsAffine G₀.X.left) (_ : AlgebraicGeometry.IsAffineHom G₀.X.hom)
      (_ : AlgebraicGeometry.Smooth G₀.X.hom)
      (χ : (Gm (AlgebraicGeometry.Spec (CommRingCat.of F))).toGrp ⟶ G₀)
      (X₀ : RationalLie.Space G₀) (β : LinearMap.BilinForm F (RationalLie.Space G₀))
      (α : Type) (_ : Fintype α) (i : (α → F) →ₗ[F] RationalLie.Space G₀)
      (k : G₀ ⟶ R.G) (p₀ : rationalPoints G₀)
      (f : letI : TopologicalSpace (rationalPoints G₀) := rationalPointTopology F G₀.X
           rationalPoints G₀ ≃ₜ* M)
      (o y₀ : Y) (L : Subgroup M) (dl : Measure L),
      β.IsSymm ∧ β.Nondegenerate ∧ β.lieInvariant (RationalLie.Space G₀) ∧
      (∀ q ∈ (Dynamic.parabolic χ).rationalPoints, ∀ a b, β (q • a) (q • b) = β a b) ∧
      ((∃ Y, IsSl2Triple (Lie.cocharacterLieVector χ) X₀ Y) ∨
        (X₀ = 0 ∧ Lie.cocharacterLieVector χ = 0)) ∧
      Function.Injective i ∧ LinearMap.range i = RationalLie.weightsFrom χ 2 ∧
      (∀ q, rationalPoints.map k q ∈ RationalPoint.levi R.χ) ∧
      (∀ b q, Commute (R.a b).val (rationalPoints.map k q)) ∧ IsLieExponential G₀ X₀ p₀ ∧
      y₀ = C.right o (f p₀) ∧ A = C.centralizer y₀ ∧
      IsCompact (L : Set M) ∧ dl.IsHaarMeasure ∧
      (∀ g : M, ∃ q ∈ (Dynamic.parabolic χ).rationalPoints.map f.toMonoidHom,
        ∃ l ∈ L, q * l = g) ∧
      (∀ l : L, Q.D.P.i l.val ∈ Q.D.P.K) ∧
      (∀ (l : L) (n : Q.D.P.U), (Q.D.P.i l.val)⁻¹ * n.val * Q.D.P.i l.val ∈ Q.D.P.U) ∧
      (∀ q, Q.D.P.i (f q) = j (rationalPoints.map k q)) ∧
      (∀ g, B.left (j g) (Q.D.P.j o) = B.right (Q.D.P.j o) (j g)) ∧
      ∀ᶠ b in 𝓝[positions F S] 1,
        P.p b = B.left (j (R.a b).val) (Q.D.P.j y₀) ∧ P.δ b = d₀ * R.factor b

/-- Obtain the finite cover with the prescribed quotient measure, including
all components and the polynomial vectors for the modified weight. -/
def RaoCoverStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] {X : Type v} [TopologicalSpace X]
    [T2Space X] {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    {δ : Torus F I → ℝ≥0} (Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
    [Q.D.dm.IsMulRightInvariant] (P : MovingOrbit F I B H)
    {A₀ : Subgroup G} {le : A₀ ≤ H} {ν : OrbitMeasure Q.D.dg A₀},
    Components le ν Q.D.r → Dense (positions F S) →
    (∀ᶠ b in 𝓝[positions F S] 1, Q.D.P.j (Q.p b) = P.p b) →
    Q.D.P.U ≤ P.ω.ker → IsLocallyConstant P.ω → (∀ g, ‖(P.ω g : ℂ)‖ = 1) →
    IsLocallyConstant P.f → HasCompactSupport P.f → RaoGeometry.{t,e,u,v,w,z} Q P →
    (P.restrict le).Cover.{t,max u w,e,u,v} S ν.ν

end Langlands.Endoscopy.Weighted.Unramified
