import Langlands.Endoscopy.Weighted.DescentStableClass
import Langlands.Endoscopy.Weighted.DiagramDescentTransport
import Langlands.Endoscopy.Weighted.DiagramTorusConjugacy

/-! # The descent family of the matching locus, built from centralizer diagrams

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.4,
pp. 150–152, with the lemma of Waldspurger, *L'endoscopie tordue n'est pas si
tordue*, §3.8. The matching locus is the set of rational points of the
geometric class of `exp(Z₀) · η`. For each representative `y` of
`M(F) \ Y_η / I_η` the centralizer `M_{yηy⁻¹}` carries a diagram, and the
rational classes of its stable toral class, carried into `M` by the inclusion
of `M_{yηy⁻¹}`, index the rational classes of the locus at `y`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open TwistedConjugacy
open scoped GeometricLie CategoryTheory.MonObj TensorProduct

universe v i

/-- W4 §§5.2–5.4, pp. 150–152, with the lemma of [9] §3.8, on geometric
points of an affine group scheme `M` of finite type over a field `F` of
characteristic zero with algebraic closure `K`. The Galois group
`Γ = Aut(K/F)` acts on `M(K)`, on its Lie algebra and on the twisted space
`X` over `M(K)`, compatibly with both translations, and fixes the base point
`η`. `h : D ⟶ M` is a closed connected reductive subgroup with geometric
points `N = M_η(K)`; `I` (for `I_η = Z_M^θ M_η`) contains `N` as a normal
subgroup, centralizes `η`, and lies in the join of `N` and a subgroup `C`
acting trivially on the Lie algebra. `t` represents `M(F) \ Y_η / I_η`.
`exp` is equivariant for `M(K)` and `Γ` and injective on the stable domain
`V`. The diagram `g`, with maximal torus `k` of `D` and toral coordinates
`x`, gives the toral Lie vector `Z₀ ∈ V` of `M`; its geometric class
`N · Z₀` is `Γ`-stable, and `exp(Z₀) η` is strongly regular in the sense
`Z_M(exp(Z₀) η) ⊆ I_η`. For each `y`, `n y` is a diagram on a closed
subgroup `f y : (n y).group ⟶ M` whose geometric points are
`t y · N · (t y)⁻¹`, that is, `M_{yηy⁻¹}`.

Then there are cocharacter identifications `e y` realizing torus transports
from `g` to `n y`. For any such identifications `e` (for instance those
given by a shift datum) and any sets `S y` representing the
`(n y).group(F)`-classes in the stable toral classes `V y` of `n y` at the
transported coordinates: the inclusion of `M_{yηy⁻¹}` carries `V y`
bijectively onto the rational class `transportedClass (N · Z₀) (t y)`; the
locus consists of the points `exp(Z) · yηy⁻¹` with `y ∈ Y_η` and `Z` in that
class at `y`; the members `ϕ(y, Z) = exp(Z) · t y η (t y)⁻¹`, for `Z` in the
image `T y` of `S y`, form a `DescentFamily` for the rational points of `M`,
`I_{yηy⁻¹}` and `M_{yηy⁻¹}`, where the rational points of `M_{yηy⁻¹}` are
the image of `(n y).group(F)`; within them the centralizer of `ϕ(y, Z)` is the
centralizer of `Z`; every member lies in the locus; and every point of the
locus is `M(F)`-conjugate to a member. -/
def DiagramDescentFamilyStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {M D : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {X : Type v} {Y : Type i} [MulAction (K ≃ₐ[F] K) X]
    (B : TwistedSpace (GeometricLie.Points K M) X) (η₀ : X) (h : D ⟶ M)
    (I C : Subgroup (GeometricLie.Points K M)) (t : Y → GeometricLie.Points K M)
    (exp : Additive (lieKernel M K) → GeometricLie.Points K M)
    (V : Set (Additive (lieKernel M K)))
    (g : DiagramPinned F K) (k : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K D)
    (x : K ⊗[ℤ] g.datum.Y) (Z₀ : Additive (lieKernel M K))
    (n : Y → DiagramPinned F K) (f : ∀ y, (n y).group ⟶ M),
    let Γ := K ≃ₐ[F] K
    let A := CommAlgCat.of F K
    let N := (D.affinePointsTarget h A).range
    let i := k ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map h
    (∀ (σ : Γ) (a : GeometricLie.Points K M) (p : X),
      σ • B.left a p = B.left (σ • a) (σ • p)) →
    (∀ (σ : Γ) (p : X) (a : GeometricLie.Points K M),
      σ • B.right p a = B.right (σ • p) (σ • a)) →
    (∀ σ : Γ, σ • η₀ = η₀) →
    IsConnectedReductive D → IsClosedSubgroup h →
    N ≤ I → (N.subgroupOf I).Normal → I ≤ B.centralizer η₀ →
    I ≤ C ⊔ N → (∀ c ∈ C, ∀ Z : Additive (lieKernel M K), c • Z = Z) →
    TwistRepresentatives Γ ⊤ I t →
    (∀ a : GeometricLie.Points K M, ∀ Z ∈ V, a • Z ∈ V) →
    (∀ a : GeometricLie.Points K M, ∀ Z ∈ V, exp (a • Z) = a * exp Z * a⁻¹) →
    (∀ σ : Γ, ∀ Z ∈ V, σ • exp Z = exp (σ • Z)) →
    Set.InjOn exp V →
    IsMaximalTorus k →
    Z₀ ∈ diagramTorusImages g i (diagramToralPoint g.datum K x) →
    Z₀ ∈ V →
    (∀ σ : Γ, ∃ a ∈ N, σ • Z₀ = a • Z₀) →
    B.centralizer (B.left (exp Z₀) η₀) ≤ I →
    (∀ y, IsClosedSubgroup (f y)) →
    (∀ y, ((n y).group.affinePointsTarget (f y) A).range =
      N.map (MulAut.conj (t y)).toMonoidHom) →
    (∃ e : ∀ y, g.datum.Y ≃ₗ[ℤ] (n y).datum.Y,
      ∀ y, IsDiagramTorusTransport g (n y) i (f y) (e y) N (t y)) ∧
    ∀ e : ∀ y, g.datum.Y ≃ₗ[ℤ] (n y).datum.Y,
      (∀ y, IsDiagramTorusTransport g (n y) i (f y) (e y) N (t y)) →
      ∀ S : ∀ y, Set (Additive (lieKernel (n y).group F)),
        let W := fun y => stableToralClass (n y).pin
          (diagramToralPoint (n y).datum K ((e y).toLinearMap.baseChange K x))
        (∀ y, S y ⊆ W y) →
        (∀ y, ∀ Z ∈ W y, ∃ Z' ∈ S y, ∃ r : Lie.AffinePoints (n y).group F,
          adjoint (n y).group F r Z' = Z) →
        (∀ y, ∀ Z ∈ S y, ∀ Z' ∈ S y, ∀ r : Lie.AffinePoints (n y).group F,
          adjoint (n y).group F r Z = Z' → Z = Z') →
        let j := GaloisPoint.extend F K M
        let O := lieOrbit N Z₀
        let locus := rationalGeometricClass B Γ ⊤ (B.left (exp Z₀) η₀)
        let T := fun y => leviLieTransport K (f y) '' S y
        let ϕ : {q : Y × Additive (lieKernel M K) // q.2 ∈ T q.1} → X :=
          fun q => descentPoint B exp η₀ (t q.1.1) q.1.2
        (∀ y, Set.BijOn (leviLieTransport K (f y)) (W y) (transportedClass Γ O (t y))) ∧
        (∀ y, rationalConjugate j N (t y) =
          ((n y).group.affinePointsTarget (f y) (CommAlgCat.of F F)).range.map j) ∧
        (∀ δ, δ ∈ locus ↔
          ∃ y ∈ twistLocus Γ ⊤ I, ∃ Z ∈ transportedClass Γ O y,
            δ = descentPoint B exp η₀ y Z) ∧
        DescentFamily B j.range (fun q => q.1.1) ϕ
          (fun y => rationalConjugate j I (t y)) (fun y => rationalConjugate j N (t y)) ∧
        (∀ q, B.centralizer (ϕ q) ⊓ rationalConjugate j N (t q.1.1) =
          MulAction.stabilizer (GeometricLie.Points K M) q.1.2 ⊓
            rationalConjugate j N (t q.1.1)) ∧
        (∀ q, ϕ q ∈ locus) ∧
        ∀ δ ∈ locus, ∃ q, B.IsConjugate j.range δ (ϕ q)

end Langlands.Endoscopy.Weighted
