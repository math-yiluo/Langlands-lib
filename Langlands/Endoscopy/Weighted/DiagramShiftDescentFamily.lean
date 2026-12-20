import Langlands.Endoscopy.Weighted.DescentStableClass
import Langlands.Endoscopy.Weighted.DiagramDescentTransport
import Langlands.Endoscopy.Weighted.DiagramShiftTransport

/-! # The descent family along moved shift data

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.3–5.4,
pp. 151–152, with the lemma of Waldspurger, *L'endoscopie tordue n'est pas si
tordue*, §3.8. When every centralizer `M_{yηy⁻¹}` is the image of the
centralizer `M_η` under a rational isomorphism that is induced by conjugation
by `y d` with `d ∈ M_η(K)` (as for integral twists), the diagram and the shift
datum of `M_η` move to `M_{yηy⁻¹}`, and the cocharacter identification of the
shift datum realizes the torus transport at every `y`. The rational classes
of the matching locus are then indexed by the rational classes of the stable
toral classes of the moved diagrams. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open TwistedConjugacy
open scoped GeometricLie CategoryTheory.MonObj TensorProduct

universe v i

/-- W4 §§5.3–5.4, pp. 151–152, with the lemma of [9] §3.8, in the setting of
the descent family of the matching locus: `M` is an affine group scheme of
finite type over a field `F` of characteristic zero with algebraic closure
`K`, `Γ = Aut(K/F)` acts on `M(K)`, on its Lie algebra and on the twisted
space `X` compatibly with both translations and fixes `η`; `h : D ⟶ M` is a
closed connected reductive subgroup with geometric points `N = M_η(K)`,
`I ⊇ N` normalizes `N`, centralizes `η` and lies in the join of `N` and a
subgroup `C` acting trivially on the Lie algebra; `t` represents
`M(F) \ Y_η / I_η`; `exp` is equivariant and injective on the stable domain
`V`; `k` is a maximal torus of `D` carrying the vertex `g` of the diagram,
`x` are toral coordinates and `Z₀ ∈ V` is the toral Lie vector, with
`Γ`-stable geometric class `N · Z₀` and with `exp(Z₀) η` strongly regular.

`R` is a shift datum on a diagram `n` with vertex `g`, on a closed subgroup
`u : n.group ⟶ M` with geometric points `N`, whose cocharacter identification
realizes the torus transport from `g` to `n` at the base point. For each `y`,
`q y : n.group ≅ H y` is a rational isomorphism and `w y : H y ⟶ M` satisfies
`q y ≫ w y = u ≫ c y` for an automorphism `c y` of `M` acting on `M(K)` by
conjugation by `t y · d y` with `d y ∈ N`.

Then the identification `R.inner` realizes the torus transport from `g` to
the moved diagram `n.moved (q y)` at `t y`, and the geometric points of `H y`
are `t y · N · (t y)⁻¹`. For any sets `S y` representing the `H y(F)`-classes
in the stable toral classes `W y` of `n.moved (q y)` at the coordinates
`R.inner x`: the inclusion `w y` carries `W y` bijectively onto
`transportedClass (N · Z₀) (t y)`; the rational points of
`t y · N · (t y)⁻¹` are the image of `H y(F)`; the locus consists of the
points `exp(Z) · yηy⁻¹` with `y ∈ Y_η` and `Z` in that class at `y`; the
members `ϕ(y, Z) = exp(Z) · t y η (t y)⁻¹`, for `Z` in the image `T y` of
`S y`, form a `DescentFamily` for the rational points of `M`, `I_{yηy⁻¹}` and
`M_{yηy⁻¹}`; within the rational points of `M_{yηy⁻¹}` the centralizer of
`ϕ(y, Z)` is the centralizer of `Z`; every member lies in the locus; and
every point of the locus is `M(F)`-conjugate to a member. -/
def DiagramShiftDescentFamilyStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {M D : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {X : Type v} {Y : Type i} [MulAction (K ≃ₐ[F] K) X]
    (B : TwistedSpace (GeometricLie.Points K M) X) (η₀ : X) (h : D ⟶ M)
    (I C : Subgroup (GeometricLie.Points K M)) (t : Y → GeometricLie.Points K M)
    (exp : Additive (lieKernel M K) → GeometricLie.Points K M)
    (V : Set (Additive (lieKernel M K)))
    {m a l b g p n : DiagramPinned F K} {L : DiagramLieData m a l b g}
    {J : DiagramInnerData L p} (R : DiagramShiftData J n)
    (k : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K D)
    (x : K ⊗[ℤ] g.datum.Y) (Z₀ : Additive (lieKernel M K)) (u : n.group ⟶ M)
    (H : Y → GroupScheme (Spec (CommRingCat.of F)))
    [∀ y, IsAffineHom (H y).X.hom] [∀ y, LocallyOfFiniteType (H y).X.hom]
    (q : ∀ y, n.group ≅ H y) (w : ∀ y, H y ⟶ M) (c : Y → (M ≅ M))
    (d : Y → GeometricLie.Points K M),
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
    IsClosedSubgroup u → (n.group.affinePointsTarget u A).range = N →
    IsDiagramTorusTransport g n i u R.inner N 1 →
    (∀ y, d y ∈ N) → (∀ y, (q y).hom ≫ w y = u ≫ (c y).hom) →
    (∀ y, M.affinePointsTarget (c y).hom A = (MulAut.conj (t y * d y)).toMonoidHom) →
    (∀ y, IsDiagramTorusTransport g (n.moved (q y)) i (w y) R.inner N (t y)) ∧
    (∀ y, ((H y).affinePointsTarget (w y) A).range = N.map (MulAut.conj (t y)).toMonoidHom) ∧
    ∀ S : ∀ y, Set (Additive (lieKernel (H y) F)),
      let W := fun y => stableToralClass (n.moved (q y)).pin
        (diagramToralPoint (n.moved (q y)).datum K (R.inner.toLinearMap.baseChange K x))
      (∀ y, S y ⊆ W y) →
      (∀ y, ∀ Z ∈ W y, ∃ Z' ∈ S y, ∃ r : Lie.AffinePoints (H y) F,
        adjoint (H y) F r Z' = Z) →
      (∀ y, ∀ Z ∈ S y, ∀ Z' ∈ S y, ∀ r : Lie.AffinePoints (H y) F,
        adjoint (H y) F r Z = Z' → Z = Z') →
      let j := GaloisPoint.extend F K M
      let O := lieOrbit N Z₀
      let locus := rationalGeometricClass B Γ ⊤ (B.left (exp Z₀) η₀)
      let T := fun y => leviLieTransport K (w y) '' S y
      let ϕ : {s : Y × Additive (lieKernel M K) // s.2 ∈ T s.1} → X :=
        fun s => descentPoint B exp η₀ (t s.1.1) s.1.2
      (∀ y, Set.BijOn (leviLieTransport K (w y)) (W y) (transportedClass Γ O (t y))) ∧
      (∀ y, rationalConjugate j N (t y) =
        ((H y).affinePointsTarget (w y) (CommAlgCat.of F F)).range.map j) ∧
      (∀ δ, δ ∈ locus ↔
        ∃ y ∈ twistLocus Γ ⊤ I, ∃ Z ∈ transportedClass Γ O y,
          δ = descentPoint B exp η₀ y Z) ∧
      DescentFamily B j.range (fun s => s.1.1) ϕ
        (fun y => rationalConjugate j I (t y)) (fun y => rationalConjugate j N (t y)) ∧
      (∀ s, B.centralizer (ϕ s) ⊓ rationalConjugate j N (t s.1.1) =
        MulAction.stabilizer (GeometricLie.Points K M) s.1.2 ⊓
          rationalConjugate j N (t s.1.1)) ∧
      (∀ s, ϕ s ∈ locus) ∧
      ∀ δ ∈ locus, ∃ s, B.IsConjugate j.range δ (ϕ s)

end Langlands.Endoscopy.Weighted
