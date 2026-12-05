import Langlands.Covering.BrylinskiDeligne.SplitK2CoverPushout
import Langlands.Covering.Dual.CoverDualInstances
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.GroupScheme.Reductive.GeneralLinearDiagonalPinningStatement

/-! # Covers of `GL_r`: the Kazhdan–Patterson forms and the Kazhdan–Patterson covers

The Kazhdan–Patterson form with parameter `c` is the Library's quadratic form
`Langlands.Covering.Dual.kazhdanPattersonForm r c` on `ℤ^r`, with value
`c (Σ_i x_i)² + Σ_{i<j} x_i x_j` at `x`.

* `KazhdanPattersonFormStatement` (stated, not proved here): for a split pinning `p` of `GL_r`
  with diagonal coordinates `e : Y ≃ ℤ^r`, every Kazhdan–Patterson form is a Weyl-invariant
  quadratic form on `Y`, and a Weyl-invariant quadratic form takes the value `-1` at every
  coroot if and only if it is a Kazhdan–Patterson form.
* `KazhdanPattersonPushoutEquivStatement` (stated, not proved here): for such a pinning, every
  cover `S : SteinbergTorusCover q M δ E` of `GL_r(k)` by `K₂(k)` whose quadratic form is the
  Kazhdan–Patterson form with parameter `c`, pushed out along a Steinberg symbol `s` with values
  in a group `A` of exponent dividing `n` (with `n` invertible in `k`), is isomorphic, as an
  extension of `GL_r(k)` by `A`, to the Library's Kazhdan–Patterson cover
  `KazhdanPatterson.steinbergKPCocycle` built from `s` and `c`.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne

/-- **The Weyl-invariant forms of `GL_r` with value `-1` at the coroots.** Let `p` be a split
pinning of `GL_r` over a field `k` with diagonal coordinates `e : Y ≃ ℤ^r`
(`GeneralLinear.IsDiagonalCoordinates p e`). Then

1. for every integer `c` the Kazhdan–Patterson form `y ↦ Dual.kazhdanPattersonForm r c (e y)` is
   the form of a Weyl-invariant quadratic form on `Y`;
2. a Weyl-invariant quadratic form `Q` on `Y` takes the value `-1` at the coroot of every root
   if and only if `Q(y) = Dual.kazhdanPattersonForm r c (e y)` for some integer `c` and all `y`. -/
def KazhdanPattersonFormStatement : Prop :=
  ∀ (k : Type u) [Field k] (r : ℕ)
    (p : SplitPinning (GeneralLinear.groupScheme (Fin r) (CommRingCat.of k)))
    (e : cocharacterLattice p.torus ≃+ (Fin r → ℤ)),
    GeneralLinear.IsDiagonalCoordinates p e →
      (∀ c : ℤ, ∃ Q : WeylInvariantQuadraticForm p,
          ∀ y, Q.form y = Dual.kazhdanPattersonForm r c (e y)) ∧
      ∀ Q : WeylInvariantQuadraticForm p,
        (∀ j : p.rootIndex, Q.form (p.rootDatum.coroot j) = -1) ↔
          ∃ c : ℤ, ∀ y, Q.form y = Dual.kazhdanPattersonForm r c (e y)

end Langlands.Covering.BrylinskiDeligne

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly
open KazhdanPatterson (TypeARoot typeASteinbergProjection TypeASteinbergGroup
  typeASteinbergDefect steinbergKPCocycle)

attribute [local instance] Langlands.trivialCoefficientAction

local instance {k : Type u} [Field k] {r : ℕ} :
    IsAffineHom (GeneralLinear.groupScheme (Fin r) (CommRingCat.of k)).X.hom :=
  GeneralLinear.isAffineHom_groupScheme (Fin r) (CommRingCat.of k)

/-- **The Brylinski–Deligne covers of `GL_r` with a Kazhdan–Patterson form are the
Kazhdan–Patterson covers.** Let `p` be a split pinning of `GL_r` over a field `k` with diagonal
coordinates `e`, with derived cover data `q`, and let `Q` be a Weyl-invariant form with
`Q(y) = Dual.kazhdanPattersonForm r c (e y)`. Let `S : SteinbergTorusCover q M δ E` be a cover of
`GL_r(k)` by `K₂(k)` with this form, `s` a Steinberg symbol of `k` with values in a commutative
group `A` with `a^n = 1` for all `a`, where `n` is invertible in `k`, and
`ρ : ker(St(SL_{r+1}) → SL_{r+1}(k)) → A` a homomorphism (the kernel being central) sending
the torus defect of every simple root at `(x, y)` to `s(x, y)⁻¹`. Then the push-out of `S`
along `s` is isomorphic to the extension of the Kazhdan–Patterson cocycle
`steinbergKPCocycle hc ρ n hn hA s.toPairing c` on `GL_r(k)`, by an isomorphism that is the
identity on `A` and lies over the identification `GeneralLinear.rationalPointsEquiv` of the
rational points of `GL_r` with `GL_r(k)`. -/
def KazhdanPattersonPushoutEquivStatement : Prop :=
  ∀ {k : Type u} [Field k] {r : ℕ}
    {p : SplitPinning (GeneralLinear.groupScheme (Fin r) (CommRingCat.of k))}
    {e : cocharacterLattice p.torus ≃+ (Fin r → ℤ)},
    GeneralLinear.IsDiagonalCoordinates p e →
    ∀ {D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom C.X.hom]
      {d : D ⟶ GeneralLinear.groupScheme (Fin r) (CommRingCat.of k)} {π : C ⟶ D}
      {h : IsSimplyConnectedDerivedCover d π} {q : p.DerivedCoverPinning d π h}
      {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
      {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p} (c : ℤ),
      (∀ y, Q.form y = Dual.kazhdanPattersonForm r c (e y)) →
      ∀ {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
        {A : Type u} [CommGroup A] (s : SteinbergSymbol k A) (n : ℕ) (hn : (n : k) ≠ 0)
        (hA : ∀ a : A, a ^ n = 1)
        (hc : (typeASteinbergProjection r k).ker ≤ Subgroup.center (TypeASteinbergGroup r k))
        (ρ : (typeASteinbergProjection r k).ker →* A),
        (∀ (i : Fin r) (x y : kˣ), ρ (typeASteinbergDefect (TypeARoot.simple i) x y) = (s x y)⁻¹) →
        ∃ Φ : SplitK2CoverPushout.Cover S s ≃*
            (steinbergKPCocycle hc ρ n hn hA s.toPairing c).Extension,
          (∀ a : A, Φ ((SplitK2CoverPushout.extension S s).inl a) =
            NormalizedTwoCocycle.Extension.inl _ a) ∧
          ∀ z, NormalizedTwoCocycle.Extension.projection _ (Φ z) =
            GeneralLinear.rationalPointsEquiv r (CommRingCat.of k)
              ((SplitK2CoverPushout.extension S s).rightHom z)

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
