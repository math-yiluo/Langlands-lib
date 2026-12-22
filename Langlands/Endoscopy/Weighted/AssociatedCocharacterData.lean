import Langlands.Endoscopy.Weighted.GradedAssociatedCocharacter
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.CocharacterTransport
import Langlands.GroupScheme.InnerAutomorphism

/-!
# Associated cocharacters over a separable closure

Let `k` be a finite field, `G` a connected reductive group over `k`, `L` a separable closure of
`k` and `X` a nilpotent element of `Lie(G)(k)`. Over `L` (which is algebraically closed, since
`k` is perfect) Jantzen, *Nilpotent orbits in representation theory*, §5.3, defines the
cocharacters associated to `X_L`, and in good characteristic they exist (Lemma 5.3(a)).

This file records, in `IsAssociatedCocharacterData`, four properties of a cocharacter `φ` of
`G_L` that associated cocharacters have under the hypotheses of the file, and states in
`AssociatedCocharacterDataStatement` that a cocharacter with these four properties exists. The
notion of associated cocharacter itself is not formalized: the four properties are what is used
of it. The file states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- The base change of an affine group scheme over `k` to a field `L` is affine. -/
theorem baseChange_isAffineHom {k L : Type u} [Field k] [Field L] [Algebra k L]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k L))
  infer_instance

attribute [local instance] baseChange_isAffineHom

/-- The image `X_L` in `Lie(G_L)(L)` of an element `X` of `Lie(G)(k)`: the image of `X` in
`Lie(G)(L)` under `k → L`, transported along `Lie.kernelBaseChangeLinearEquiv`. -/
def lieBaseChange (k L : Type u) [Field k] [Field L] [Algebra k L]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (X : Additive (lieKernel G k)) :
    Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k L)).obj G) L) :=
  (Lie.kernelBaseChangeLinearEquiv k L G L).symm (lieKernelMapLinear G (Algebra.ofId k L) X)

/-- **Properties of a cocharacter associated to `X_L`.** A cocharacter `φ : 𝔾_m ⟶ G_L` over `L`
satisfies, for `X_L = lieBaseChange k L G X` and the parabolic subgroup `P(φ)` of `φ`
(`Dynamic.parabolic φ`):

1. `X_L` has weight `2` for `φ`;
2. for every `i < 0` the only vector `c` of `φ`-weight `i` in `Lie(G_L)` with `⁅c, X_L⁆ = 0`
   is `c = 0`, that is `𝔤_{X_L} ⊆ ⨁_{i ≥ 0} 𝔤(i; φ)`;
3. for every automorphism `α` of `G_L` whose differential maps `X_L` to a nonzero multiple
   `c • X_L`, the cocharacter `φ ≫ α` equals `φ ≫ Int(g)` for some `g ∈ P(φ)(L)`;
4. for every `σ ∈ Gal(L/k)`, the Galois transport of `φ` along `σ`
   (`transportCocharacter` with `galoisBaseMap k L σ`) equals `φ ≫ Int(g)` for some
   `g ∈ P(φ)(L)`.

For a cocharacter associated to `X_L` (Jantzen, §5.3): (1) is part of the definition; (2) is
Jantzen, Proposition 5.8, and Premet, Theorem A(i), when the derived group is simply connected,
and passes to `G` along the central isogeny `Z(G)° × (𝒟G)ˢᶜ → G` (Jantzen, §5.6) when `p` does
not divide the order of its kernel, which holds when `p` exceeds the Coxeter number, as
`WaldspurgerGood` gives; (3) and (4) hold because
`φ ≫ α` and the Galois transport of `φ` are associated to `c • X_L` and to `σ(X_L) = X_L`, two
cocharacters associated to `X_L` are conjugate under `C_G(X_L)°` (Jantzen, Lemma 5.3(b)), and
`C_G(X_L) ⊆ P(φ)` (Jantzen, Proposition 5.9(b); Premet, Theorem 2.3(ii)). -/
def IsAssociatedCocharacterData (k L : Type u) [Field k] [Field L] [Algebra k L]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (X : Additive (lieKernel G k))
    (φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G) : Prop :=
  lieBaseChange k L G X ∈ weightSpace φ (Gm.powerHom (Spec (CommRingCat.of L)) 2) ∧
  (∀ i : ℤ, i < 0 → ∀ c ∈ weightSpace φ (Gm.powerHom (Spec (CommRingCat.of L)) i),
    ⁅c, lieBaseChange k L G X⁆ = 0 → c = 0) ∧
  (∀ α : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G,
    (∃ c : Lˣ, Lie.targetMapLinear α.hom L (lieBaseChange k L G X) =
      (c : L) • lieBaseChange k L G X) →
    ∃ g ∈ (Dynamic.parabolic φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of L)))),
      φ ≫ α.hom = φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso g).hom) ∧
  (∀ σ : L ≃ₐ[k] L,
    ∃ g ∈ (Dynamic.parabolic φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of L)))),
      transportCocharacter (algebraBaseMap k L) (galoisBaseMap k L σ)
          (galoisBaseMap_over k L σ) G φ =
        φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso g).hom)

/-- **Existence of associated-cocharacter data.** Let `k` be a finite field of characteristic
`p`, `G` a connected reductive group over `k` of absolute rank at most `N` with
`WaldspurgerGood N p`, and `L` a separable closure of `k` (a separably closed Galois extension).
For every nilpotent `X ∈ Lie(G)(k)` (an element of the positive part of `Lie(G)` for some
cocharacter over `k`) there is a cocharacter `φ` of `G_L` satisfying
`IsAssociatedCocharacterData k L G X φ`.

A cocharacter associated to `X_L` exists in good characteristic (Jantzen, Lemma 5.3(a)), and the
properties of `IsAssociatedCocharacterData` hold for it as explained there. -/
def AssociatedCocharacterDataStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ N : ℕ, WaldspurgerGood N (ringChar k) →
    splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ (N : ℕ∞) →
    ∀ (L : Type u) [Field L] [Algebra k L] [IsGalois k L] [IsSepClosed L]
      (X : Additive (lieKernel G k)),
      (∃ ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G,
        X ∈ Geometry.Building.cocharacterPositiveLie ν) →
      ∃ φ, IsAssociatedCocharacterData k L G X φ

end Langlands.Endoscopy.Weighted.GradedNilpotent
