# The fundamental group action on the stalk of the sheaf of a Galois-cover representation

## Setting

Let `c` be a Galois cover `π : P ⟶ V` with finite group `Γ` (weil-conjectures'
`AlgebraicGeometry.Scheme.GaloisCover`, with group parameter `ULift Γ`), `Λ` a commutative ring
in `Type (u + 1)` and `N` a `Λ`-linear representation of `Γ` (`Rep Λ Γ`).
The weil-conjectures module
`WeilConjectures.AlgebraicGeometry.Morphisms.FiniteRingTorsorAssociatedModule` defines the
presheaf of `Γ`-equivariant locally constant `N`-valued sections
`c.equivariantModulePresheafOver Λ N` on the small étale site of `V` and its sheafification
`(c.associatedModuleFunctorOver Λ).obj N`.

Let `s : Spec Ω ⟶ V` be a geometric point (`Ω` separably closed) and
`p₀ : Spec Ω ⟶ P` a lift with `p₀ ≫ π = s`. The module
`Langlands.AlgebraicGeometry.GaloisCoverModuleFiber` defines evaluation at `(w, p₀)` for a
section `z` over an étale `V`-scheme `W` and a point `w` of `W` over `s`
(`GaloisCover.sectionEval`). This induces evaluation on presheaf germs at `s`
(`GaloisCover.fiberEval`), which sends the germ of `z` at `(W, w)` to its value `z (w, p₀)` on
`W ×_V P`. For finite `N` the evaluation is a linear equivalence (`GaloisCover.fiberEvalEquiv`).

This module transfers that evaluation to the stalk of the sheaf and computes on it the action of
a group `G` acting naturally on the geometric fibres at `s` of finite étale `V`-schemes
(`PreGaloisCategory.IsNaturalSMul (FiniteEtale.fiber s) G`), for instance a fundamental group
of `V` at `s`. weil-conjectures' `IsFiniteLocallyConstantSheaf.galoisAct` is the action of such a
`G` on the stalk at `s` of a finite locally constant sheaf of `Λ`-modules (for `Λ` finite), and
`IsFiniteLocallyConstantSheaf.galoisRep` the corresponding linear representation.

## Main results

**`IsFiniteLocallyConstantSheaf.galoisAct_toPresheafFiber`.** Let `F` be a finite locally
constant sheaf of `Λ`-modules on `Y`, with `Λ` finite, `W` a finite étale `Y`-scheme, `w` a
point of `W` over `s` and `z ∈ F(W)`. Then `g ∈ G` sends the germ of `z` at `(W, w)` to the germ
of `z` at `(W, g • w)`.

Proof: the module `Langlands.Correspondence.Laumon.GenericStalkGaloisAction` identifies the stalk
of `F` with the geometric fibre of the finite étale `Y`-scheme `Q` representing `F`
(`IsFiniteLocallyConstantSheaf.fiberEquiv`); under this identification `galoisAct` is the action
on the fibre (`galoisAct_eq_fiberEquiv`) and the germ of `z` at `(W, w)` is the image of `w`
under the morphism `W ⟶ Q` corresponding to `z` (`fiberEquiv_toPresheafFiber`). The claim is then
the naturality of the action of `G` along this morphism of finite étale `Y`-schemes
(`IsNaturalSMul.naturality`).

**`GaloisCover.sectionPoint_eq_of_left_eq`, `GaloisCover.sectionEval_sigmaSection`.** The
module `GaloisCoverModuleFiber` writes `P ×_V P` as the disjoint union of copies of `P` indexed
by `γ ∈ Γ`, the `γ`-th one embedded by `x ↦ (γ • x, x)` (`sigmaIso`), and defines for `m ∈ N`
the equivariant section `sigmaSection m` over `P` with value `ρ(γ⁻¹) m` on the `γ`-th copy. If a
point `w` of `P` over `s` is `p₀ ≫ γ` (`c.smul γ` is the action of `γ` on `P`), then `(w, p₀)`
is the image of `p₀` in the `γ`-th copy, and the value of `sigmaSection m` at `(w, p₀)` is
`ρ(γ⁻¹) m`.

**`GaloisCover.stalkEquiv`, `GaloisCover.stalkEquiv_toPresheafFiber`.** For `N` with finite
underlying set, the stalk at `s` of the associated sheaf is linearly equivalent to `N`: the
inverse of the isomorphism of stalks induced by the sheafification map, followed by
`fiberEvalEquiv`. It sends the germ at `(W, w)` of the sheafification of an equivariant section
`z` over `W` to `z (w, p₀)`; the proof is the naturality of germs along the sheafification map
(`GrothendieckTopology.Point.toPresheafFiber_naturality`) and `toPresheafFiber_fiberEval`.

**`GaloisCover.stalkEquiv_galoisAct`.** Let `Λ` be finite, `N` finite, and suppose the
associated sheaf is finite locally constant (this holds when `N` is a finitely generated
`Λ`-module, by `GaloisCover.isFiniteLocallyConstantSheaf_associatedModuleFunctorOver`). Let `x`
be a point of the fibre at `s` of the finite étale `V`-scheme `P` with underlying morphism `p₀`,
`g ∈ G` and `γ ∈ Γ` such that the underlying morphism of `g • x` is `p₀ ≫ γ`. Then for every
`m ∈ N`

`stalkEquiv (g · stalkEquiv⁻¹ m) = ρ(γ⁻¹) m`.

Proof: `stalkEquiv⁻¹ m` is the germ at `(P, x)` of the sheafification of `sigmaSection m`, since
the value of `sigmaSection m` at `(p₀, p₀)` (the case `γ = 1`) is `m`. By
`galoisAct_toPresheafFiber`, `g` sends it to the germ of the same section at `(P, g • x)`, whose
image under `stalkEquiv` is the value of `sigmaSection m` at `(p₀ ≫ γ, p₀)`, that is `ρ(γ⁻¹) m`.

## Sources

The statements make explicit, for the sheaf attached to a representation of the group of a
Galois cover, the correspondence between étale covers of a connected scheme and finite sets with
continuous action of the fundamental group (A. Grothendieck et al., SGA 1, Exposé V, §7, p. 115
of the recomposed edition arXiv:math/0206203v2, source `sga1-arxiv-math-0206203v2`). They are
not numbered statements of a source; the module computes them for the objects that represent
these sheaves in the Library.

## Implementation notes

The file sets `backward.isDefEq.respectTransparency false`, as does
`Langlands.AlgebraicGeometry.GaloisCoverModuleFiber`, and, inside the namespace
`AlgebraicGeometry.Scheme.GaloisCover`, the local instance that the forgetful functor of
`ModuleCat Λ` preserves filtered colimits of size `u`
(`preservesFilteredColimitsOfSize_shrink`), needed to describe stalks by germs.
