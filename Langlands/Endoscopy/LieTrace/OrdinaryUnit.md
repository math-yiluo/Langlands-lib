# The ordinary Lie algebra unit identity in characteristic zero

`OrdinaryUnitStatement` is the fundamental lemma for Lie algebras of
J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
orbitales*, manuscript of 15 May 2006, §4.9, p. 52, with the transfer of §1.6,
p. 12, and the normalization of §4.7, p. 51
(`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
`5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`). It is stated
over nonarchimedean local fields of characteristic zero whose residue
characteristic exceeds a bound depending only on the absolute rank. Every
endoscopic datum is allowed, elliptic or not.

## The data

The objects are those of the ordinary Lie algebra transfer of
[OrdinaryGeometry](OrdinaryGeometry.md) and [Transfer](Transfer.md).

* `C : OrdinaryContext K G G H` is a standard endoscopic datum `C.datum` with
  group `H`, rational splittings of `G` and `H`, and an inner twist from `G` to
  the quasi-split group of the context. Here that group is `G` itself, and the
  hypotheses `C.twist g = g` and `C.u σ = 1` make the twist the identity with
  trivial cochain. So `G` is quasi-split and the datum is an endoscopic datum
  of `G` with trivial automorphism and trivial character, as in §1.6.
* `C.PinnedDuality` makes explicit the dual root data used in the
  correspondence of §1.3(5). Both splittings use torus and root embeddings
  of [pinned complex dual groups](../Cover/PinnedDualGroup.md). The ambient
  torus embedding and `C.jH` agree via `C.ell` as in `IsCompatibleDualTori`.
  For every root `β` of `H` there is a root `α` of `G` with
  `ℓ(β∨) = α∨` and `⟨α, ℓ(y)⟩ = ⟨β, y⟩` for **every** cocharacter `y`,
  where `ℓ = C.ell`. These two identities express duality with the root
  subsystem of the connected centralizer on the dual side.
* `D : OrdinaryData G H` gives the rows, the image relation and the factor.
  `OrdinaryGeometry C D` identifies the rows with the `G`-regular semisimple
  locus in the rational Lie algebra `𝔥(F)` (`C.Rows`). The group `H(F)` acts
  on this space. Under `OrdinaryGeometry C D`, `D.image y x` holds exactly when a
  diagram from `y` to `x` exists. For each two image pairs, some diagrams
  for them must realize the ratio `D.Δ y x / D.Δ y' x'` as their relative
  factor (`OrdinaryContext.RelativeValue`).

`OrdinaryContext.PinnedDuality.coreflection` proves `ℓ s_β = s_α ℓ` on
cocharacters by expanding `s_β(y) = y - ⟨β, y⟩ β∨` and applying the two
identities. Since the reflections generate the Weyl group, changes of
representative in the endoscopic Weyl orbit give changes within one ambient
Weyl orbit. This is the compatibility needed for passage to the stable
classes in §1.6. The condition on the whole lattice matters even for two
copies of split `GL₂`. The map `(a,b) ↦ (2a+b,-a)` fixes the coroot `(1,-1)`
but changes the value of the root on `(1,0)` from `1` to `3`.

There is no ellipticity hypothesis. The construction allows the endoscopic
group of a proper Levi subgroup of `G` when the datum satisfies the same
duality conditions.

## Unramified groups and hyperspecial lattices

As in §4.9, `G` and `H` are unramified and hyperspecial subgroups are fixed.
For each group the statement takes an integral model over `𝒪[F]` whose group
scheme is reductive (`IsReductive`). Its integral points form the hyperspecial
subgroup, and the existence of such a model implies that the group is
unramified. The statement holds for every such pair of models `M₁`, `M₂`.

The tests `f` and `h` have the indicators of the Lie lattices
`hyperspecialLattice M₁` and `hyperspecialLattice M₂`
([HyperspecialExponential](../Weighted/HyperspecialExponential.md)) as their
functions. These are the characteristic functions `f_{k′}` of `k′(o)` in
`g′(F)` and `f_{k_{H′}}` of `k_{H′}(o)` in `h′(F)`. Each lattice is open and
compact, so such tests exist.

## The factor and its normalization

`Kernel.J` multiplies the orbital integral at a regular `x` by
`lieDiscriminantFactor F x = |D(x)|^{1/2}`, on both sides. The factor `D.Δ`
contains no fourth term `Δ_IV`. Dividing the equation of `OrdinaryMatches`
by `|D_H(y)|^{1/2}`, which is constant on the stable class of `y`, gives the
transfer identity of §1.6 for Waldspurger's factor `Δ′ = D.Δ · Δ_IV`,
`Δ_IV(y, x) = |D_G(x)|^{1/2} / |D_H(y)|^{1/2}`, against unnormalized orbital
integrals.

§4.7 defines `D′_nr` as the set of pairs `(Y, X)` in the domain of the factor
with `X ∈ k′(o)` and `X` of regular reduction, i.e. with semisimple regular
image in the Lie algebra of the special fibre. It normalizes `Δ′(Y, X) = 1` on
`D′_nr`. The hypothesis

`∀ y x, D.image y x → x ∈ hyperspecialLattice M₁ → lieDiscriminantFactor F x = 1 → D.Δ y x = 1`

expresses this normalization by the unit-discriminant criterion. To form
the reduction explicitly, view `(GenericLie.equiv ↥𝒪[F] G).symm x` as an
element of `M₁.lieLattice`, apply `M₁.lieLatticeEquiv.symm`, then apply
`M₁.lieReduction` to obtain an element of `GenericLie ↥𝒪[F] M₁.specialFibre`.
This file does not prove the equivalence of the criterion with regular
semisimplicity of this reduction.

For a regular element `x`, `lieDiscriminant F x`
is the product of the roots at `x`, i.e. the coefficient of the
characteristic polynomial of `ad x` in degree the rank. For integral `x` this
coefficient is integral and reduces to the same coefficient for the reduction.
In residue characteristic large compared to the rank, that coefficient is
nonzero exactly at the regular semisimple elements. So for integral `x` in the
image relation, `|D(x)| = 1` says that `x` has regular reduction. Each root
value at `x` is integral over the valuation ring, being an eigenvalue of
`ad x`, so the unit product makes every one a unit. The pairing identity
in `C.PinnedDuality.roots` identifies the pullback of `α` with `β` as
characters of split tori. Differentiating and using the diagram identifies
each root value at `y` with one at `x`. Thus `|D_H(y)| = 1`, `Δ_IV = 1`
and `Δ′ = D.Δ`.

## Measures

Waldspurger equips `G′(F)` and `H′(F)` with the unramified Haar measures,
which give the hyperspecial subgroups mass one. These are the conditions
`P.dg.val M₁.integralPoints = 1` and `Q.dg.val M₂.integralPoints = 1` on the
ambient measures of the two kernels. Only the ambient measures and the
centralizer measures of `Kernel.measures` enter `Kernel.J`.

The transfer identity uses corresponding measures on the centralizers.
`OrdinaryMeasuresCorrespond C P Q y x` asks for a diagram `d` from `y` to `x`
and a linear isomorphism `e` from the Cartan subalgebra at `y` to that at
`x`. The isomorphism must be induced by the torus isomorphism
`d.target.a ≪≫ d.b.symm` of the diagram (`RegularChart.Induces`). It also asks
for an additive Haar measure `dV` on the Cartan subalgebra at `y` such that the
torus measure at `y` corresponds to `dV`, and the torus measure at `x` to its
image under `e`, through the exponential (`CartanExponential`). The statement
assumes this for every pair in the image relation. In particular, transporting
a diagram by conjugacy over `K` on the `H` side keeps the same `x`. This
accounts for the torus measures throughout the stable class in the sum on
the `H` side whenever the image fibre is nonempty.

## The conclusion

`OrdinaryMatches K D P Q f h` asserts, at every row `y`, the existence of
finite transversals of the rational classes in the image fibre of `y` and in
the stable class of `y`. For every choice of them,
`∑ᵢ D.Δ y xᵢ · J(xᵢ, f) = ∑ⱼ J(yⱼ, h)`. This is the statement of §4.9 that
`f_{k_{H′}}` is a transfer of `f_{k′}`, at every `G′`-regular semisimple class,
for the fixed measures.

## The bound

The bound `N` depends only on the bound `n` for the rank of the cocharacter
lattice of the split maximal torus in `C.pinS`, which is the absolute rank of
`G`. It is chosen before the field, the datum, the integral models and every
regular parameter. The statement places no condition on the absolute
ramification index of `F`.

The file proves the reflection compatibility and states the transfer identity.
