# The prime-local twist determined by the crystalline period image

This file states the converse of `VirtualDieudonne.FiniteSource.period`
(module `Langlands.Shimura.PEL.HarrisKottwitzVirtualRationalPeriod`) as the
proposition `VirtualTwistOfPeriodImageStatement`. It states the result and does
not prove it.

## Setting

- `p` is a prime and `k : Type` is a perfect field of characteristic `p`;
  `W = WittVector p k` and `QW = FractionRing W`.
- `d : VirtualDieudonne.FiniteSource p k` is the finite Dieudonné source data
  over `k`; `d.data` is the virtual Dieudonné realization it induces.
- `S = Spec k`, `B : AbelianScheme S` and `r : ℕ` with `0 < r`.
- `hc : (p : Γ(S, ⊤)) = 0`, and `φ : S ⟶ S` is the `r`-th iterate of the
  absolute Frobenius of `S` (`hφ : φ = S.iterateFrobenius Fact.out hc r`), so
  `(baseChange φ).obj B` is the Frobenius twist `B^{(p^r)}`.
- `π : Rationalization.of B ≅ Rationalization.of B` is a rational
  self-isomorphism of `B` (an automorphism up to isogeny).
- `M = d.data.realization.obj (B.pDivisibleGroup p)` is the contravariant
  Dieudonné module of `B[p^∞]`, with Witt lattice `M.X` and isocrystal
  `M.RationalSpace = QW ⊗[W] M.X`. The set
  `I = {1 ⊗ z | z ∈ M.X}` is the image of this lattice in the isocrystal.

## Statement

If the `r`-th power of the rational Frobenius of `M` and the rational pullback
`d.data.pull p k B B π.hom` carry `I` onto the same set,

`M.rationalFrobenius^[r] '' I = d.data.pull p k B B π.hom '' I`,

then there is an isomorphism

`w : CoefficientExtension.of B^{(p^r)} ≅ CoefficientExtension.of B`

in `PrimeToPCategory p S`, the category of abelian schemes with morphisms
tensored with the integers localized at `p` (prime-local isogenies), such that
the rational endomorphism underlying the virtual Frobenius
`virtualFrobeniusP φ hc r hφ w`, that is the composite of the `r`-th relative
Frobenius `B → B^{(p^r)}` with `w`, equals `π.hom`.

`FiniteSource.period` proves the forward direction: for every such `w`, the
virtual Frobenius attached to `w` satisfies the image equation (stated there
for the Witt span of the base change of an integral basis, which is the same
set `I`). The present statement says that the image equation characterizes the
rational endomorphisms arising as virtual Frobenius endomorphisms.

## Scope and origin

The field is only assumed perfect; this covers an algebraically closed `k`,
for which `PerfectRing k p` holds. `FiniteSource` itself requires
`PerfectRing k p`. The universe of `k` is `Type`, as in `FiniteSource`.

This is the Dieudonné-theoretic step in Kottwitz's description of the
isogeny class of a point modulo `p` (R. Kottwitz, *Points on some Shimura
varieties over finite fields*, J. Amer. Math. Soc. 5 (1992)), in the form used
in the virtual Frobenius formalism of this Library: a rational endomorphism
whose crystalline pullback moves the Dieudonné lattice exactly as `F^r` does
differs from the `r`-th relative Frobenius by an isomorphism of `p`-divisible
groups, and hence by a prime-local isogeny. Mathematically: compose the
rational inverse of the relative Frobenius with `π`; the hypothesis says that
pullback by this composite and by its inverse preserves the Dieudonné
lattices, so both are integral maps of `p`-divisible groups by Dieudonné
theory, and both come from prime-local homomorphisms of abelian schemes.
