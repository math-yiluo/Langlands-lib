# Tits lifts and the Arthur factors of a stabilized Levi parameter

`ArthurLiftsStatement` is the stabilizer form of the lift calculation in
Arthur, *The Endoscopic Classification of Representations*, Lemma 2.3.4
and (2.3.25)–(2.3.28), pp. 90–95, and Mok, arXiv:1206.0882v5, Lemma
3.3.4 and Proposition 3.3.5, pp. 61–67. The full group convention and
order of the product follow AGIKMS v3, §§1.7 and 6.2 and Appendix A.6,
especially Lemma A.6.1. The statement concerns the normalized **left
translation** on the target of the common-Levi operator. It permits the
Weil–Deligne representation of an unbounded Langlands parameter attached
to a Levi Arthur parameter.

## Inputs

`ArthurLifts π t κ εhalf` is data on the inducing representation of the
Levi of `D`. The nonarchimedean local field of characteristic zero is
`E.field` in the common-closure model. The data include a reciprocity
family, local constant system, additive character, self-dual measure,
Frobenius and a lift of $-1$ by reciprocity.

* `L` is a standard Levi with a split, even orthogonal or unitary diagram
  as in `ClassicalFold.Form`. The faithful matrix coordinates `U` over
  `K` realize the split central cocharacters and their values at $-1$.
  The monoid indexes lifts of the whole Levi. Their signed coordinates
  preserve the identity and product. Each individual representative has
  the prescribed Tits matrix. Type D permits either component when
  `U.both` is true. `FullRelative` includes the condition on the final
  pair for an extended Levi. No multiplication law on the representatives
  is an input.
* `pair β` is the Weil–Deligne pair of the dual weight $\beta$ in the
  adjoint action of $\phi_{\psi_M}$ in the application. `stable` requires
  equivalences on all signed weights under the parameter stabilizer.
  `central` compares the inducing central character with the parameter
  torus value on the split cocharacters at $-1$.
* For every pair of indices, `path` supplies realizations of the dual
  weights and reduced labels. It supplies the `PadicClassical.Parameter`
  hypotheses on the returning weights, including duality on opposites,
  the pinned root bases and the decomposition of the action at the
  reciprocity lift into pinned and Levi parts. The diagram splitting,
  Weil–Deligne pairs and torus are the same for every path.
* `values` identifies two functions of **one** Weyl element. On its
  inverted dual weights take the product of epsilon factors at $1/2$,
  denoted `εhalf`. Divide this product by the product of the rank-one
  lambda constants on the inverted reduced labels to get `κ`. The latter
  labels use the diagram splitting with the special unitary contribution
  for a triple. These are the factors in `WeylInversions.multiplier`.

The hypotheses describe the needed realization of the group, parameter
and central character. They do not construct such realizations from a
packet or assert a local intertwining relation.

## Result

`ArthurLiftLaw` gives the identity representative and scalar $1$. Write
$a$ for the first element, $b$ for the second and $c=ba$. The law gives
$\widetilde c=\widetilde b\widetilde a z$ with $z$ central in the source
Levi and $z^2=1$. On sections for $\widetilde c^{-1}D\widetilde c$ it gives
\[
  \kappa(c)L(\widetilde c)=
  \operatorname{cast}\circ\kappa(b)L(\widetilde b)\circ\kappa(a)L(\widetilde a).
\]
Here `LiftProduct.cast` identifies $b(a\pi)$ with $c\pi$ by the identity
on the underlying vectors. The first left translation lands in the
sections for $\widetilde b^{-1}D\widetilde b$. The assertion is an equality
of intertwining maps before composing with any common-Levi operator.
