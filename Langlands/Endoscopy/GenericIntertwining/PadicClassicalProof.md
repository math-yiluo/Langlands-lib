# Evaluating the classical p-adic left translations

`padicClassical` proves `PadicClassicalStatement`, the conditional p-adic
comparison of the left translations in AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix A.6, Lemma A.6.1 and its proof, pp. 151–156. It takes the two paths,
the Tits correction, the parameter and its central character comparison
as inputs. The common-Levi integral operator lies outside this identity.

## Pinned classes and local factors

`PadicClassical.pair_pinned` applies the index-two induction theorem
`SU21.QuadraticInduction.ofRepresentation_induce_eq` to the continuous
trivial line of the upper Weil subgroup. The kernel hypothesis makes the
character trivial on this subgroup. Its square and kernel force value
$-1$ outside it. Thus induction gives $[1]+[\eta]$ in the exact
Grothendieck group of continuous Weil representations.

`root_pinned` checks the three rank-one models. Induction from the base to
itself is the identity, so the singleton gives $[1]$ and the unitary model
gives $[1]+[\eta]+[\eta]$. The exchanged pair uses the preceding induction
calculation. For a split diagram the fibre classification excludes moving
pairs, leaving only the singleton.

`Parameter.realize` applies `classicalPinned` to the root bases. Its column
identities now give the required classes of `RootData.pinned`, and the
shape at the opposite label gives identical rank-one data. The rows already
compute the pinned weight spaces. The weight path supplies the split-centre
inclusion, the sum of returning coroots and the sums in each exact fibre.
Its full-fibre identity also transports the Levi action hypothesis to the
returning set. In particular, the fibre at $\beta$ contains exactly the
returning coroots restricting to $\beta$, keeping any weight $2\beta$
separate. These data construct `PadicLift.Family` and `PadicLift.Action`.
The family uses the original Weil–Deligne pairs and the same rank-one
fields and measures as `Parameter.factors`, so the factor systems agree
by definition for every choice of the local-constant system and Frobenius.

## From the correction to the action on sections

`padicClassical` identifies the cocharacter of the Tits correction
with the one of the weight path because both map to `defect k a b` in the
ambient lattice. Write $z$ for `q.p.z`. The convention of `LiftProduct.rep`
is $\tilde w_{21}=\tilde w_2\tilde w_1 z$, so the correction on the right
of the direct lift in Appendix A.6 is $z^{-1}$. By `q.inv_eq` it is the
value of this cocharacter at $-1$, and `q.square` gives $(z^{-1})^2=1$.

Let $\kappa_1,\kappa_2,\kappa_{21}$ denote `first`, `second` and `direct`
of the constructed factors. In `padicLeftCocycle` the split central
character hypothesis gives the scalar comparison on the inducing space
$$
\kappa_{21}\,\pi(z^{-1})v=(\kappa_1\kappa_2)v.
$$
The positive half modulus is trivial on this torsion element. Thus on
smooth normalized sections the direct translation equals the second
translation on the transported representation composed with the first,
with `LiftProduct.cast` identifying the two targets. Rewriting by the
factor equality gives `LiftProduct.LeftCocycle` for `Parameter.factors`.
