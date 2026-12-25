# Products of normalized Weyl operators with the central character tested at the defect

`Langlands.Endoscopy.GenericIntertwining.classicalDefectProduct` proves
[`ClassicalDefectProductStatement.{u, v, l, g, d}`](ClassicalDefectProductStatement.md):
Proposition 1.7.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, for Tits lifts of classical Weyl elements over a p-adic
field, at one parameter, with the central character of `π` compared with the
scalar of the parameter only at the defect cocharacter `x` of the weight path.

The argument is that of [`classicalProduct`](ClassicalProductProof.md), which
proves `ClassicalProductStatement` with the comparison on the whole split
centre. In the proof of Lemma A.6.1 in AGIKMS, §A.6, the central character is
evaluated only at the element $z(w_2,w_1)$ defined by
$\tilde w_2\tilde w_1=\widetilde{w_2w_1}\,z(w_2,w_1)$. The convention of
`LiftProduct.rep` is $\widetilde{w_2w_1}=\tilde w_2\tilde w_1\,z$ with $z$ =
`q.p.z`, so $z(w_2,w_1)=z^{-1}$, and `q.inv_eq` identifies $z^{-1}$ with the
value at $-1$ of the cocharacter `q.x` of the correction. The proof below uses
the hypothesis on `π` only at this element.

## The left cocycle from the comparison at one cocharacter

`LiftProduct.leftCocycle_of_compatible` is the form of
`leftCocycle_of_liftScalar` (module `LeftCocycleFromFactorsProof`) in which
the central character hypothesis concerns only the correction. Let
`p : LiftProduct a b c` be a product of lifts with correction $z$ =
`p.z`, let `A : Factors I R W` and `C : Comparison I T X W` satisfy
`Compatible A C`, and write $\kappa_1,\kappa_2,\kappa_{21}$ for `A.first`,
`A.second` and `A.direct`. Assume $(z^{-1})^2=1$ and that $\pi(z^{-1})$ acts
by the scalar $\chi(x)$, where $\chi$ is `C.character` and $x$ is `C.x`.
The scalar identity `liftScalar` gives
$\kappa_1\kappa_2=\kappa_{21}\,\chi(x)$, hence
$$
\kappa_{21}\,\pi(z^{-1})v=\kappa_{21}\,\chi(x)\,v=(\kappa_1\kappa_2)\,v
$$
for every $v$. `LiftProduct.leftCocycle_of_scalar` (with exponent $2$) turns
this scalar identity on the inducing space into `LiftProduct.LeftCocycle`
for the three transports and the scalars $\kappa_1,\kappa_2,\kappa_{21}$:
the positive half modulus is trivial on the torsion element $z^{-1}$, so
translating a normalized section by it acts through $\pi(z^{-1})$.

## The classical data

In `classicalDefectProduct`, `PadicClassical.Parameter.realize` (module
`PadicClassicalProof`) applied to `J` and the two realized paths gives a
`PadicLift.Family` `H` and a `PadicLift.Action` `C` with `C.x = x`,
`C.embed` the inclusion of the split centre, `C.torus = J.torus`, and
`H.factors e ε hε μ Φ = J.factors R e ε hε μ Φ`. `PadicLift.Action.compatible`
(module `PadicLeftCocycleProof`) gives `Compatible` for `H.factors e ε hε μ Φ`
and `C.comparison`, whose character is `C.torus` composed with `C.embed`.

Both `q.x` and `x` have value `defect k a b` in the ambient lattice
(`q.sum_eq` and `hP.defect_eq`), so `q.x = x`. Hence `q.inv_eq` gives
$z^{-1}$ = `Frame.eval h x (-1)`, and `q.square` gives $(z^{-1})^2=1$. The
hypothesis of the statement says that `π (Frame.eval h x (-1))` acts by
`J.torus x.val`, which is the character of `C.comparison` at `C.x`. The
lemma above therefore gives the left cocycle on the transports
`q.p.transports_pullback`, `s.transports_pullback` and
`t.transports_pullback` with the scalars of `H.factors e ε hε μ Φ`, that is,
of `B = J.factors R e ε hε μ Φ`.

## The product

As in `classicalProduct`, [`normalizedProductOn`](NormalizedProductOnProof.md)
combines this cocycle with the multiplicativity `hmult` of the same-Levi
family of `π` and the conjugation identity `hconj` between the families of
`π` and `r.act π`. It gives
`t.normalizedOperator π Rπ B.direct` as the composite of
`r.normalizedOperator π Rπ B.first`, then
`s.normalizedOperator (r.act π) Rπ' B.second`, then
`D''.map (q.p.cast π)`.
