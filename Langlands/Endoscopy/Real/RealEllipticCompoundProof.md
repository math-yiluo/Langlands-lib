# Character duality for the lifted elliptic quotient

`Langlands.Endoscopy.Real.realEllipticCompound` proves
[`RealEllipticCompoundStatement`](RealEllipticCompoundStatement.md). For any
normalized pairing $P$, restriction induces a group isomorphism
$$
  \mathrm{Dual}(\pi) \simeq
  \operatorname{Hom}_{\mathrm{cts}}(\mathrm{Lifted}(\pi),\mathbb C^\times).
$$
Here $Y$ is a topological abelian group and $\pi:Y\to(S^1)^m$ is any
continuous homomorphism. The proof needs neither compactness of $Y$ nor
surjectivity of $\pi$.

The fibre product and the separation of the twisted and connected factors
come from Kaletha–Mezo, [Lemma 6.10.6, pp. 79–80](https://arxiv.org/abs/2605.06922v1)
(`kaletha-mezo-2605-06922-v1-pdf`), in the setting of
[AGIKMS, Appendix E.1, pp. 195–197](https://arxiv.org/abs/2410.13504v3)
(`agikms-2410-13504-v3-pdf`). The argument below derives the isomorphism in
the character model of the statement. Identifying the parameters of the
geometric transfer factor is a separate comparison.

## Coordinates and surjectivity

Write $D=\{\pm1\}^{m+1}$. The map `fromCoords` sends $(z,y)\in D\times Y$
to the class of the cycle with signs $z$ and angles $(\pi(y),1)$, paired
with the lift $y$. Under `inclusion` its image is
$$
  (\operatorname{comparison}(z,\pi(y)),y).
$$
Injectivity of `inclusion` therefore gives the homomorphism laws. To prove
continuity, Lean checks the representative before passing to the quotient.
The sign group is discrete, the last angle is constant, and each remaining
angle is a coordinate of $\pi$ followed by `Circle.toUnits`.

For any compatible representative, `coordinates_of_lift` applied to
[`realEllipticCohomology`](RealEllipticCohomologyProof.md) supplies the sign
vector with the required angles. Keeping its lift $y$ gives the same image
under `inclusion`, which proves `fromCoords_surjective`.

Pull a continuous character $\chi$ back along `fromCoords` to obtain $\psi$.
By [`signLabel_bijective`](RealEllipticLabelProof.md) there is an $r\in D$
with $\psi(z,1)=\operatorname{signLabel}(r)(z)$. Set $\tau(y)=\psi(1,y)$,
a continuous character of $Y$. Normalization evaluates the pair
$(\operatorname{normalClass}(r,1),\tau)$ on these coordinates as
$\psi(z,1)\psi(1,y)=\psi(z,y)$. Surjectivity of `fromCoords` now gives
$\chi$ on the whole quotient. The $1$ in the weight coordinate denotes the
zero weight in multiplicative notation.

## Kernel and descent

Suppose $(d,\tau)$ restricts trivially. By
[`realEllipticDual`](RealEllipticDualProof.md) write
$d=\operatorname{normalClass}(r,n)$. Evaluating on `fromCoords` and using
`normalized_iff` gives
$$
  \operatorname{signLabel}(r)(z)\,
  \left(\prod_{i=1}^m \pi(y)_i^{n_i}\right)\tau(y)=1.
$$
At $y=1$, `signLabel_injective` forces $r=1$. At $z=1$, the equation
identifies $\tau$ with the inverse of `pull π n`. Hence the pair is
`anti π n`. Conversely, `common_trivial` shows that every such pair
restricts trivially. This proves `common_eq_ker`.

Finally `QuotientGroup.liftEquiv` applies to this kernel equality and
`restrict_surjective`. Its value on `project π d` is definitionally
`restrict π P d`, as required.
