# Recovering all coordinates from orbit representatives

`Langlands.Endoscopy.Cover.baerCoordinates` proves
[`BaerCoordinatesStatement`](BaerCoordinates.md). The tuple presentation
comes from T. Kaletha, *On L-embeddings and double covers of tori over local
fields*, Amer. J. Math. 148 (2026), §2 and §3.1, pp. 1235–1238, especially
Remark 3.1.3. The character conditions come from §3.2, pp. 1240–1241.
The source is `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

## The inverse to sampling

Fix a point $t$ of the torus and a signed orbit $O$ with representative
$b=O.\mathrm{out}$. Write $x_b$ for the coordinate of a lift at $O$.
If $a=\sigma b$, `expandAt` assigns $x_a=\sigma(x_b)$. This is independent
of the choice of $\sigma$ by `tr_eq`, since any two choices differ on the
right by an element of the stabilizer of $b$, which fixes $x_b$.

On a symmetric orbit, `can_reach` shows that this rule covers every index.
If $\tau b=-b$, the representative equation transports to

$$
\frac{x_a}{x_{-a}}=\sigma\!\left(\frac{x_b}{\tau(x_b)}\right)
=\sigma(\bar b(t))=\bar a(t).
$$

On an asymmetric orbit, `expandAt` assigns $\bar a(t)$ to each index
outside the Galois orbit of $b$. Inside that orbit the representative
equation $x_b=\bar b(t)$ and `value_galois` give the same formula.
Thus `expandLift` satisfies the full tuple equations, including Galois
equivariance. Taking $\sigma=1$ recovers every sampled value. Conversely,
equivariance recovers every symmetric coordinate of a full tuple, and
its asymmetric coordinates are forced by $t$. These are the inverse
identities `sample_expand` and `expand_sample`.

## Topology and the extra sign

The homomorphism `sampleLift` is continuous by coordinate projection.
For each fixed index the branch of `expandAt` is independent of the lift.
The transport branch uses a fixed $F$-linear automorphism of $K$, continuous
by finite dimensionality and completeness of the locally compact base
field. The other branch uses `continuous_value` from `LiftSection`, with
affineness supplied by the torus hypothesis. Coordinatewise continuity
gives continuity of the inverse in the subgroup topologies.

Taking the product of this multiplicative homeomorphism with the identity
on the sign group and composing with the open group quotient by
`relations` gives the open quotient map `present`. The sign remains a
separate factor even when the index set is empty.

## Independence of representatives

For the norm test, `tr_norm` transports a witness $x=y\tau(y)$ at $a$
to the witness $\sigma(y)$ and reversing automorphism
$\sigma\tau\sigma^{-1}$ at $\sigma a$. Transport by $\sigma^{-1}$ gives
the converse. Thus `tr_sign` applies to every coordinate, even when the
tuple lies over a point other than the identity.

For `IsCharacterFamily`, equivariance places $x_a$ in $F_a^\times$,
where the Galois identity for the family applies. On a symmetric orbit
Galois invariance already gives constancy on the signed orbit. On an
asymmetric orbit both norm signs are $1$, and $x_{-a}=x_a^{-1}$ by
negativity of the labels. Multiplicativity on $F_a^\times$ and
`IsCharacterFamily.one` give
$\chi_{-a}(x_{-a})=\chi_a(x_a^{-1})^{-1}=\chi_a(x_a)$.
This proves both assertions in `full_const` without a quadratic
restriction or continuity assumption on the characters.
