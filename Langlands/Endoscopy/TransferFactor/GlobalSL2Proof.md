# Rational conjugacy and the adelic SL₂ sign

`Global.Quadratic.sign` proves [SignStatement](GlobalSL2Statement.md).
On the adelic image locus, both the single-torus pairing and the adelic
factor are $+1$ if the adelic conjugacy class meets $\mathrm{SL}_2(F)$
and $-1$ otherwise. This is the SL₂ sign in Langlands–Shelstad,
*On the definition of transfer factors*, §6.1 between (6.1.1) and
(6.1.2). The proof uses the geometric adelic image criterion and
single-torus class of §6.3 after (6.3.1), through the definition
following Lemma 6.3.B (PDF pp. 43, 46–47,
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

The three explicit hypotheses have the following roles.

| Hypothesis | Declaring module | Use |
| --- | --- | --- |
| `SL2.RealizationStatement` | `Langlands.Stabilization.Elliptic.SL2.Realization` | Quasi-splitness, simple connectedness, existence of the torus model and the isomorphism $T_{\rm sc}\to T$ |
| `FirstObstructionStatement` | `Langlands.Stabilization.Elliptic.FirstObstruction` | Uniqueness and existence of the obstruction and the criterion for its triviality |
| `GlobalTorusTateNakayamaStatement` | `Langlands.Stabilization.Elliptic.AdelicTorusDuality` | Identification of the obstruction group with characters of the dual component group and the evaluation rule |

## Comparison with the first obstruction

Let $K=\overline F$, $B=K\otimes_F\mathbb A_F$ and $G=\mathrm{SL}_2$.
The regular section $x$ for $z=a+b\eta$, $b\ne0$, centralizes itself.
Since the [model](../../Stabilization/Elliptic/SL2/Realization.md)
represents its centralizer, $x$ has a preimage in the torus. For any
such preimage the adelic conjugation equation reads $g\delta g^{-1}=x$
in $G(B)$. It holds with $g=1$ for the diagonal section. In general
interchanging the tensor factors gives the equality of conjugacy classes
used in [FirstObstructionStatement](../../Stabilization/Elliptic/FirstObstruction.md).
The derived group is $G$ itself. Rational sections and affine $F$-points
agree because the affine test object for $F$ is isomorphic to the
terminal object over $\operatorname{Spec}F$. Thus `MeetsByDerived`
agrees with `MeetsRational`.

The preimage inclusion $T_{\rm sc}\to G$ equals the composite through $T$
by the pullback equation for the identity cover. The identity twist admits
discrepancy $1$ at every $\sigma$. Conversely, a discrepancy $h\in G(K)$
for this twist centralizes $x$ since $\sigma(x)=x$. The centralizer
property and the range formula for the pullback therefore lift $h$ to
$u\in T_{\rm sc}(K)$. If $t_\sigma$ represents the first obstruction
and maps to $g\sigma(g)^{-1}\operatorname{diag}(h)$, then
$$
  t_\sigma\,\operatorname{diag}(u)^{-1}
      \longmapsto g\sigma(g)^{-1}.
$$
This correction preserves the projected cocycle in
$T_{\rm sc}(B)/T_{\rm sc}(K)$. In the other direction the choice $h=1$
works for each $\sigma$ without changing any representatives. Thus
`mu_iff_first` identifies `HasMuT` and `HasFirstClass` for every class.

An element of the Galois group acts by negation on the cocharacters of
the norm-one torus. The injective equivariant coroot map gives the same
action on the preimage lattice. Every invariant integral linear form on
it is zero, proving ellipticity. The first obstruction result now supplies
existence and uniqueness of $\mu_T$ and the equivalence
$$
\mu_T=1\quad\Longleftrightarrow\quad
\operatorname{Int}(G(\mathbb A_F))\delta\ \cap G(F)\ne\varnothing .
$$

## Evaluation

By realization the projection $T_{\rm sc}\to T$ is an isomorphism.
Pulling back a fixed dual point along its inverse and applying
`quadraticKappa_cases` on the norm-one torus gives two possibilities.
Transporting back yields $1$ or the
[restricted endoscopic point](../Data/SL2CorootRestriction.md) $\kappa$.
Their images exhaust the component group. A character of this group is
trivial exactly when its value at $[\kappa]$ is $1$. Also $\kappa^2=1$
by applying the same dichotomy to its inverse, so the only other
possible value is $-1$.

The [global Tate–Nakayama isomorphism](../../Stabilization/Elliptic/AdelicTorusDuality.md)
sends $\mu_T$ to the trivial character exactly when $\mu_T=1$. Its
evaluation rule, together with uniqueness of the class and of the
restricted point, identifies `HasDValueAt` with equality to the resulting
sign. The lemma `dAt_eq` then evaluates `dAt` at this unique value.

For any second model of the same quadratic torus and any regular
rational reference section as in the statement, `reference_value`
applies the same argument to its diagonal image. Conjugation by $1$
witnesses both the image condition and rationality. Thus the general
[factor `deltaAt`](AdelicFactor.md) has the §6.3 normalization
$$
  \Delta_{\mathbb A}(\gamma_H,\delta)
    = \frac{d(\bar\gamma_H,\bar\gamma_G)}{d(\gamma_H,\delta)}
    = \frac{1}{d(\gamma_H,\delta)}
    = d(\gamma_H,\delta),
$$
since each of $1$ and $-1$ is its own inverse.
