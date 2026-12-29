# Proof of the admissibility criterion

`Langlands.ZCompact.zCompactAdmissibility` proves
`ZCompactAdmissibilityStatement`. Let $\rho$ be smooth and irreducible
over a field $k$, let $Z$ be central and satisfy `AlmostFG`, and put
$A=\operatorname{im}(k[Z]\to\operatorname{End}_k V)$.

## One fixed space

For any compact subgroup $J$ of invertible pro-order, the normalized
average $e_J$ has range $V^J$ by `normalizedAverage_range`. Each
$\rho(z)$ for $z\in Z$ intertwines $\rho$ with itself. Thus
`normalizedAverage_natural` gives $e_J\rho(z)=\rho(z)e_J$ in
`average_central`.

Suppose that the orbit of $v$ spans $V$ and that the support of
$g\mapsto e_J(\rho(g)v)$ projects into a compact subset of $G/Z$.
`fg_fixed_of_average` applies `fg_fixed_of_bounded` from `CentralSupport`
to this projection. If an open subgroup $L$ fixes $v$, the function is
constant on each coset $gL$. A finite subcover
in $G/Z$, together with central equivariance, puts all its values in the
$A$-span of finitely many of them. The range formula and the spanning
hypothesis give finite generation of $V^J$ over $A$. This step uses
neither irreducibility nor `AlmostFG`.

In `finite_fixed_of_average`, irreducibility gives a nonzero smooth vector.
`finiteType_of_almostFG` uses it to show that $A$ has finite type over $k$.
Now `finite_fixed_of_fg` from `CentralImage` handles the zero fixed space
directly. Otherwise every nonzero element of $A$ acts bijectively on
$V^J$. The determinant form of Nakayama's lemma and faithfulness on
this nonzero space make $A$ a field (`isField_of_fg_fixed`). Zariski's
lemma then gives a finite extension of $k$ (`finite_image_of_fg_fixed`).
Restricting scalars gives finite dimension of $V^J$ over $k$.

## All open subgroups

`isAdmissible` assumes only that for each $v$ and each open subgroup $U$
one can find a compact open $J\le U$ of invertible pro-order satisfying
the bound for $v$. Choose a nonzero vector, whose orbit spans by
`span_range_orbit_eq_top`. The local conclusion for $J$ passes to
$V^U\subseteq V^J$ by `finite_fixedVectors_of_le`.

For the locally profinite case, fix one compact open $H$ of invertible
pro-order. Given an identity neighborhood $N$, `exists_subgroup_in` uses
van Dantzig's theorem to find a compact open $J\subseteq N\cap H$.
Invertibility of pro-order passes to the subgroup of $H$ corresponding
to $J$ and across its continuous group isomorphism with $J$. In
`isAdmissible_of_isZCompact`, take $N=W\cap U$ for the neighborhood $W$
in `IsZCompact`. This supplies the preceding cofinality hypothesis.
Closedness of $Z$ is retained in the statement but the proof never needs it.

## Source

G. Henniart and M.-F. Vignéras, *Representations of a reductive p-adic group
in characteristic distinct from p*, arXiv:2010.06462v3,
`henniart-vigneras-2010-06462-v3`, SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`.
The proof follows §3.3, pp. 8–9, in particular the finite generation
argument before Proposition 3.8 and the central image in Remark 3.9(2).
The determinant argument on the fixed space and the vector-dependent
cofinal criterion are the algebraic and topological refinements used here.
