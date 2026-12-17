# Detecting the generic coefficient by a group test

`Langlands.Endoscopy.Tempered.GenericCoefficientStatement` isolates the
representation-theoretic calculation at the start of §D.4. It also asks
for a group test detecting that coefficient. The statement is conditional
on finite splittings and the indicated dimensions of functional spaces.

## Operators and characters

Let $G$ be a Hausdorff, totally disconnected, locally compact group with
its Borel measurable space and a left Haar measure $\mu$. Use
`SchwartzBruhat G` for $C_c^\infty(G)$ and `Distribution G` for its
complex linear dual. Fix a subgroup $U$ and a character $\chi:U\to\mathbb C^\times$.
For any representation $V$ write $W(V)$ for the space
`Whittaker.functionals U χ V` of linear functionals satisfying
$\ell(uv)=\chi(u)\ell(v)$.

For a finite index set $J$, let $R_b$ be admissible complex representations
with equivariant endomorphisms $T_b$. In the connected setting of §D.2,
$J$ indexes the Levi packet members fixed up to equivalence by $w_u$,
$R_b=I_P(\pi_{M,b})$, and $T_b$ includes both the extension pairing and
the normalized operator. The definition `operatorSum` uses
`BaseChange.twistedDistribution` with the same $\mu$ throughout, giving

$$D(f)=\sum_b\operatorname{tr}\bigl(R_b(f)T_b\bigr).$$

The trace is the finite-rank trace. Equivariance implies
$R_b(f)T_b=T_bR_b(f)$ by `Hecke.integratedAction_intertwiner`, which
accounts for the order of operators in §D.2.

A `Splitting` of $R_b$ lists admissible irreducibles $V_{bi}$ with
equivariant inclusions $e_{bi}$ and projections $p_{bi}$ exhibiting a
finite direct sum. For the chosen family of splittings `D`, `Occ D` is
the set of pairs $a=(b,i)$. `theta` is the ordinary character of $V_a$
for $\mu$ and `Generic` means that $W(V_a)$ is nontrivial.

## Statement and scope

Assume $\dim W(R_{b_0})=1$ and $W(R_b)$ is trivial for $b\ne b_0$.
These are the consequences of heredity and uniqueness needed here.
Assume separately `FixesGeneric`, meaning $T_b e_a=e_a$ for each
generic occurrence. Then there are diagonal entries $c_a$ with

$$p_a T_b e_a=c_a\,\mathrm{id}_{V_a},\qquad
D(f)=\sum_a c_a\Theta_{V_a}(f).$$

There is exactly one generic occurrence, it lies over $b_0$, and its
entry is one. Thus the sum of entries on generic occurrences is one.
Copies of any irreducible class can be grouped by adding their entries,
which gives the trace on the multiplicity space of §D.4. The operator
may mix equivalent copies. Neither multiplicity freedom nor disjointness
of the inducing families is assumed.

The additional conclusion gives a nonzero $f\in C_c^\infty(G)$ with
$\Theta_{V_a}(f)$ equal to the indicator of genericity at every occurrence
and $D(f)=1$. This formulation uses finite-family character interpolation
on the distinct classes. Finding the value of the transferred distribution
on such a test requires a separate comparison. In §D.4 the comparison
uses regular nilpotent coefficients in local character expansions. No
transfer or assertion about such expansions is assumed or concluded here.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§D.2, pp. 181–182, and §D.4, pp. 188–189. The individual diagonal
entries refine the multiplicity-space trace on p. 188. The interpolating
test is a derived consequence using the identity twist case of
`Langlands.BaseChange.exists_twistedDistribution_test_values`.
