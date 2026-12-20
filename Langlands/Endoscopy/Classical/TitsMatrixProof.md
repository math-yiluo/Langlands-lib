# Proof of the product law for the classical Tits matrices

The theorem `Langlands.Endoscopy.ClassicalTits.matrixProduct` proves
`Langlands.Endoscopy.ClassicalTits.MatrixProductStatement` from
`Langlands.Endoscopy.Classical.TitsMatrix`. For every `Kind` (types A, B, C
and the full type D), every rank $n$, every field $K$ of characteristic zero
and all valid signed permutations $a,b$, it shows

$$N(b)\,N(a)=N(ba)\,x(-1),\qquad x=\textstyle\sum_{r\in S}r ,$$

where $N$ is `matrix`, $ba$ is `b.comp a`, $S$ is `returning k a b` and $x$ is
`defect k a b`. The notation and the sources of the statement are those of
`TitsMatrix.md`. The proof computes directly with the explicit matrices. It
does not use reduced expressions.

Write $w=(p_w,f_w)$, so $p_{ba}=p_b\circ p_a$ and
$f_{ba}(i)=f_a(i)\oplus f_b(p_a(i))$ (`comp_perm`, `comp_flip`). Write
$\mathrm{cr}_w(i)$ for `crossings w i`.

## Reduction to one scalar identity per column

Each column $c$ of $N(w)$ has exactly one entry that can be nonzero. It lies in
the row `row k w c` and equals `coeff k K w c`. Hence the entry $(r,c)$ of
$N(b)N(a)$ is $\mathrm{coeff}_b(\mathrm{row}_a c)\,\mathrm{coeff}_a(c)$ when
$\mathrm{row}_b(\mathrm{row}_a c)=r$ and zero otherwise
(`matrix_mul_matrix_apply`). Right multiplication by the diagonal matrix
$x(-1)$ multiplies column $c$ by $(-1)^{\mathrm{exponent}(x,c)}$.

For valid $a$ the rows compose: $\mathrm{row}_{ba}(c)=\mathrm{row}_b(\mathrm{row}_a c)$
(`row_comp`). Validity of $a$ is used only in type A, where it removes the
flips. The two sides therefore have their nonzero entries in the same
places. It remains to show for each column $c$

$$\mathrm{coeff}_b(\mathrm{row}_a c)\,\mathrm{coeff}_a(c)
  =\mathrm{coeff}_{ba}(c)\,(-1)^{\mathrm{exponent}(x,c)} .$$

`coord_cases` sorts the columns into three kinds: an initial column `left k i`,
the paired column `(left k i).rev` (only outside type A), and the middle column
of type B, for which neither $c$ nor its reverse lies below $n$.

## The middle column

Both `row` and `exponent` are trivial there (`row_middle`, `exponent_middle`).
The coefficient is $(-1)^{|F_w|}$, where $F_w$ is the set `flips` of flipped
axes (`coeff_middle`). Since $f_{ba}(i)=f_a(i)\oplus f_b(p_a(i))$ and $p_a$ is
a bijection, $|F_{ba}|\equiv|F_a|+|F_b|\pmod 2$ (`flips_comp_parity`). This
gives the identity (`coeff_comp_middle`).

## Initial and paired columns

Write `leading` as
$\mathrm{lead}_w(i)=(-1)^{\mathrm{cr}_w(i)}\,\kappa^{[f_w(i)]}$, where $\kappa$
(`flipScalar`) is $-2$ in type B, $-1$ in type C and $1$ otherwise
(`leading_eq`). The coefficient of an initial column is $\mathrm{lead}_w(i)$
(`coeff_left`). The coefficient of a paired column is
$\varepsilon\,\mathrm{lead}_w(i)^{-1}$, where $\varepsilon=-1$ for a flip in
type C and $\varepsilon=1$ otherwise (`coeff_rev_left`). The exponent is $x_i$
on the initial column and $-x_i$ on the paired one (`exponent_left`,
`exponent_rev_left`). Only the parity of $x_i$ matters.

Column $i$ of $N(a)$ has its entry in the initial row of $p_a(i)$, or in the
paired row when $f_a(i)$ is set (`row_left`), and the paired column behaves
symmetrically (`row_rev_left`). The proof
separates the four values of $(f_a(i),f_b(p_a(i)))$. In each case the powers
of $\kappa$ on the two sides agree. If exactly one of $a$ and $b$ flips, then
$ba$ flips and $\kappa$ appears once on each side. If both flip, the factors
$\kappa$ and $\kappa^{-1}$ cancel on the left, and in type C the sign
$\varepsilon=-1$ remains. Cancelling $\kappa$ needs $\kappa\ne0$, that is
$-2\ne0$ in type B. This is where characteristic zero is used
(`flipScalar_ne_zero`). Both column identities (`coeff_comp_left`,
`coeff_comp_rev_left`) thus reduce to the parity identity

$$\mathrm{cr}_a(i)+\mathrm{cr}_b(p_a(i))+\mathrm{cr}_{ba}(i)+x_i\equiv
  [\,k=\mathrm C\ \wedge\ f_a(i)\ \wedge\ f_b(p_a(i))\,]\pmod 2 .$$

This is `parity`, and `sign_defect` restates it as an identity of signs. The
signs $(-1)^e$ for $e\in\mathbb Z/2$ are handled by `parSign`.

## The parity identity

**The defect.** A coroot $e_u\pm e_v$ with $u<v$ has odd coordinate exactly at
$u$ and $v$. The coroot $2e_u$ of type B has only even coordinates. The coroot
$e_u$ of type C has coordinate $1$ at $u$ only, and $e_i$ is returning exactly
when $k$ is C and both $f_a(i)$ and $f_b(p_a(i))$ are set
(`returns_single_iff`). Splitting `positive` into its disjoint pieces
`diffs`, `sums` and the single coordinates, `defect_parity` gives

$$x_i\equiv\sum_{j\ne i}P(i,j)+[\,k=\mathrm C\wedge f_a(i)\wedge f_b(p_a(i))\,]\pmod 2 .$$

Here $P(i,j)$ (`pairCount`, taken with the smaller index first) counts the
returning coroots among $e_u-e_v$ and, outside type A, $e_u+e_v$, where
$u<v$ and $\{u,v\}=\{i,j\}$.

**The crossings.** The count $\mathrm{cr}_w(i)$ is the number of $j$ that
satisfy the condition `CrossTerm w i j` (`crossings_parity`). Reindexing the
count for $b$ by the bijection $j\mapsto p_a(j)$ writes the left side of the
parity identity as a sum over $j$.

**One pair at a time.** It remains to show, for all $i,j$,

$$[T_a(i,j)]+[T_b(p_a i,p_a j)]+[T_{ba}(i,j)]+P(i,j)\equiv0\pmod 2,$$

where $T_w$ is `CrossTerm w` (`pair_parity`). For $i=j$ every term vanishes.
For $i\ne j$ the coroot $\pm e_u\pm e_v$ is positive exactly when its signs are
$(+,-)$ with $u<v$, or $(-,+)$ with $v<u$, or $(+,+)$ outside type A
(`mem_positive_pair`). Hence membership in `returning` is decided by the
relative orders of $i,j$, of $p_a(i),p_a(j)$ and of $p_bp_a(i),p_bp_a(j)$ and by
the four flips $f_a(i),f_a(j),f_b(p_a i),f_b(p_a j)$ (`returns_pair_iff`). The
identity is checked in each of the $2^3\cdot2^4$ cases, and in the $2^3$ cases
of type A, where there are no flips. Summing over $j$ gives `parity`.

## Axioms

`matrixProduct` depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
