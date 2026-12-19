# Cycle coordinates and parity of a signed permutation

`Langlands.Endoscopy.Tempered.signedCycles` proves
[`SignedCyclesStatement`](SignedCyclesStatement.md) in its universe parameters
`i`, `x` and `a`, for the type exactly as stated there: for every finite type
$I$, the empty type included, every permutation $\sigma$ of $I$ and every sign
vector $\epsilon : I\to\mathbb Z/2$. The statement page gives the source of the
statement, AGIKMS, arXiv:2410.13504v3, Appendix D.2 and §1.10. The proof below is
an elementary argument on finite permutations and does not use that source.

## Notation

For a map $\theta$ of a type $X$ to itself and $e\in\mathbb Z/2$ write
$\theta^{e}$ for `flipBy θ e`: the identity if $e=0$ and $\theta$ if $e=1$. The
signed action `signedAction θ σ ε` is
$$
(w_{\sigma,\epsilon} f)_i=\theta^{\epsilon_i} f_{\sigma(i)} .
$$
Iterates of $\sigma$ are written $\sigma^t$ for $t\in\mathbb N$; in Lean they are
the function iterates `(⇑σ)^[t]`, which agree with the group powers by
`Equiv.Perm.iterate_eq_pow`.

## Lemmas on the signed action

The module first proves five lemmas, stated for an arbitrary type $I$ (no
finiteness is needed for them).

- `flipBy_zero`: $\theta^{0}y=y$.
- `flipBy_flipBy`: if $\theta$ is an involution, then
  $\theta^{e}\theta^{e'}y=\theta^{e+e'}y$. The proof checks the four pairs
  $(e,e')\in(\mathbb Z/2)^2$; the only nontrivial case is $\theta\theta y=y$ with
  $1+1=0$.
- `signedAction_signedAction` (the product rule): for an involution $\theta$,
  $w_{\tau,\delta}(w_{\sigma,\epsilon}f)=w_{\sigma\tau,\ \delta+\epsilon\circ\tau}f$.
  At an index $i$ the left side is
  $\theta^{\delta_i}\theta^{\epsilon_{\tau(i)}}f_{\sigma(\tau(i))}$, and
  `flipBy_flipBy` combines the two flips.
- `signedAction_one_zero`: $w_{1,0}f=f$.
- `exists_iterate_signedAction`: for each $n$ there is a sign vector $e_n$,
  independent of $f$, with $w_{\sigma,\epsilon}^n f=w_{\sigma^n,e_n}f$ for all
  $f$. By induction, $e_0=0$ (`signedAction_one_zero`) and
  $e_{n+1}=\epsilon+e_n\circ\sigma$: the product rule gives
  $w_{\sigma,\epsilon}(w_{\sigma^n,e_n}f)=w_{\sigma^n\sigma,\ \epsilon+e_n\circ\sigma}f$
  and $\sigma^n\sigma=\sigma^{n+1}$.

From these, `iterate_signedAction_two_mul_orderOf` shows that
$w_{\sigma,\epsilon}^{2N}f=f$ for $N$ the order of $\sigma$ (`orderOf σ`), every
involution $\theta$ and every $f$. Since $\sigma^N=1$ (`pow_orderOf_eq_one`), the
previous lemma gives $w_{\sigma,\epsilon}^N=w_{1,e}$ for one sign vector $e$, so
$w_{\sigma,\epsilon}^{2N}f=w_{1,e}(w_{1,e}f)=w_{1,\,e+e}f=w_{1,0}f=f$ by the
product rule, since $e+e=0$ in $\mathbb Z/2$.

## Construction of the cycle coordinates

Let $I$ be finite.

1. **Cycles.** The relation "in the same cycle of $\sigma$" is the setoid
   `Equiv.Perm.SameCycle.setoid σ`. Its quotient is finite; fix a bijection
   $\mathrm{Fin}\,n\simeq I/\!\sim$ (`Finite.equivFin`) and, in the class with
   number $j$, a point $r_j$ (`Quotient.out`).
2. **Lengths.** Every point $y$ is periodic: $\sigma^N y=y$ with $N>0$
   (`orderOf_pos`). So the minimal period $p_j$ of $r_j$
   (`Function.minimalPeriod σ (r j)`) is positive, and $m_j=p_j-1$ satisfies
   $m_j+1=p_j$.
3. **Positions.** The position $\langle j,k\rangle$, $0\le k\le m_j$, is the point
   $\sigma^k r_j$. This map from $\Sigma_j\,\mathrm{Fin}(m_j+1)$ to $I$ is a
   bijection, and `CycleCoordinates.pos` is the resulting equivalence
   (`Equiv.ofBijective`).
   - Injective: if $\sigma^k r_j=\sigma^{k'}r_{j'}$, then $r_j$ and $r_{j'}$ lie
     in the same cycle (`Equiv.Perm.SameCycle.pow_right`), so their classes, and
     hence $j$ and $j'$, coincide. Then $k=k'$ because $t\mapsto\sigma^t r_j$ is
     injective on $t<p_j$ (`Function.iterate_injOn_Iio_minimalPeriod`).
   - Surjective: a point $y$ lies in the class of some $r_j$, so
     $\sigma^t r_j=y$ for some $t\in\mathbb N$
     (`Equiv.Perm.SameCycle.exists_nat_pow_eq`), and
     $\sigma^{t\bmod p_j}r_j=\sigma^t r_j$
     (`Function.iterate_mod_minimalPeriod_eq`), with $t\bmod p_j\le m_j$.
4. **Rotation.** $\sigma(\sigma^k r_j)=\sigma^{k+1}r_j$. For $k<m_j$ this is the
   position $k+1$, which is `finRotate (m j + 1) k` (`coe_finRotate_of_ne_last`).
   For $k=m_j$ it is $\sigma^{p_j}r_j=r_j$ (`Function.iterate_minimalPeriod`), the
   position $0$, which is `finRotate (m j + 1) (Fin.last (m j))`
   (`finRotate_last`). This is the third conclusion of the statement.
5. **Signs.** Put $c_j(t)=\sum_{u<t}\epsilon(\sigma^u r_j)$ for $t\in\mathbb N$,
   so $c_j(0)=0$ and $c_j(t+1)=c_j(t)+\epsilon(\sigma^t r_j)$
   (`Finset.sum_range_succ`). The change at position $\langle j,k\rangle$ is
   $c_j(k)$, and the sign of the cycle $j$ is
   $\sum_{k\le m_j}\epsilon(\sigma^k r_j)$, which equals $c_j(m_j+1)$
   (`Fin.sum_univ_eq_sum_range`). The change at position $0$ is $c_j(0)=0$, and
   the formula for the sign holds by definition: this is the second conclusion.

The exponent is $l=2N$, positive since $N>0$: this is the first conclusion.

## The remaining conclusions

**Parity sum.** Let $d:I\to\mathbb Z/2$ satisfy $d(\sigma i)=d(i)$. By induction
$d(\sigma^t y)=d(y)$ for all $t$. Reindexing the sum over $I$ by the bijection
of step 3 (`Function.Bijective.sum_comp`) and splitting the sum over the sigma
type (`Fintype.sum_sigma`) gives
$$
\sum_i\epsilon_i d_i=\sum_j\sum_{k\le m_j}\epsilon(\sigma^k r_j)\,d(\sigma^k r_j)
=\sum_j\Big(\sum_{k\le m_j}\epsilon(\sigma^k r_j)\Big)d(r_j),
$$
and $r_j$ is the position $\langle j,0\rangle$.

**The action.** Fix a type $X$, an involution $\theta$ and $f:I\to X$. The uniform
period is `iterate_signedAction_two_mul_orderOf` and the product rule is
`signedAction_signedAction`. For the action in cycle coordinates, by the
definition of `CycleCoordinates.read`, step 4 and `flipBy_flipBy`, the read value
of $w_{\sigma,\epsilon}f$ at $\langle j,k\rangle$ is
$$
\theta^{c_j(k)}\theta^{\epsilon(\sigma^k r_j)}f(\sigma^{k+1}r_j)
=\theta^{c_j(k)+\epsilon(\sigma^k r_j)}f(\text{position }\mathtt{finRotate}\,k).
$$
If $k<m_j$, the exponent is $c_j(k+1)$, the change at position $k+1$, so this is
the read value of $f$ at `finRotate (m j + 1) k`. If $k=m_j$, the exponent is
$c_j(m_j+1)$, the sign of the cycle, the position is $0$, and the read value of
$f$ at $\langle j,0\rangle$ is $f(r_j)$ since the change there is $0$.

**Fixed labels.** Let $D$ be an involution of $A$ and $b:I\to A$ with
$w_{\sigma,\epsilon}b=b$ for $D$, that is $b(y)=D^{\epsilon(y)}b(\sigma y)$ for
every $y$. By induction on $t$,
$$
D^{c_j(t)}\,b(\sigma^t r_j)=b(r_j)\qquad(t\in\mathbb N):
$$
the step inserts the fixed-point equation at $y=\sigma^t r_j$ and combines the
two flips with `flipBy_flipBy`. For $t=k\le m_j$ this says that the read value of
$b$ at $\langle j,k\rangle$ is $b(r_j)$, the label at $\langle j,0\rangle$. For
$t=p_j=m_j+1$ we have $\sigma^{p_j}r_j=r_j$ and $c_j(m_j+1)$ is the sign of the
cycle, so $D^{\mathrm{sign}_j}b(r_j)=b(r_j)$; a nonzero sign is $1$ in
$\mathbb Z/2$, and then $D(b(r_j))=b(r_j)$.
