# Paired action on a split even wing from the original inducing blocks

`Langlands.Endoscopy.Tempered.WingBlockActionStatement` concerns the wing
flag $(c,r)$ of split $\mathrm{SO}_{2(m+1)}$ over a $p$-adic field, with
$m>0$ and $r^2=d$. Fix the additive character and the packet and transfer
tables. Assume ECR1 for tempered keys of strictly smaller degree and the
indicated locally compact, totally disconnected, second countable Borel
structures on the general linear groups.

There is a continuous Levi chart $e$ given by the wing action on matrices.
A width-preserving signed permutation $D$ of the blocks of `c.finish`
admits a lift with that Levi action exactly when its width-weighted sign
sum vanishes modulo two. For each $D$ choose cycles $C$ and degrees $n_i$
with $0<n_i<2(m+1)$. The permutation reads the next position on each
cycle, and the cycle sign is the sum of its signs. The weighted parity is
unchanged. The chart $\beta$ regroups the blocks, casting along equalities
of widths and applying the pinned inverse transpose at the positions
specified by `C.change`. The first position is unchanged, with inverse
width cast $b_{0,i}$. In this chart the action $\theta_i$ rotates the
cycle and uses its accumulated twist on return to the first input.

Use any Haar measure transported by $e^{-1}$ to the product of the chosen
measures on blocks, one measure per degree. Fix a lift $w$ as above, an
admissible $\pi$ with `IsWingInducingModel` for irreducible analytically
tempered blocks $\rho_k$, and an equivalence $A:w\pi\to\pi$. Write
$\pi_{0,i}$ for the first representation of cycle $i$ pulled back along
$b_{0,i}$ and $Y_i$ for its external product repeated along that cycle.
Then there is an equivalence $b$ from $\pi$ to the product of the $Y_i$
pulled back along $\alpha=\beta e^{-1}$. Each $\pi_{0,i}$ is admissible,
has a one-dimensional Whittaker space for the entrywise character, and
admits an extension by the accumulated twist.

The following conclusions for this $b$ require additional transfer data.
Use `IsBlockCharacterSource` on each $\pi_{0,i}$, allowing the ordinary
character or the principal or composite twisted comparison with the
specified quotient and matching conditions. Use `HasSingleTransfer` for
each cycle, including its centralizer measures, orbit hypotheses, and the
weighted sum of characters on the corresponding target group. Call an
operator $T$ paired if for **every** pair of tests $f,g$ whose product
orbital sums agree at every parameter, the twisted distribution of
$(\pi,T)$ on $f\circ\alpha$ equals the sum over all tuples of target
representations of their external product characters on $g$, weighted by
the products of their coefficients.

If $A$ is paired, then in the model $b$ it acts by the tensor product of
extensions of the $Y_i$ fixing every cycle Whittaker functional. Any other
lift of $D$ and paired equivalence give the same Levi automorphism and
linear operator. Every inducing Whittaker functional for the restricted
character is fixed by $A$. Finally, take an intertwiner $R$ to the
induction of $w\pi$ and a splitting of the induction of $\pi$. Whenever
the latter induction has nonzero Whittaker space, assume both induced
spaces of functionals have dimension one, with the two Jacquet values
for a common nonzero inducing functional, nonzero source value and
`WhittakerEquation` for $R$. Then `w.selfMap π R A` acts as the identity
on every generic occurrence in that splitting (`FixesGeneric`).

This is a derived specialization of the extension comparison in AGIKMS,
§1.7 p. 24, §1.10 pp. 29–30 and Appendix D.2 pp. 181–182. The use of the
defining character identity follows the method of Lemma 6.3.1,
pp. 106–107. The cycle reduction and the application to general tempered
blocks are additional arguments. The statement concerns a single fixed
class on the connected wing Levi, including the final degree-one block
when `c.last = m`. It makes no assertion that an arbitrary signed
permutation normalizes a larger disconnected Levi or that the required
matching data and paired identity hold automatically.
