# Translation of the fibres of abelianization

`Langlands.Stabilization.Descent.tamagawaFibres` proves
`TamagawaFibresStatement`. The argument implements the central subgroup
construction of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.7.5, pp. 878–881, and the comparison in VII.7.12(7)–(8),
(13), pp. 906–907, under the hypotheses in `TamagawaFibres`.

Apply `descentCentralImage`, the proof of `DescentCentralImageStatement` in
the module `Langlands.Stabilization.Descent.DescentCentralImageProof`,
globally to obtain the kernel $N$ and the
embedding $e$ of the quotient of central cohomology. The same theorem for
each $i\in V$ gives a subgroup $M_i$ whose members map to the distinguished
local class. Commutativity of restriction with the central maps gives

$$
\mathrm{loc}(c(z))=x_0
\quad\Longleftrightarrow\quad
z\in\bigcap_i\mathrm{res}_i^{-1}(M_i).
$$

The composite $\varphi=a\circ c$ is a homomorphism by multiplicativity
and cancellation. Intersect the subgroup on the right with
$\varphi^{-1}(U_{ab})$ to obtain $P$. Since $\ell(a(h))=p(\mathrm{loc}(h))$
and $p(x_0)=1$, membership in $P$ is equivalent to $c(z)\in U$.
The restriction $\pi$ of $a$ to $U$ is onto $U_{ab}$ by lifting each pair
$(t,x_0)$ using the hypothesis of VII.7.12(12).

In `central_fibres`, take the image $L$ of $P$ in the quotient by $N$.
The hypothesis $U\subseteq\mathrm{im}(c)$ gives $e(L)=U$, so restricting
$e$ gives an equivalence $E:L\simeq U$. Evaluating on representatives
shows that $\pi\circ E$ preserves products. For each $t\in U_{ab}$ choose
$s\in L$ with $\pi(E(s))=t$. Transport left translation by $s$ across $E$
and restrict to the fibre over $1$. Inverting this equivalence identifies
the fibre over $t$ with the fibre over $1$.

The comparison criterion for $b$ and injectivity of $q$ identify $B$
with the inverse image of $B_{ab}=\{t\in U_{ab}:\ell(t)=r(t)=1\}$.
Finally `descent_fibre_count` decomposes $U$ as the disjoint union of
the fibres of $\pi$ and identifies it with $U_{ab}\times\pi^{-1}(1)$.
Restricting this equivalence gives $B\simeq B_{ab}\times\pi^{-1}(1)$.
The product rule for `Nat.card` gives $|U||B_{ab}|=|U_{ab}||B|$ directly,
without dividing by a possibly zero cardinality.
