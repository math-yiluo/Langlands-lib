# Compact character comparison using the two factors

`factoredPush` proves `FactoredPushStatement` by verifying the hypotheses
of `polarizedPush`.

The lift and kernel hypotheses identify $K_C$ with $x(\ker p)$, so $x(J)$
normalizes $K_C$. Write $b_g=x_g\theta(x_g)^{-1}\in K_C$. For $k=x_g\in K_C$
we have $\theta(k)=b_g^{-1}k\in K_C$. Factor $k$ as a product in
$K_C\cap U$ and $K_C\cap Q$. Since the two character prescriptions are
preserved by $\theta$, this gives $\eta_C(\theta(k))=\eta_C(k)$. This step
is the public lemma `FactoredPush.invariant`, stated for any homomorphism
$x:J\to G$ whose image contains $K_C$ and whose twisted products
$x_g\theta(x_g)^{-1}$ lie in $K_C$. Applying involutivity supplies the
preimage in `CompactType.Invariant`.

If $p(g)=p(j)$ then $w=x_{gj^{-1}}$ belongs to $K_C$ and
$b_g=w b_j\theta(w)^{-1}$. The character values of $b_g$ and $b_j$ agree.
On the first axis take the lift with $x_j\in U$. The character at $b_j$
is $\chi(x_j)/\chi(\theta(x_j))=1$. On the second axis choose the lift
in $Q$, where triviality follows directly. Since $a$ is fixed, $b_g$ is
also $ag\theta(ag)^{-1}$.

To test an intertwiner $x_g$, lift the two coordinates separately and write
$x_g=w x_u x_v$ with $w\in K_C$, $x_u\in U$, $x_v\in Q$. Conjugation by
$x_u$ preserves the compact character on $K_C\cap U$ by multiplicativity
of $\chi$. For $k\in K_C\cap Q$, the element $x_v^{-1}kx_v$ also lies in
that intersection and has character one. Applying the intertwining
equality for $x_g$ to this element gives character one on $x_u k x_u^{-1}$
after cancellation of the conjugation by $w$. Factorization extends these
equalities to $K_C$. The first-factor test now forces $x_u\in K_C$, hence
$p_1(g)=1$.

The two lifts also give surjectivity of $p$. Conjugating the fixed-group
image by $x_g$ introduces exactly the commutator with $a\iota(m)a^{-1}$,
which has character one. This gives the required character equality
for $ag$. The double commutator hypothesis passes directly to
`polarizedPush` and yields the claimed test and mass.
