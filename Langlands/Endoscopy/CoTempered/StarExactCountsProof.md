# Counting along the image of a composition series

`starExactCounts` proves [StarExactCountsStatement](StarExactCounts.md).
Let $A$ be an admissible smooth complex representation of finite length of
$L$, and let $f(\pi)$ be its Jordan–Hölder multiplicity at the chosen model
$V_\pi$ of each admissible irreducible class $\pi$. Suppose $\Phi$ preserves
short exact sequences of finite-length objects. For a fixed representation
$T$ of the output group, suppose that whenever $f(\pi)>0$, a composition
series of $\Phi(V_\pi)$ counts $w(\pi)$ factors equivalent to $T$. Then
$\Phi(A)$ has a composition series whose count of $T$ is
$$
\sum_{\pi\in\operatorname{supp}(f)} f(\pi)\,w(\pi).
$$
The target $T$ can have its own carrier universe and need not be irreducible.

## Why the input support suffices

Choose a composition series $0=B_0\subseteq\cdots\subseteq B_n=A$ and write
$Q_j=B_{j+1}/B_j$. In `label`, admissibility passes from $A$ to $B_{j+1}$
by inclusion and then to $Q_j$ by the quotient projection, using cofinality
of compact open subgroups of $L$. Thus the simple factor $Q_j$ has a label
$\pi_j$ and an equivalence $Q_j\simeq V_{\pi_j}$.

By `HasJordanHolderMultiplicity.unique`, the count $f(\pi)$ may be read on
this one series for every $\pi$. The indices counted are precisely those
with $\pi_j=\pi$, since `TraceScalarProof.eq_of_equiv` identifies labels
whose models are equivalent. Hence `column` gives
$$
f=\sum_{j=0}^{n-1}\delta_{\pi_j},
\qquad \delta_\pi=\texttt{Finsupp.single}\;\pi\;1.
$$
In particular, $j$ itself witnesses that the finite set of indices counted
by $f(\pi_j)$ is nonempty. This proves the support test `mem` used to invoke
the hypothesis on $\Phi(V_{\pi_j})$. The lemma `transport` maps the
isomorphism through $\Phi$ and transports the count back to $\Phi(Q_j)$.

## Adding the image counts

For the initial term, `start` uses the short exact sequence with both maps
the identity on the zero representation $B_0$. Its image again has identity
maps, so the whole carrier of $\Phi(B_0)$ is the kernel of the identity.
This gives finite length and a composition series. Additivity on that same
sequence and uniqueness give $c_0=c_0+c_0$ for its count, hence $c_0=0$.

Each $B_j$ has finite length as a subrepresentation of $A$, and each $Q_j$
has finite length by simplicity. Thus $\Phi$ preserves the short exact
sequence with terms $B_j,B_{j+1},Q_j$. In `along`, induction using
`jordanHolderShortExactAdditivity` constructs a composition series and a
count for each $\Phi(B_j)$. Uniqueness gives
$$
c_{j+1}=c_j+w(\pi_j).
$$
Summing cancels the intermediate counts and gives $c_n=\sum_j w(\pi_j)$,
including the empty sum when $n=0$. Transport from the top subrepresentation
gives the count on $\Phi(A)$. Applying `Finsupp.linearCombination ℕ w` to
the expansion of $f$ above gives exactly this sum. The proof never assumes
that $\Phi$ preserves finite length on arbitrary objects.

The motivation is the extraction of a fixed coefficient from the Jacquet
module in [AGIKMS, Appendix C, Definition C.2.1(1)](https://arxiv.org/abs/2410.13504v3),
printed p. 167. The proof derives the general counting formula from
Jordan–Hölder additivity. An application to Jacquet restriction must supply
the exactness and constituent counts in the hypotheses.

Source `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
