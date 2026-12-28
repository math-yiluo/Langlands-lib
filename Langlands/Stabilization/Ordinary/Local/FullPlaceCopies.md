# Replicating a full completion by split base change

James Arthur, *A stable trace formula III. Proof of the main theorems*,
§7, Lemma 7.2(iv)–(v), p. 98, and the construction after (7.5), p. 100,
uses a finite extension in which a chosen place splits completely. This
statement isolates the arithmetic step. We write $E/F$ for the initial
**global** extension and $L/K$ for its base change.

Suppose $E/F$ is Galois and $P=(v,w)$ is a `FullCompletion`, so that $w$
is the unique place over the finite place $v$. For a full completion
$Q=(v',w')$ of $L/K$, `P.IsCopy Q` means that $v'$ lies above $v$ and
$w'$ above $w$, with both natural maps of completed fields bijective.

`FullPlaceCopiesStatement` asserts that for every natural number $n$ one
can choose a Galois extension $K/F$ and a Galois extension $L/K$ with
$L=KE$ and $[L:K]=[E:F]$. There are $n+1$ copies of $P$ with distinct
base places. For every ordered pair of copies the upper completions admit
an isomorphism carrying each element of $E$ to its image at the other
place. In the sense of `FullCompletion.Compatible`, this isomorphism lies
over an isomorphism of the lower completions respecting the rational
$p$-adic field, and conjugation identifies the two maps from the local
Galois groups to $\operatorname{Gal}(L/K)$.

Taking $n\ge 3$ divisible by the order of the local obstruction allows
$n$ places to be used for the inner twist while reserving a further full
place. The statement assumes the initial full place. It asserts neither
the globalization of reductive groups and tori nor the existence of the
inner twist.
