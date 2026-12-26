# Proof of the lattice restriction for root systems

`rootRestriction` proves `RootRestrictionStatement.{u}` for every universe
`u`. The statement is the root-system part of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.1, printed
pp. 276 and 279. On p. 276 the roots of $T^*$ whose restriction to
$A_{\tilde M}$ lies in $R_J$ form the root system of a subgroup $G_J$. This
subgroup contains $M$ and is invariant under $\mathrm{ad}_\gamma$ for
$\gamma\in\tilde M(F)$, since $\mathrm{ad}_\gamma$ induces the identity on
$A_{\tilde M}$. On p. 279 the set $\mathcal J^{\tilde G_J}_{\tilde M}$ is
identified with a subset of $\mathcal J^{\tilde G}_{\tilde M}$. Classes
for $\tilde G_J$ consist of $a_{\tilde M}-a_{\tilde G_J}$ roots and those
for $\tilde G$ of $a_{\tilde M}-a_{\tilde G}$ roots, so the identification
requires $a_{\tilde G_J}=a_{\tilde G}$. The last clause of the statement
gives this equality of central spaces.

## Normalization

The normalization is that of `RootRestrictionStatement`. Roots are
vectors of a Euclidean space $E$ via the invariant form. `IsRootSet`
requires that $0$ is not a root, that the system is closed under
reflections and that the Cartan numbers are integers. The system need
not be reduced or spanning. The restriction $r|_a$ of a root to the Levi
flat $a$ is its orthogonal projection, `restrictedRoot a r`. The integral
coordinates are $\operatorname{res}(r)=\chi(r|_a)\in\mathbb Z^I$, and the
hypothesis says $e(\operatorname{res}(r))=r|_a$ for $r\in R$, where $e$
is applied after the inclusion $\mathbb Z^I\subseteq\mathbb R^I$. The
submodule $J\subseteq\mathbb Z^I$ plays the role of $R_J$, and
$Q=\{r\in R:\operatorname{res}(r)\in J\}$. There is no saturation of $J$
and no rescaling of roots. The integer
$n=\dim a-\dim Z_R$ uses truncated subtraction, where $Z_R$ is
`centralSpace R`, the common kernel $\mathfrak a_G$ of the roots. A class
in `classes S n` is the $\mathbb Z$-span of $n$ members of $S$ that are
linearly independent over $\mathbb R$.

## The implemented argument

Let $\iota:\mathbb Z^I\to a$ be $\beta\mapsto e(\beta)$, with $\beta$
regarded as a real vector. It is additive and injective because $e$ is a
linear isomorphism and $\mathbb Z\to\mathbb R$ is injective. Thus
$\iota(\operatorname{res}(r))=r|_a$ for every $r\in R$, and an identity
between characters of roots follows from the corresponding identity
between their projections.

*Root system and closure.* We have $Q\subseteq R$, so $0\notin Q$ and
the Cartan numbers of $Q$ are integers. Let $x,y\in Q$ and let $k$ be the
integer with $2\langle y,x\rangle/\langle x,x\rangle=k$. Then
$s_x(y)=y-kx$ lies in $R$. Projection to $a$ is linear, so
$\iota(\operatorname{res}(s_x y))=y|_a-k\,x|_a$. Injectivity gives
$\operatorname{res}(s_x y)=\operatorname{res}(y)-k\operatorname{res}(x)$,
which lies in $J$. Hence $s_x(y)\in Q$. In the same way, if $x+y\in R$
then $\operatorname{res}(x+y)=\operatorname{res}(x)+\operatorname{res}(y)\in J$.
If $r\in R$ and $r|_a=0$ then $\iota(\operatorname{res}(r))=0$. Hence
$\operatorname{res}(r)=0\in J$, and $r\in Q$.

*Levi flat.* Choose $p$ with $a$ equal to the flat of $p$ for $R$, the
common kernel of the roots of $R$ orthogonal to $p$. The flat of $p$ for
$Q$ contains $a$, since $Q\subseteq R$. Conversely, a root of $R$
orthogonal to $p$ is orthogonal to $a$. Its projection to $a$ is then
zero, so it lies in $Q$ by the previous step. Hence the flat of $p$ for
$Q$ is contained in $a$, and the point $p$ defines $a$ as a Levi flat of
$Q$.

*Restricted characters.* Unfolding `restrictedRoots`, `absoluteRootsIn`
and `rootsIn` shows that the nonzero restrictions of roots of $Q$ have
$\chi$-images exactly the members of $S$ lying in $J$.

*Invariance.* Let $w$ map $R$ onto $R$ and preserve restriction to $a$.
Then $\operatorname{res}(w r)=\operatorname{res}(r)$ for $r\in R$. Hence
$w$ maps $Q$ into $Q$. Each $r\in Q$ is $w(x)$ for some $x\in R$, and
$\operatorname{res}(x)=\operatorname{res}(r)\in J$, so $x\in Q$.
Therefore $Q.\mathrm{image}\,w=Q$.

*Central spaces.* Write $Z_Q$ and $Z_R$ for the common kernels. Each
root of $R$ annihilates $Z_R$, so $Z_R\le Z_Q$. The space $Z_Q$ is
contained in every flat of $Q$, so $Z_Q\le a$. Suppose that
$J\in\texttt{classes}\,S\,n$. By the previous step the restricted
characters of $Q$ are $S\cap J$. By `mem_classes_rootsIn`, $J$ is
also a class of length $n$ for this set. Hence $J$ is spanned by
$\beta_1,\dots,\beta_n\in S\cap J$ that are independent over
$\mathbb R$. The vectors $v_i=\iota(\beta_i)\in a$ are independent,
being images under the injective linear maps $e$ and $a\hookrightarrow E$.
Each $\beta_i$ is $\chi(r|_a)$ for some $r\in Q$, so $v_i=r|_a$. For
$z\in Z_Q\subseteq a$ we get
$\langle r|_a,z\rangle=\langle r,z\rangle=0$. Thus the span of the $v_i$
lies in $a\cap Z_Q^\perp$, whose dimension is $\dim a-\dim Z_Q$. Hence
$\dim a-\dim Z_R=n\le\dim a-\dim Z_Q$. Together with $Z_R\le Z_Q\le a$
this gives $\dim Z_Q\le\dim Z_R$, and therefore $Z_Q=Z_R$.
