# A torus point comparing two splitting cocycles

This construction in `Langlands.Endoscopy.TransferFactor.Splitting` implements
the change of conjugating element in Langlands and Shelstad, *On the definition
of transfer factors* (1987), §2.3, (2.3) and Lemma 2.3.A. The notation $m(A,w)$
is `factor d n A w` from `SplittingFactors`, with torus factor $x(A,w)$.

Let $d$ be a rational splitting of an affine group scheme $G$ locally of finite
type over $F$, with pinned torus $\bar T$ split by an infinite extension field
$K$. Let $T$ be a maximal torus. Suppose $h,h'\in G(K)$ with isomorphisms $e,e'$
identify $\bar T_K$ with $T_K$ by conjugation. The lemma `compare_classes`
assumes `PinnedNormalizerCosetsStatement` and a canonical Tits section $n$
acting by its Weyl indices, containing the given Tits elements in its image,
and equivariant under the pinned Galois action. Let $R$ be a finite set of
geometric characters of $T$ containing every transported root for all such
identifications. Given $a$-data $a$ on $R$ and any function $a'$ agreeing with
$a$ on $R$, any two splitting classes for $a$ and $a'$ coincide.

## Construction and proof

Conjugation by $h^{-1}h'$ acts on $\bar T(K)$ by $e^{-1}e'$. Applying the
normalizer coset hypothesis gives $h^{-1}h'=n(\mu)s$ with $s\in\bar T(K)$
(`relative_coset`). For $A_j=a(\beta_j)$, where $\beta_j$ is the root
transported by $e$, `comparisonPoint d n e μ s A` is
$$
y=e\big(x(A,\mu)\operatorname{Int}(n(\mu))(s^{-1})\big).
$$
The identity `compare_point` uses the normalizer action and cancellation to
compute its image in $G(K)$ as $h m(A,\mu)h'^{-1}$.

For each $\sigma\in\operatorname{Aut}(K/F)$, take $w,w'$ such that the actual
Tits points in the two given cocycles are $n(w),n(w')$. Thus $h^{-1}\sigma(h)$
and $h'^{-1}\sigma(h')$ are in the corresponding cosets. Write $\sigma_0$ for
the pinned action and $v=\sigma_0\mu\sigma_0^{-1}$. By `relative_action`, on
characters $w\sigma_0 e^*=e^*\sigma$, and likewise for $w',e'$, while
$\mu(e')^*=e^*$. After composing on the right with $\sigma_0(e')^*$ these
relations give identical actions for $wv$ and $\mu w'$. The character action
is faithful by `RootPairing.Equiv.weightHom_injective`, so $wv=\mu w'$
(`relative_weyl`). This argument works with the indices of the actual points
regardless of how they were expressed as words.

Root transport for $h^{-1}h'$ gives $A'=A\circ\mu$ for the coefficients
obtained with $e'$ and $a'$. The two conditions on $a$ give
$A_{-j}=-A_j$ and $A_{w\sigma_0 j}=\sigma(A_j)$. Using `smul_factor` and
`factor_mul` yields
$$
m(A,w)\sigma(m(A,\mu))=m(A,wv)=m(A,\mu w')=m(A,\mu)m(A',w').
$$
Replacing each cocycle by the expression from `cocycle_eq` shows
$z'(\sigma)=y^{-1}z(\sigma)\sigma(y)$ after mapping to $G(K)$. Injectivity on
torus points gives the same identity in $T(K)$. This is the defining relation
in `TwistedConjugacy.cohomologySetoid`, hence the two locally constant classes
are equal by quotient soundness and subtype extensionality.
