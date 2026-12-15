# A compact normalizer section and a conjugate character sum

Let $\mathfrak t$ be a compact Cartan and $U$ a normal subgroup containing
$G^\circ$. `compactNormalizerRep` chooses representatives $r_q$ of $G/U$
inside the compact normalizer of $\mathfrak t$.

`compactCartanIdentityComponent` first supplies a compact representative
$a$ modulo the identity component. Its translate of $\mathfrak t$ is another
compact Cartan. View both Cartans in the identity component via
`identityComponentLieAlgEquiv` and apply the conjugacy theorem of
`CompactCartanConjugacy` there. The resulting compact element $b$ takes
the translate back to the original Cartan. Thus $ba$ normalizes the
Cartan without changing the coset. This construction needs no connectedness
assumption on $G$.

`fullCompactCharacterSum_eq_conjugates` applies this section when the quotient
is finite, the zero group is all of $G$, every element of $U$ acts on the
Cartan as some element of $G^\circ$ does, and the pointwise stabilizer lies
in $U$. Suppose $\Theta$ satisfies the compact Cartan character formula on
the zero group with the given parameter and positive system. For a regular
$g=\exp X$ with $X\in\mathfrak t$, the full normalized sum equals

$$\sqrt{|D(g)|}\sum_{q\in G/U}\Theta(r_q^{-1} g r_q).$$

Indeed, `fullCompactCharacterSum_eq_sum` splits the actions into connected
Weyl sums. Exponential equivariance identifies their arguments as logarithms
of the displayed conjugates. `normalized_eq_compactCharacterWeylSum` evaluates
each sum, and invariance of the Weyl discriminant gives the common factor.
Only the restriction of $\Theta$ to compact Cartan exponentials is used.
