# Projecting the weighted twist count onto a character

`schemeTrace` proves [`SchemeTraceStatement`](SchemeTrace.md)
from the component action on compact supports, using the component average
and the geometric fixed point count. The formula is the separated scheme
case of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.3–6,
pp. 136–138, with the scheme denoted by $X$ and the acting group by $G$.

## From twists to traces

Write $c:G(\bar k)\to B$ for the component projection and $\sigma$ for
geometric Frobenius. By `pointComponents`, $c$ is surjective and the
Galois action on $B$ gives an automorphism $\tau$ with
$c(\sigma p)=\tau(c(p))$. Choose a section $t$ of $c$ as a map of sets.
By lifting each $b\in B$, the hypothesis on the character gives
$\kappa(\tau b)=\kappa(b)$.

[`schemeAverage`](SchemeAverageProof.md) gives a finite enumeration
of $B$, finiteness of the twist groupoid up to isomorphism and finiteness
of its automorphism groups. It expresses the weighted cardinality times
$|G^0(k)|$ as

$$
 \frac{1}{|B|}\sum_{b\in B}\kappa(b)
  \#\{x\in X(\bar k)\mid t(b)\cdot\sigma x=x\}.
$$

Put $V_i=H_c^i(X_{\bar k},\overline{\mathbf Q}_\ell)$ and let $F_i$ be
`compactFrobenius` in degree $i$. By
[`compactTranslationAction`](CompactTranslationProof.md), $F_i$ is
bijective and there is a representation $\rho_i$ of $B$ satisfying
$\rho_i(c(p))=T_p^*$ for translation $T_p$. Lifting each component again
gives $F_i\rho_i(b)=\rho_i(\tau b)F_i$ from the same theorem.
By [`geometricCount`](GeometricCountProof.md), the count at $b$ is

$$
 \sum_i(-1)^i\operatorname{Tr}(T_{t(b)^{-1}}^*F_i\mid V_i)
 =\sum_i(-1)^i\operatorname{Tr}(\rho_i(b^{-1})F_i\mid V_i).
$$

Here $c(t(b)^{-1})=b^{-1}$ follows from the homomorphism law for $c$
and the section identity. Thus the inverse occurs on the operator and
the weight remains $\kappa(b)$.

## Restriction and degree support

The character space in the statement is an intersection of eigenspaces
over all $p\in G(\bar k)$. Replacing $T_p^*$ by $\rho_i(c(p))$ and
using `Function.Surjective.iInf_comp` identifies it with

$$
 W_i=\bigcap_{b\in B}\ker(\rho_i(b)-\kappa(b)\,\mathrm{id}).
$$

`graded_projection` substitutes this equality for the whole family of
submodules. The intertwining law and the invariance of $\kappa$ let
`FiniteCharacter.restrict` define an automorphism $R_i$ on each $W_i$.
Its value after inclusion is $F_i$ applied to the original vector,
which proves `IsCharacterFrobenius`.

By `geometricCompact`, every $V_i$ is finite dimensional and there is
a finite set $s\subset\mathbb Z$ outside which $V_i$ vanishes. The
same vanishing holds for $W_i$. In `trace_on_degrees`, every endomorphism
outside $s$ is zero, so the finite-support sum equals the sum over $s$.
`Int.coe_negOnePow` converts the sign in any integer degree $i$ to
$(-1)^{|i|}$ in the coefficient field. Applying
[`alternatingTraceSum_restrict`](../../Representation/Finite/CharacterTraceSumProof.md)
to the family indexed by $s$ with exponent one identifies the component
average of twisted traces with $\sum_i(-1)^i\operatorname{Tr}(R_i\mid W_i)$.
This is `characterTrace` on the required spaces.
