# The character contributed by the choice of Levi extension

This calculation tracks the extension in the full-group version of the
opposite-induction comparison of AGIKMS v3, Appendix B.2–B.5.
Let $K$ be open of index two in $G$, and suppose the chosen involution
$\epsilon$ outside $K$ belongs to the Levi $M$ of a parabolic $R$.
Suppose that a character $\delta$ of $M$ is trivial on $K\cap M$.

`liftCharacter` is the character $\widetilde\delta$ trivial on $K$ with
value $\delta(\epsilon)$ on the other component. This value squares
to one. To prove `liftCharacter_restrict`, evaluate at $m$ in the
intersection, or at $m\epsilon$ in the intersection and cancel the
common factor at $\epsilon$. As the radical lies in $K$, projection
to $M$ gives $\delta(\operatorname{pr}(p))=\widetilde\delta(p)$ on $R$.

Given an actual equivalence $e:B\simeq\delta\otimes Y$ of $M$-representations,
`indAssigned` identifies $i_R B$ with $\widetilde\delta\otimes i_R Y$.
First apply $e$ on the inducing modules, commuting the character with
the half-modulus. Then apply the inverse smooth induction twist
equivalence. The resulting function takes the value
$\widetilde\delta(g)^{-1}e(f(g))$ at $g$. In particular this is $e(f(g))$
on $K$. `indAssigned_natural` proves pointwise commutation with induced
maps when the two coefficient equivalences commute with the original maps.

With exterior sign $z$ the same linear map gives `indAssignedIso`

$$
\chi_z\otimes i_R B \simeq
(\chi_z\widetilde\delta)\otimes i_R Y .
$$

`comparisonCharacter` is this product character. Its kernel is open and
contains $K$. For $z^2=1$ its value on $\epsilon$ is $z\delta(\epsilon)$.
