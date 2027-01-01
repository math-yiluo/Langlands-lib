# Smooth character twists of rational weighted characters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.2.6, pp. 337–338, move a quotient character from the test to the
inducing pair. `ChamberCharacterStatement` isolates the smooth character
step at a fixed imaginary parameter, including the transport of the
continued weights. In the quotient setting the character is the pullback
of the chosen extension of a compact character.

Let $L$ realize $M$ as a Levi of $X$ over a non-archimedean local field.
Fix lattice coordinates $e$ for $M$, rational chambers $C$ and a tempered
pair $τ$. Assume `HasCofinalWeights` for $τ$ and `IsWeightedFamily` for
$J$ in these chambers. Thus the operators defining $J$ act by the prescribed
weights on all regular blocks, and such blocks with the required
compatibilities exist at arbitrarily small levels for $τ$.

Let $χ$ be a complex character of the ambient group with open kernel,
invariant under the ambient automorphism and trivial at the image of the
Levi origin. Its restriction $ψ$ along the ordinary Levi inclusion has
open kernel, is unitary and is invariant under the Levi automorphism by
hypothesis. Put $σ=τ\otimes ψ$ with unchanged origin operator.

Multiplication by $χ$ defines a linear equivalence $U$ between the two
base compact pictures. For every two realizing weight families it satisfies
$W_σ(s)U=UW_τ(s)$ at every parameter, including singular parameters of the
standard operators. Consequently for a compact smooth test $f$ and
$g(x)=χ(x)f(x)$ one has

$$J(τ,s,g)=J(σ,s,f).$$

For each Levi height the corresponding `rationalCoefficient` values agree
for the same integration measure. The assertion only needs cofinality for
$τ$ because a block at a level in the kernel of $χ$ can be transported to
$σ$ without changing its rational operator fractions.
