# Representations of a double cover with a genuine character

`Langlands.Endoscopy.Cover.LeviRepTwistStatement` gives the representation
calculation in Kaletha, *On L-embeddings and double covers of tori over local
fields*, Amer. J. Math. **148** (2026), Remarks 6.4.5 and 6.4.6, p. 1284.
It applies to a topological short exact sequence
$\mu_2\xrightarrow{i}X\xrightarrow{\pi}M$ with a continuous genuine character
$\chi$. In the Levi application $X=M(F)_\pm$, the base is $M(F)$, and $\chi$
is pulled back from the abelianization cover by the first projection.

On an arbitrary complex vector space, an action $b$ of $X$ is genuine if and
only if it can be written uniquely in the form

$$b(x)v=\chi(x)\,a(\pi(x))v$$

with $a$ a representation of the base. Conversely, each $a$ gives a unique
such $b$. This is algebraic descent of $\chi^{-1} b$ along the quotient.
Also, for any second continuous genuine character $\psi$ there is a unique
continuous ordinary character $\delta$ with $\chi=\psi\,(\delta\circ\pi)$.
Continuity here comes from the quotient topology. For two characters pulled
back from the abelianization cover the same assertion there supplies an
ordinary character of the abelianization, which can then be pulled back
to the base. This argument does not require surjectivity on rational points
of the abelianization map.

For the passage to classes, `P` and `Q` are `Refined.Spectrum` structures,
with chosen representatives of the irreducible admissible classes.
`TwistAdmissible` asks that the respective tests for membership in these
local categories agree for actions on the same space related by the displayed
formula. It leaves the analytic category as input. `IsClassTwist` allows a
linear change of coordinates between the two representatives. Under this
compatibility assumption twisting by $\chi$ gives a unique equivalence of
ordinary classes with the genuine classes of the cover satisfying that
relation. For twists of $a,a'$ by $\chi,\psi$ respectively, the resulting
classes agree exactly when $a'$ is the twist of $a$ by $\delta$. Thus the
change of pair is $(a,\chi)\mapsto(a\otimes\delta,\chi\delta^{-1})$, with
pullbacks understood. This part uses the surjectivity of $\pi$ to test the
intertwining relation on the base. No parameter or packet correspondence is
asserted here.
