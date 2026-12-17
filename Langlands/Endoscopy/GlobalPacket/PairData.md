# The completed GL product in the global epsilon character

`PairFactors.ofGL` supplies the local scalars in [the block formula](Epsilon.md) recalled by AGIKMS Appendix F p. 220, proof of Propositions F.8.2(2) and F.8.4(2). The application concerns the character in Arthur §1.5 pp. 46–47 (1.5.6)–(1.5.7) and Mok §2.5 p. 34 (2.5.3)–(2.5.6). The comparison with the adjoint definition remains separate.

## Input

Use a common nontrivial unitary character of the adèles of the GL field $E$, trivial on $E$. `AdditiveData` includes its real and complex components. In the unitary application one must choose the pullback of the character of the base by trace and check invariance under conjugation.

For each ordered pair of classes used on **distinct blocks**, supply `PairData`. The predicate `Used` forgets Arthur lengths only after checking distinctness. Thus the construction can use the same class twice, and changing the lengths while keeping the two classes fixed does not change the local factors.

* `Presentation` takes a cuspidal realization in the prescribed class, its contragredient, spectral presentations of both with irreducible admissible finite components, and the real and complex standard module parameters of the original realization.
* The [finite choice](../../Global/Factors/CuspidalPairFactorData.md) specifies the local additive components, self-dual measures, pair polynomials and epsilon factors $c_v q_v^{-m_v t}$. The exceptional set $S$ must satisfy `IsUnramifiedOutside`.
* At infinity `infinity` uses the real or complex pair epsilon factor with the self-dual measure scale $\sqrt{|a_v|}$ or $|a_v|$ respectively, as in the [completed equation](../../Global/Factors/CuspidalPairFunctionalEquationStatement.md).

Existence and compatibility of these choices are GL inputs. In particular one must relate the parameters and normalization used here to those for the local packets.

## Completion and signs

`support` uses the finite epsilon datum $(1,0)$ away from $S$. The product thus reduces to the disjoint union of the infinite places and $S$. Partitioning the former into real and complex places gives `infinity_prod`. Consequently `product` identifies the value at every $t$ with the [completed epsilon product](../../Global/Factors/CuspidalPairCompletedEquationTransfer.md) $C(t)$. Specializing to $t=1/2$ proves `root_ofGL`. The value one assigned to unused pairs does not enter a row of the character.

`reciprocal` takes two equations holding off discrete exceptional sets,

$$
\Lambda(t)=C(t)\Lambda^d(1-t),\qquad
\Lambda^d(t)=C'(t)\Lambda(1-t).
$$

Assume $\Lambda$ is nonzero on a punctured neighborhood of $1/2$. Reflection preserves this neighborhood filter. Substituting the second equation into the first and cancelling there gives $C(t)C'(1-t)=1$ near the center away from the center itself. Continuity of the completed epsilon products gives $C(1/2)C'(1/2)=1$, even when $\Lambda$ vanishes or has a pole at the center.

For `signs_of_equations` one supplies a single equation for each pair after identifying the dual completed function by transport of places. Applying the calculation with the same equation twice gives square one. Local interchange gives symmetry of the product. The theorem uses only the displayed equation and punctured nonvanishing for the functions supplied. Proving those properties for the completed L-functions and identifying the simultaneous dual via the arithmetic action are still required in applications.
