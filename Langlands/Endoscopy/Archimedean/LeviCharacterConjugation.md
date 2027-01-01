# Infinitesimal characters under Levi conjugation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4, pp. 461–463 uses cuts by ambient spectral type on Weyl invariant Paley–Wiener families. `LeviCharacterConjugationStatement` gives a criterion for the compatibility of such cuts with transport between two Levi components. This is a derived algebraic result.

The first assertion concerns a complex Lie algebra isomorphism $F$ restricting to a given complex linear isomorphism $T$ between two Lie subalgebras. If $\Lambda$ is a Harish-Chandra parameter of $\chi$ on the target, then $\Lambda\circ T$ is a parameter of the pullback of $\chi$ by the center map induced by $F$. The convention for the shift by the half-sum of roots is that of `IsHarishChandraParameter`.

For the second assertion take two `InfinitesimalBlocks` with labels satisfying `Labels` for the same shift $\delta$. Their Cartans have cocharacter maps $c_B,c_D$ from the same real vector space. The predicate `ConjugateEntry` asks for a Lie algebra isomorphism $F$ and an ambient Weyl element $g$ with
$$ F(c_B(m))=c_D(gm). $$
It also asks for a linear map between the distribution spaces intertwining the actions of the enveloping centers along $F$, with nonzero matrix entry from basis element $i$ to basis element $k$. The conclusion is equality of the ambient spectral labels at $i$ and $k$. The witness may depend on the pair. In particular the criterion allows a phase in transport of a basis vector.

The hypotheses leave the construction of this intertwining map from geometric conjugation separate. They require no identification of the two local indexing sets or of the two enveloping algebras by equality.
