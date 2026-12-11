# Harish-Chandra modules under component conjugation

Let \(G^\circ\) be the identity component of a real reductive group \(G\),
and let \(k\) lie in its maximal compact subgroup \(K\). Conjugation by \(k\)
preserves \(K \cap G^\circ\). It acts on the complex Lie algebra of
\(G^\circ\) by `identityComponentComplexAdjoint`, the complexification of
the restricted real adjoint action.

`harishChandraSpaceConjNormalEquiv` identifies the Harish-Chandra vectors
of a Hilbert action \(\pi\) of \(G^\circ\) with those of its pullback by
\(x \mapsto kxk^{-1}\), using the identity on carrier vectors. The
exponential identity relates the difference quotients for a real direction
\(X\) to those for \(\operatorname{Ad}(k)X\) in the original action.
Induction on derivative words gives the corresponding relation for
iterated derivatives. The adjoint action is bijective, so these words
test smoothness in both directions. The original and pullback compact
orbits have the same range by bijectivity of compact conjugation, which
gives the equivalence of compact finiteness.

`exists_harishChandraModuleOf_conjNormal` equips the pullback space with
its canonical compact and complex Lie actions. The carrier equivalence
intertwines these with the original actions after applying the
respective conjugation automorphisms. The compact identity follows
from the Hilbert action. The Lie identity follows on real directions
from the difference quotients and extends by complex linearity.
