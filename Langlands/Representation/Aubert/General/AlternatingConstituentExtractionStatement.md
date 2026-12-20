# Constituents detected by the unadjusted alternating operator

This file states `Langlands.Aubert.General.AlternatingConstituentExtractionStatement`; it
does not prove it.

## Setting

`G` is a locally compact nonarchimedean group. For a finite type `ι` and every finite subset
`I` of `ι`, the data `P I`, `M I`, `U I` are subgroups of `G` with a semidirect
decomposition `h I : IsSemidirectDecomposition (P I) (M I) (U I)`, `U I` closed, and
`hfl I : ParabolicFiniteLength (h I) (hU I)`: normalized induction and normalized Jacquet
restriction along `(P I, M I, U I)` preserve finite length and short exact sequences of
finite-length representations. Under these hypotheses `alternatingOperator P M U h hU hfl`
is the unadjusted alternating operator `D_G = ∑_I (-1)^{|I|} i_I ∘ r_I` on the exact
finite-length Grothendieck group `FiniteLengthGrothendieckGroup ℂ G`, with carriers in
`Type (max uG uV)`.

The coefficient of an irreducible `X` in a class `x` is
`factorMap x (irreducibleIsoClass X hX)`, where `factorMap` sends a class to its integral
combination of irreducible isomorphism classes; on the class of an actual finite-length
representation it is the Jordan–Hölder multiplicity.

## The statement

Let `A` be a smooth complex representation of `G` of finite length and `X` an irreducible
smooth representation, both with carriers in `Type (max uG uV)`. If the coefficient of `X`
in `D_G[A]` is nonzero, then there exist an irreducible smooth representation `Z` that is a
subquotient of `A` (`SmoothRep.IsSubquotient Z A`) and a finite subset `I` such that `X` is
a subquotient of `(inductionJacquetFunctor (h I) (hU I)).obj Z = i_I (r_I Z)`.

## Mathematical origin

This is the support argument behind the use of Aubert duality in Atobe–Gan–Ichino–Kaletha–
Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504v3), Lemma C.2.3 and the proof of Lemma 7.2.3: an irreducible
representation occurring in the Aubert involution of `A` (Aubert, *Dualité dans le groupe
de Grothendieck de la catégorie des représentations lisses de longueur finie d'un groupe
réductif p-adique*, Trans. Amer. Math. Soc. 347 (1995), Définition 1.5) must occur in one of
the terms `i_I r_I Z` for a constituent `Z` of `A`. It follows from linearity alone: the
class of `A` is the sum of the classes of its composition factors, `D_G` and the coefficient
map are additive, and a coefficient of an actual finite-length representation is positive
exactly when the irreducible is one of its subquotients. No exactness of the functors beyond
the hypotheses `hfl` is used, and the signs of the terms play no role.
