# Translating the Borel expansion at infinity

`leftArgument b u` is the compactly supported test $x\mapsto u(bx)$. Translation preserves the adelic test condition by `isAdelicTestFunction_comp_mul_mul`. Given a maximal compact subgroup $K$, `exists_borelTranslation` gives one infinite adelic element $b$ for which this operation takes left invariance at infinity under the standard compact to the same condition for $K$. Indeed, the infinite parts of both compact groups are maximal, so `infiniteAdelicMaximalCompactConjugacy` puts the infinite part of $K$ into the standard compact by conjugation with $b$.

An infinite translation preserves `LeftFixedOutside`, since the images of the two adelic factors commute. It also preserves `RealizesSectionWord` when applied to both tests. Translating the argument of a test by $b$ evaluates its convolution at $xb^{-1}$. At the level of sections the outside word commutes with this translation by induction on the list, using commutation with each finite place insertion.

`continuousDiagonal_leftArgument` applies the inverse translation to both tests and pulls the cutoff back by $x\mapsto xb$. The resulting continuous diagonal integral is unchanged. The row identity follows by testing against arbitrary vectors and using `canonicalRow_mk`. The change of variables uses right invariance of the canonical measure.
