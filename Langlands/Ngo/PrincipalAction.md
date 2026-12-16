# The principal action and uniqueness of the triple

Fix a split pinning \(p\) over a field \(k\). Set \(e=\) `principalPlus p`
and \(H=\) `principalH p`, the tangent of the positive coroot sum.
`principalMinus p` selects an \(f\) in degree \(-1\) such that
`IsPrincipalTriple p H f` if one exists, with value zero otherwise.
The fallback makes this a function on all split pinnings.

Both statements assume `GoodCharacteristic k p.base`. Thus the field has
characteristic zero or its characteristic exceeds twice the Coxeter bound
\(h\). Write \(d=h-1\) with natural subtraction.

`PrincipalGradingStatement` asserts the following for the selected \(f\).

* It satisfies the triple conditions and belongs to degree \(-1\).
* \(E=\operatorname{ad}(e)\) and \(F=\operatorname{ad}(f)\) obey
  `Langlands.Algebra.IsGradedSl2` for the height grading with bound \(d\).
  In particular \([E,F]=\operatorname{ad}(H)\) acts on degree \(n\) by \(2n\).
* \(E^{2d+1}=0\), and every subspace stable under \(E,F\) admits a stable
  complement (`Langlands.Algebra.Sl2CompletelyReducible`). These operators
  and their commutator describe the principal action on the whole Lie algebra.

If there are roots, \(2d+1=2h-1\). With no roots the grading is concentrated
in degree zero, \(h=d=0\), and the exponent is one.

`PrincipalTripleStatement` asserts existence and uniqueness of the pair of
remaining entries, identified explicitly as \((H,f)\). Uniqueness ranges over
all pairs satisfying the equations with the prescribed \(e\), toral derived
membership for the first entry and the empty-root convention. It imposes no
degree condition on the competing lowering element. For a torus the explicit
zero convention matters in characteristic two.

## Source

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8 and §1.2 p. 9, preceding Lemma 1.2.1,
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The grading by integer height, explicit choice of the pair and empty-root
convention express the principal action using the pinned vectors over the
field itself. The characteristic bound is the one used for complete
reducibility on p. 9.
