# Point closures and the dimension of a family with pure fibres

`Langlands.AlgebraicGeometry.SchemeFiberGeometry.pureFiberDimensionFormula`
proves both parts of `PureFiberDimensionFormulaStatement`. Let
\(X \xrightarrow{f} S \xrightarrow{p} \operatorname{Spec} k\) be locally of
finite type, with \(k\) a field.

## The closure of a point

For \(x \in X\), write \(s=f(x)\) and let \(\tilde x\) be `f.asFiber x`
in \(X_s=X\times_S\operatorname{Spec}\kappa(s)\).
`pointClosureFiberDimension` proves
\[
 \dim \overline{\{x\}}^{\,X}
 = \dim \overline{\{s\}}^{\,S}
 + \dim \overline{\{\tilde x\}}^{\,X_s}.
\]

Naturality of evaluation on global sections identifies the map
\(k\to\kappa(x)\) induced by \(p\circ f\) with the composite through
\(\kappa(s)\). This gives the scalar tower for `trdeg_add_eq`.
The composite \(p\circ f\) and the base change
\(X_s\to\operatorname{Spec}\kappa(s)\) are locally of finite type, so
`topologicalKrullDim_closure_singleton_eq_trdeg` applies to all three
closures. By `Scheme.Hom.trdeg_residueField_fiber`, the fibre term is
the transcendence degree of \(\kappa(x)\) over \(\kappa(s)\).
Additivity in the tower now gives the formula, since `Cardinal.toENat`
and the inclusion into `WithBot ℕ∞` preserve sums.

## The dimension of the total space

`pureFiberTotalDimension` assumes in addition that \(p\) and \(f\) are
quasi-compact, \(f\) is surjective, and every irreducible component of
every \(X_s\) has dimension \(d\). It gives \(\dim X=\dim S+d\).

For the upper bound, take the generic point of each irreducible component
of \(X\). Its image has closure of dimension at most \(\dim S\).
Its fibre point has closure of dimension at most \(\dim X_s\), which is
at most \(d\) by purity. The point formula bounds the dimension of each
component by \(\dim S+d\). Taking the supremum gives the bound on \(X\).
Both uses of the supremum over components follow from
`topologicalKrullDim_eq_iSup_irreducibleComponents`.

For the reverse inequality, if \(S\) is empty then \(\dim S+d=\bot\).
Otherwise \(S\) is Noetherian because it is of finite type over \(k\).
Its finitely many components include one of dimension \(\dim S\).
Let \(s\) be its generic point. Surjectivity gives a point of \(X_s\),
so we can choose a component of \(X_s\) and its generic point \(z\).
Let \(x\) be the image of \(z\) in \(X\). We have \(f(x)=s\), and
`mem_genericPoints_asFiber_fiberι` shows that `f.asFiber x` is still
generic in a component of the fibre indexed by \(f(x)\). Its closure
therefore has dimension \(d\) by purity. The point formula gives
\(\dim \overline{\{x\}}^{\,X}=\dim S+d\), which is at most \(\dim X\).

The global identity is the dimension calculation used in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, proof of Theorem 7.3.1,
p. 115 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
Surjectivity supplies the nonemptiness needed here because
`HasPureDimensionFibers` alone allows empty fibres.
