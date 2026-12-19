# The geometric twist formula from equivariant localization

`Langlands.Ngo.Counting.localization` proves
`Langlands.Ngo.Counting.LocalizationStatement`. Let \(D\) be graded
compact support data over the finite field \(k\) that agrees with
\(H^i_c(-_{\bar k},\overline{\mathbf Q}_\ell)\) on separated schemes and
has equivariant localization sequences. Let \(G\) be a commutative group
scheme of finite type over \(k\) acting on \(X\). Write \(T_p\) for
translation by \(p\in G(\bar k)\) on \(X_{\bar k}\), \(T_p^*\) for
`D.translation G a i p` and \(F\) for `D.F X i`. The theorem gives a
representation \(\rho\) of the component group with
\(\rho(c(p))=T_p^*\) and \(F\rho(c(p))=\rho(c(\sigma p))F\). It also gives,
for \(n>0\), finiteness of the twisted fixed-point set and
\[
  \#\{x\in X(\bar k)\mid p\cdot\sigma^n(x)=x\}
  =\sum_i(-1)^i\operatorname{Tr}(T_{p^{-1}}^*F^n\mid D^i(X)).
\]
The route is the one described in the page of `Localization`, following
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.6 and the
discussion after §8.1.13.

## Reduction to a smooth group

`GaloisPoint.smoothReduction` (module
`Langlands.GroupScheme.FiniteFieldTorsorPoint.SmoothReductionProof`)
applies because finite fields are perfect. It gives a smooth commutative
group scheme \(H\) of finite type with a homomorphism \(j:H\to G\). The
map \(j\) is bijective on \(\bar k\)-points and induces an isomorphism
\(e\) of component groups compatible with the projections. Since \(G\) is
quasi-compact, so is \(H\). The proof works with the restricted action
`a.restrict j` of \(H\) on \(X\) and transfers the result to \(G\) at the
end.

## The induction property

`Good D H X b` says two things for an action \(b\) of \(H\) on \(X\):

1. \(T_p^*=1\) in every degree whenever \(p\) lies in the neutral
   component, that is, `componentProjection k H p = 1`;
2. the twist formula above holds for all \(p\) and all \(n>0\),
   together with finiteness of the twisted fixed-point set.

`equivariantInduction` (module
`Langlands.Ngo.Counting.EquivariantInductionProof`) proves `Good` for
every action of the smooth group \(H\) on a quasi-compact scheme locally
of finite type. It needs the separated case and the step below.

## Separated schemes

`good_of_separated` uses `AgreesOnSeparated`: in each degree a linear
isomorphism \(D^i(X)\cong H^i_c(X_{\bar k})\) carries \(F\) to
`compactFrobenius` and every pullback `D.pull X t i` to `compactMap`.
`compactTranslationAction` gives \(\rho\) on compactly supported
cohomology with \(\rho(c(p))\) equal to `compactTranslation`. A neutral
point therefore acts trivially there, and the isomorphism transports
this to \(D^i(X)\). For the count, `degreeGeometric` gives the twist
formula for compactly supported cohomology. The lemmas `intertwine_mul`
and `intertwine_pow` transport the operator \(T_{p^{-1}}^*F^n\), and
`trace_eq_of_intertwine` (from `LinearMap.trace_conj'`) shows that the
traces agree degree by degree.

## The localization step

`good_step` treats a separated open \(U\subset X\) with reduced closed
complement \(Z\), with compatible actions. `HasLocalization` gives the
long exact sequence
\(\cdots\to D^n(U)\to D^n(X)\to D^n(Z)\to D^{n+1}(U)\to\cdots\), which
commutes with \(F\) and with pullbacks along compatible geometric
automorphisms. `relativeTranslation_equivariant` shows that base change
of the inclusions intertwines the translations, by the adjunction
`Over.mapPullbackAdj` and `relativeTranslation_apply`. So for each \(p\)
the translations \(T_p^*\) on \(U\), \(X\) and \(Z\) respect the sequence
(`geometricTranslation_equivariant`).

Neutral points: let \(p\) be neutral. Then \(T_p^*=1\) on \(D^n(U)\) and
\(D^n(Z)\). By exactness at \(D^n(X)\), \(T=T_p^*\) on \(D^n(X)\) satisfies
\((T-1)^2=0\) (`sub_one_mul_sub_one_eq_zero`). By `neutralPoint`, a
neutral geometric point has finite order \(r>0\). Since \(p\mapsto T_p^*\)
is a homomorphism (`translationHom`, from `relativeTranslation_one`,
`relativeTranslation_comp`, `pull_refl`, `pull_trans` and commutativity
of \(H\)), \(T^r=1\). Over the field `PadicAlgCl ℓ` of characteristic
zero, a unipotent endomorphism of finite order is the identity
(`eq_one_of_sub_one_sq`): \(T^r=1+rN\) with \(N=T-1\), so \(N=0\).

The count: the induction step supplies a bijection between the twisted
fixed points of \(X\) and the disjoint union of those of \(U\) and
\(Z\), so the cardinalities add (`Nat.card_sum`). The operators
\(T_{p^{-1}}^*F^n\) respect the sequence, because respecting it is
preserved by products and powers (`respects_mul`, `respects_pow`). All
three graded pieces are finite dimensional and vanish outside a finite
set of degrees (`D.finite`, `D.bounded`), so
`LinearMap.finsum_negOnePow_smul_trace_eq_add_of_exact` shows that the
alternating trace sum on \(X\) is the sum of those on \(U\) and \(Z\).

## Transfer to \(G\) and Frobenius

For \(p\in H(\bar k)\), `geometricTranslation_restrict` identifies
translation by \(p\) for the restricted action with translation by
\(j(p)\) for \(a\). Hence `translation_restrict` gives
\(T_p^*=T_{j(p)}^*\), and `twistRestrict` identifies the twisted
fixed-point sets.

- Representation: let \(q\in G(\bar k)\) be neutral. Write \(q=j(p)\).
  Then \(e(c_H(p))=c_G(q)=1\), so \(p\) is neutral in \(H\) and
  \(T_q^*=T_p^*=1\). Thus the range of `neutralInclusion` lies in the
  kernel of `translationHom D G a i`. `QuotientGroup.lift` gives \(\rho\)
  with \(\rho(c(q))=T_q^*\).
- Frobenius: `geometricTranslation_frobenius` shows that the model
  Frobenius \(\Phi\) of \(X_{\bar k}\) satisfies
  \(\Phi\circ T_q=T_{\sigma q}\circ\Phi\). The field `conjugate` of the
  compact support data then gives \(F\,T_q^*=T_{\sigma q}^*\,F\)
  (`translation_frobenius`). The auxiliary lemmas `frobenius_point` and
  `frobenius_translation` repeat the private lemmas of the same names
  in `CompactTranslationProof`.
- Count: write \(q=j(p)\). Since \(j\) preserves inverses,
  \(j(p^{-1})=q^{-1}\). The twist formula for \(H\) at \(p\) becomes the
  formula for \(G\) at \(q\).
