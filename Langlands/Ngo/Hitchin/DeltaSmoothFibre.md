# δ vanishes where the cameral curve is smooth

B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), Corollaire 4.9.4 (printed p. 70) and Lemme 5.6.4 (printed p. 101);
source `ngo-2010-fundamental-lemma-published`. Formula 4.9.4 expresses
\(\delta_a\) as the dimension of
\((\mathfrak t\otimes H^0(\tilde X_a,\xi_*\mathcal O_{\tilde X_a^\flat}/
\mathcal O_{\tilde X_a}))^W\), where \(\xi\) is the normalization of the
cameral curve \(\tilde X_a\). Ngô's proof of Lemme 5.6.4 ("C'est immédiat à
partir de 4.9.4") uses the case where \(\tilde X_a\) is smooth. Then \(\xi\) is
an isomorphism, the quotient vanishes, and \(\delta_a=0\).

This file states that case for the Library's invariant
`Langlands.Ngo.Hitchin.cameralDelta` (module `Langlands.Ngo.Hitchin.Delta`) and
does not prove it.

## Statement

`CameralDeltaVanishesAtSmoothFibreStatement`: let \(B\) be a scheme and \(X\)
a scheme over \(B\) with smooth structure morphism. Let \(A\) be a scheme over
\(B\), \(\pi:T\to C\) a morphism of schemes over \(X\), `rs` an open of \(C\),
`Wₛ` a group scheme over \(X\) acting on \(T\) by \(\rho\) with \(\pi\)
invariant, and `a : Parameter X C A`. Let \(W\), \(D\) be groups with
\(\varphi:D\to\operatorname{MulAut}W\), \(P\) a scheme over \(X\) with étale
structure morphism and deck sections `F : DeckSections P Wₛ φ`, and \(L\) an
abelian group with an action \(\kappa\) of \(W\rtimes_\varphi D\). Let
\(\Omega\) be an algebraically closed field and
\(b:\operatorname{Spec}\Omega\to\) `(regularBase X rs a).left` a geometric
point of the generically regular open. Suppose the fibre of the cameral curve
over \(b\) is smooth over \(\operatorname{Spec}\Omega\), that is, the second
projection of the pullback of
`(cameralCover X π (regularParameter X rs a)).hom ≫ projection X (regularBase X rs a)`
along \(b\) is smooth. Then `cameralDelta X rs a ρ π hπ P F κ Ω b = 0`.

## Mathematical background

`cameralDelta` evaluates `fibrewiseNormalizationDefect` on the split cameral
curve, the fibre product of the cameral curve with the pullback of \(P\). Its
fibre over \(b\) is étale over the fibre of the cameral curve, so it is smooth
over \(\Omega\), hence normal. Its identity morphism is therefore a
normalization in the sense of `IsCurveNormalization`, and the action of
\(W\rtimes_\varphi D\) lifts to itself. The quotient
\(\xi_*\mathcal O/\mathcal O\) of the identity is zero, so this normalization
has defect \(0\), and `fibrewiseNormalizationDefect`, the least defect over all
normalizations with lifted actions, is \(0\).

## Comparison with the source

- No finiteness of the groups, of \(\pi\) or of \(L\), and no hypothesis on the
  characteristic, is needed. Ngô's hypothesis \(\deg D>2g\) in 5.6.4 serves
  only to produce points with smooth cameral curve (§4.7); that input is not
  part of this statement.
- The hypothesis is smoothness of the cameral curve itself. The invariant is
  computed on the split cameral curve, which is étale over it because \(P\) is
  étale over \(X\).
