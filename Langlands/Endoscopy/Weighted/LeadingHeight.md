# Heights on a centralizer and on the ambient group

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9,
pp. 1806–1808, decomposes the weight of a point \(\tilde\psi(g')\nu_F x\)
of \(G_d\), where \(g'\) lies in the group \(G'_{d'}\) and
\(\tilde\psi=\tilde\psi_{F,d'}:G'_{d'}\to G_d\) is defined over \(F\)
(Lemma 6.6). For each parabolic \(Q\in\mathcal F(M)\) with Levi component
\(L\), and the parabolic \(Q'\) of \(G'\) with Levi component \(L'\)
attached to it in §6.8, the vector
\[
  H_{Q_d}(\tilde\psi(g')\nu_F x)-\psi\bigl(H'_{Q'_{d'}}(g')\bigr)_L\in\mathfrak a_L
\]
appears in the argument of the function \(u^G_Q\) (p. 1807). For
\(g'=r'u'g''\) with \(r'\) in the Levi component of a parabolic
\(S'\subset Q'\) and \(u'\) in its unipotent radical, the proof shows that
this vector equals the same expression at \(g''\) (p. 1808). The argument
uses Waldspurger's (16):
\(\psi(H'_{L'_{d'}}(l'))_L=H_{L_d}(\tilde\psi(l'))\) for
\(l'\in L'_{d'}\).

## Coordinates

Heights are those of `LocalParabolic` in
`Langlands.Endoscopy.Weighted.LocalVertices`. Take an integral model \(B\)
of \(G\) and a rational parabolic \(P\) with Levi component \(L\) such that
\(G(F)=P(F)B(\mathcal O)\). Then `LocalParabolic.height g` is the
valuation height (`valuationHeight`) of the Levi component of a
factorization \(g=pk\). It lies in
\(\mathfrak a_L=\operatorname{Hom}(X^*(L)_F,\mathbb R)\), in valuation
units.

In these coordinates Waldspurger's projection
\(H'\mapsto\psi(H')_L\) from \(\mathfrak a_{L'}\) to \(\mathfrak a_L\) is
precomposition with the restriction of rational characters along
\(L'\to L\) (`characterRestrict`). Indeed, the scalar product is
invariant, so the orthogonal projection onto \(\mathfrak a_L\) preserves
the pairing with \(X^*(L)_F\). Hence
\(\langle\chi,\psi(H')_L\rangle=\langle\chi\circ\tilde\psi,H'\rangle\).

## Declarations

- `valuationHeight_map`: for a homomorphism \(f:L'\to L\) and
  \(l'\in L'(F)\), the valuation height of \(f(l')\) is that of \(l'\)
  composed with the restriction of characters along \(f\). This is (16) in
  these coordinates. Waldspurger reduces (16) to the derived group and the
  centre of \(L'\). Here it is the naturality of valuations of character
  values, `rationalCharacterValuation_characterRestrict`, and the file
  proves it.
- `ParabolicPair B B' ψ j j'` bundles the following data. `Q` is a
  `LocalParabolic` of \(G\) for the model \(B\) and the Levi
  \(j:L\to G\). `Q'` is a `LocalParabolic` of \(G'\) for the model \(B'\)
  and the Levi \(j':L'\to G'\). The homomorphisms `levi : L' ⟶ L` and
  `parabolic : Q'.P ⟶ Q.P` are compatible with the Levi inclusions
  (`map_levi`) and with \(\psi:G'\to G\) (`map_parabolic`).
- `ParabolicPair.heightDifference g' h` is
  \(H_Q(\psi(g')h)-H_{Q'}(g')\circ\operatorname{res}\), where
  \(\operatorname{res}\) restricts rational characters along `levi`. For
  \(h=\nu_Fx\) this is the vector displayed above.
- `HeightDifferenceInvariantStatement`: if \(G'\) is connected reductive,
  then `heightDifference (q' * g') h = heightDifference g' h` for every
  \(q'\) in the image of \(Q'(F)\). In §6.9, \(r'u'\) lies in
  \(S'(F)\subset Q'(F)\). The statement therefore gives the passage of
  p. 1808, where the contributions of \(r'\) and \(u'\) to both heights
  cancel.

The expected proof uses the Iwasawa factorizations. For \(q'=p'(b)\) one
has \(\psi(q')=p(\phi(b))\), so the two heights change by the valuation
heights of \(\operatorname{retract}(\phi(b))\) and
\(\operatorname{levi}(\operatorname{retract}'(b))\). The two homomorphisms
\(Q'\to L\) agree on \(L'\). Rational characters of a parabolic are
trivial on its unipotent radical, so the two valuation heights agree.

This file states the invariance and does not prove it.
