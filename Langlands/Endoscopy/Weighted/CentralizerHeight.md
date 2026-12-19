# Iwasawa heights of a twisted Levi and of a centralizer

This file carries the comparison of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §4.3, pp. 142–144, and the face identity
used at the end of §4.4, from Euclidean height families to heights of
rational points. Heights are those of `TwistedHeightData`. For each
chamber \(P\), a point \(g=u\,m\,k\) with \(u\in N_P\), \(m\) in the Levi
and \(k\) in the hyperspecial level has height
\(H_P(g)=\)`leviHeight m`.

## Twisted heights under centralizer heights

`CentralizerHeightData B U M R' b BD UD MD R a` bundles the following
data.

- `twisted`: heights on the twisted group \(G\) with Levi \(M\), roots
  `R'` and space `b` (\(\mathfrak a_{\tilde M}\)).
- `centralizer`: heights on the connected centralizer \(D=G_\eta\) with
  Levi `MD` (Waldspurger's \(R\)), roots `R` and space `a`
  (\(\mathfrak a_R\)). For an untwisted group the twisted space can be
  `TwistedSpace.ofAut (MulEquiv.refl _)`.
- `j : D(F) → G(F)` and `leviMap : MD(F) → M(F)`, compatible with the Levi
  embeddings (`embed`). The field `level` says that `j` maps the level of
  \(D\) into that of \(G\) (\(K_D=K\cap D(F)\) in §4.3).
- `project`: the height of the image in \(M\) of a point `r` of `MD` is
  the orthogonal projection to `b` of its height in `a`. This is
  "\(H_{\tilde M}(m)\) est la projection orthogonale de \(H_R(r)\) sur
  \(\mathfrak a_{\tilde M}\)" on p. 144.
- `split`: let `h` be a regular point of `b`, \(\tilde P\) its chamber,
  and `S` a chamber of `a` with \(S\subset P_\eta\), that is, containing
  the roots of `R` positive at `h`. Then every \(u\in N_S\) is
  \(u_1u_2\), where \(u_2\) lies in the unipotent radical of
  \(\tilde P\) and \(u_1\) lies in the Levi \(M\) with height zero. This
  is the decomposition \(u=u_1u_2\), \(u_1\in U_S(F)\cap M(F)\),
  \(u_2\in U_P(F)\) of p. 144.

`CentralizerHeightData.heightsUnder` proves Waldspurger's identity
\(H_{\tilde P}(x)=\operatorname{pr}H_S(x)\) for every \(x\in D(F)\), in
the form `HeightsUnder` of `Langlands.Endoscopy.Weighted.CentralizerWeight`.
The proof writes \(x=u\,r\,k\), moves \(r\) to the left of \(u\), and
splits the conjugate of \(u\). The `TwistedHeightData` lemma `height_eq`
then evaluates both sides.

`CentralizerHeightData.twistedWeight_eq_projectedWeight` combines this
with `twistedWeight_eq_projectedWeight_of_heightsUnder`. At a point
\(x\in D(F)\), the twisted weight of \(j(x)\) is the volume, in the
relative space of `b`, of the hull of the projected negative centralizer
heights of \(x\). Its hypotheses are `WeightHullStatement`, which this
file does not prove, and the positivity of both negative height
families.

## The face identity on \(l\,u\,k\)

`LeviFaceHeightData HD Q BL UL` bundles the following data for a face
`Q` of `a` with Levi component \(L\supset R\).

- `levi`: heights on \(L\) with the same Levi `MD`, roots
  `leviRoots R Q` and space `a`.
- `j : L(F) → D(F)`, compatible with the levels and the Levi
  embeddings. The Levi heights agree (`leviHeight_eq`).
- A subgroup `N` of \(D(F)\), the unipotent radical \(N_Q\), normalized by
  \(L(F)\). The unipotent radical of a chamber \(S_L\) of \(L\) times
  \(N_Q\) lies in the unipotent radical of the chamber \(Q\cup S_L\) of
  \(D\).

`LeviFaceHeightData.height_face` proves
\(H_{Q\cup S_L}(l\,u\,k)=H^L_{S_L}(l)\) for \(l\in L(F)\), \(u\in N_Q\)
and \(k\) in the level of \(D\). `faceWeight_eq_leviWeight` turns this,
via `faceWeight_eq_twistedWeight`, into the equality of the weight
\(v^{Q}_R(l\,u\,k)\) and the Levi weight \(v^L_R(l)\). The left side is
the projected weight, in \(a\cap\mathfrak a_L^\perp\), of the negative
heights on the chambers containing `Q`. The right side is the
`twistedWeight` of the Levi heights of \(l\). The equality is used at the
end of §4.4 (p. 147) and assumes `WeightHullStatement` and positivity of
the negative heights of \(l\,u\,k\).

## Auxiliary lemmas

`twistedWeight_congr` and `isPositiveOrthogonalSet_congr` say that the
twisted weight and positivity depend only on the values of a height
family at the chambers.
