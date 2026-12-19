# Actual Levi faces of the centralizer and the face identity

This file supplies the step of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, Math. Ann. 343 (2009), §4.4, pp. 146–147, that follows the
weight descent of §4.3. After the descent, the weighted orbital integral is
a sum over the Levi spaces \(L\) of \(\mathfrak a_R\) of
\(d^{\tilde G}_R(\tilde M,L)\) times an integral of \(v^{Q_L}_R(x)\). The
variable is written \(x=luk\) with \(l\in L(F)\), \(u\in U_{Q_L}(F)\) and
\(k\in K_\eta\), and Waldspurger uses \(v^{Q_L}_R(luk)=v^L_R(l)\). This
file states the existence of the height data on the Levi subgroups that this
needs (`LeviFaceHeightStatement`) and does not prove it. It proves that the
statement gives the identity for those heights (`leviWeight_eq_of_faceLevi`).

The setting is that of `Langlands.Endoscopy.Weighted.CentralizerRealization`:
a `CentralizerPoint` `P` with connected centralizer \(D\), a
`CentralizerModel` `C` with the model of \(K_\eta\), a `CentralizerLevi`
`L` with the Levi subgroup \(R\) of \(D\), a root realization `Rr` of roots
`R` of a torus of \(D\), and the central torus `V` (\(A_R\)) of \(R\),
whose cocharacters span \(\mathfrak a_R\) (`Rr.subtorusSpace V.f`).

## The Levi subgroup of a face

In `Langlands.LinearAlgebra.GMFamilies` a face of the chambers of `R` in
\(\mathfrak a_R\) is a set `posSet R h` of the roots positive on a vector
\(h\) of \(\mathfrak a_R\) (`faces`). Its Levi roots `leviRoots R Q` are the
roots vanishing on \(h\). For a cocharacter \(\nu\) of \(A_R\) the
parabolic subgroup of \(D\) defined by \(\nu\) has the Levi component
\(Z_D(\nu)\) and the unipotent radical \(U_D(\nu)\); their roots are the
roots zero, respectively positive, on \(\nu\).

`FaceLevi Rr V Q` is the Levi subgroup \(L_Q\) of \(D\) at a face \(Q\):

- `ν`, `face`: a cocharacter \(\nu\) of \(A_R\) whose vector \(h\) has
  `posSet R h = Q`;
- `group`, `affine`, `incl`, `represents`: an affine group scheme with a
  morphism to \(D\) that represents the centralizer
  `Dynamic.centralizer` of \(\nu\) in \(D\);
- `rL`, `inLevi`: the inclusion \(R\subset L_Q\), compatible with the maps
  to \(D\). It exists because \(R\) centralizes \(A_R\).

`FaceLevi.mem_faces` proves that \(Q\) is a face of the chambers of `R` in
\(\mathfrak a_R\), since the vector of \(\nu\) lies in \(\mathfrak a_R\).

## Actual heights on the Levi subgroup

`LeviFaceHeightData.IsActual FLv FL` says that height data `FL` for the face
\(Q\) (`LeviFaceHeightData` from
`Langlands.Endoscopy.Weighted.CentralizerHeight`) are built on the actual
groups:

- the map `j` is the inclusion \(L_Q(F)\to D(F)\);
- `N` is the group of rational points of `Dynamic.unipotent` of \(\nu\),
  that is, \(U_Q(F)\);
- on \(L_Q\), the Levi embedding is the inclusion \(R(F)\to L_Q(F)\), the
  automorphism is the identity, the pairing is realized by \(A_R\) as in
  `RealizesPairing`, and at the chamber of `leviRoots R Q` that contains the
  vector of a regular cocharacter \(\nu'\) of \(A_R\), the subgroup `N` is
  the rational points of the unipotent subgroup of \(\nu'\) in \(L_Q\).

`LeviFaceHeightStatement` says that such data exist. Its hypotheses are the
data above, a twisted unit `UD` of the untwisted space of \(D(F)\) with
compact subgroup \(K_\eta\) and origin \(1\), height data `HD` on \(D\)
that are actual on the side of \(D\) (the model of \(K_\eta\), the embedding
of \(R(F)\), the identity automorphism, and pairing and unipotent subgroups
realized by \(A_R\), as in `CentralizerHeightData.IsActual`), a
`FaceLevi` at \(Q\), and a twisted unit `UL` of \(L_Q(F)\) with compact
subgroup \(K_\eta\cap L_Q(F)\) and origin \(1\). Mathematically the
statement rests on the good position of \(K_\eta\) used on p. 146: since
\(K_\eta\) fixes a hyperspecial point in the apartment of the split part of
\(T^*\subset R\subset L_Q\), the group \(K_\eta\cap L_Q(F)\) is
hyperspecial in \(L_Q(F)\) and the Iwasawa decompositions hold.

## The face identity

`leviWeight_eq_of_faceLevi` takes `LeviFaceHeightStatement`, the data and
hypotheses above, and that `R` is a root set. It gives actual height data
`FL` on \(L_Q\) such that for \(l\in L_Q(F)\), \(u\in U_Q(F)\) and
\(k\in K_\eta\), the weight of the heights of \(luk\) on the chambers
\(Q\cup S\) containing \(Q\), which is \(v^Q_R(luk)\), equals the weight
of the heights of \(l\) in \(L_Q\), which is \(v^{L_Q}_R(l)\).

The left side is the summand of `descentWeight` at a Levi space \(L\) with
\(Q=Q_L\), and `faceSpace_descentSection` in
`Langlands.Endoscopy.Weighted.CentralizerDescent` shows that \(Q_L\) is a
face whenever \(d^{\tilde G}_R(\tilde M,L)\neq0\). Together with
`twistedWeight_eq_descentWeight_of_centralizerHeight` this gives the
weight formula that §4.4 integrates term by term.

The proof takes `FL` from the statement. It then applies
`twistedWeight_congr` with `LeviFaceHeightData.height_face`, which identifies
the heights of \(luk\) at \(Q\cup S\) with the Levi heights of \(l\) at
\(S\).
