# Positivity of the actual Iwasawa heights in the centralizer descent

Sources:

- J. Arthur, *The characters of discrete series as orbital integrals*,
  Invent. Math. 32 (1976), 205–261, Lemma 3.6, p. 221: for \(x\in G\), the
  set \(\{-H_P(x) : P\in\mathcal P(A)\}\) is a positive \(A\)-orthogonal set.
- J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
  Ann. 343 (2009), §2.1, p. 120 (the positive definite quadratic form on
  \(\mathfrak a_{\tilde M}\) is the restriction of a form on
  \(\mathfrak a_0=X_*(T)\otimes\mathbb R\) invariant under \(\theta\) and
  \(\mathrm{Norm}_G(T)\)), and §4.3, pp. 143–144 (the form is extended to
  \(\mathfrak a_R\) "vérifiant les mêmes propriétés", and the weights
  \(v_{\tilde M}(x)\) and \(v^{Q_L}_R(x)\) of the lemma of p. 143 are
  Arthur's weights of the families \(\{-H_{\tilde P}(x)\}\) and
  \(\{-H_Q(x)\}\)).

The setting is that of `Langlands.Endoscopy.Weighted.CentralizerArrangement`:
a twisted hyperspecial Levi model `T`, a point `P` of finite order prime to
\(p\) with connected centralizer \(D\), a model `C` of \(D\) in good position,
a Levi subgroup `L` of \(D\) (written \(R\) in the source), and an arrangement
`A : CentralizerArrangement L`, which realizes the relative roots `A.R'` of a
split torus of \(G\) and `A.R` of a split torus of \(D\) in one Euclidean
space `A.E`, with the Levi spaces
\(\mathfrak b=\mathfrak a_{\tilde M}\) = `A.Rr'.subtorusSpace A.V'.f` and
\(\mathfrak a=\mathfrak a_R\) = `A.Rr.subtorusSpace A.V.f`.

## The statement

`CentralizerPositivityStatement` says: for all such data, every twisted unit
`UD` of \(D\) and every
`CH : CentralizerHeightData B U M A.R' 𝔟 (TwistedSpace.ofAut (MulEquiv.refl _)) UD L.R A.R 𝔞`
with `CH.IsActual L A.Rr' A.V' A.Rr A.V`,

- for every `g : rationalPoints G`,
  `IsPositiveOrthogonalSet A.R' 𝔟 (-CH.twisted.height g)`, and
- for every `x : rationalPoints P.D`,
  `IsPositiveOrthogonalSet A.R 𝔞 (-CH.centralizer.height x)`.

`IsPositiveOrthogonalSet R a Y` (in
`Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitStatement`) asks that
\(Y_S-Y_{S'}=r\,v\) with \(r\ge 0\) whenever the chambers \(S,S'\) of \(a\)
are adjacent along the restricted simple root \(v\) of \(S\). So the statement
is Arthur's lemma for the heights \(H_{\tilde P}(g)\in\mathfrak a_{\tilde M}\)
of \(G(F)\) relative to the parabolic subgroups \(\tilde P\in\mathcal
P(\tilde M)\), and for the heights \(H_Q(x)\in\mathfrak a_R\) of \(D(F)\)
relative to \(Q\in\mathcal P^D(R)\), the facts that make the weights of the
lemma of p. 143 Arthur's volumes of convex hulls.

`CH.IsActual` (in `Langlands.Endoscopy.Weighted.CentralizerRealization`) fixes
everything the heights depend on: the hyperspecial subgroup is that of the
model `T.ambient` on \(G\) and of `C.model` on \(D\); the Levi subgroups are
\(M\) with \(\theta=\mathrm{Ad}(\delta)\) and \(R\) with the identity; the
pairings of characters with \(\mathfrak b\) and \(\mathfrak a\) are those of
the tori \(A_{\tilde M}\) and \(A_R\) (`RealizesPairing`); and the subgroup
attached to the chamber of a regular cocharacter \(\nu\) is the group of
rational points of the dynamic unipotent subgroup \(U(\nu)\)
(`RealizesUnipotent`). The arrangement supplies the invariance of the inner
product: its fields `reflections'` and `reflections`
(`RootRealization.RealizesReflections`) say that the orthogonal reflection in
every realized root is the action on cocharacters of a rational point of the
normalizer of the torus, which is the invariance under the relative Weyl group
asked for on p. 120.

This file states the positivity and does not prove it.

## Mathematical origin

Arthur's proof (Lemma 3.6) for adjacent \(P,P'\) whose chambers share the
wall defined by \(\gamma\in\Delta_P\): write \(x=m\,a\,n'\,k\) with
\(n'\in N_{P'}\) and \(k\in K\), so that
\(-H_P(x)+H_{P'}(x)=-H_P(n')\). Let \(P^*=M^*N^*\supset P,P'\) be the
parabolic subgroup attached to the wall; then \(P_*=P\cap M^*\) and
\(P'\cap M^*\) are opposite parabolic subgroups of \(M^*\) with Levi
component \(M\). Writing \(n'=n^*n_*\) with \(n^*\in N^*\) and
\(n_*\in N_{P'}\cap M^*\), one gets \(-H_P(n')=-H_{P_*}(n_*)\). This vector
lies in the line of \(\mathfrak a_M\) killed by the characters of \(M^*\), and
the inequality \(\langle\varpi,H_{P_*}(n_*)\rangle\le 0\) for the
\(P_*\)-dominant weights \(\varpi\) (a lemma of Harish-Chandra in Arthur's
real setting) makes it a nonnegative multiple of \(\gamma\). Arthur works over
\(\mathbb R\). Over a \(p\)-adic field the same argument applies to a
hyperspecial subgroup in good position: the Iwasawa decomposition holds for
the parabolic subgroups of the Levi subgroups involved, and the rank-one
inequality follows from a \(K\)-invariant norm on a representation of highest
weight \(\varpi\). In \(\mathrm{SL}_2\), for
\(\bar n=\begin{pmatrix}1&0\\y&1\end{pmatrix}\) with \(|y|>1\), one has
\(\bar n=\mathrm{diag}(y^{-1},y)\,n\,k\) with \(n\) upper unipotent and
\(k\in\mathrm{SL}_2(\mathfrak o)\), so \(-H_B(\bar n)=\log|y|\cdot\alpha^\vee\)
with \(\log|y|>0\).

For the twisted heights the same argument runs with the torus
\(A_{\tilde M}\) in place of \(A_M\): the chambers of \(\mathfrak a_{\tilde M}\)
are those of the parabolic subgroups \(\tilde P\in\mathcal P(\tilde M)\), the
height \(H_{\tilde P}(g)\) is read off from the \(\theta\)-fixed characters of
\(M\), and \(M^*\) is the centralizer of the wall in \(A_{\tilde M}\). On the
side of \(D\) the argument is the untwisted one for the Levi subgroup \(R\)
and the model of \(D\) in good position.

In the Euclidean form of the Library the vector \(v\) of the wall is the
vector of \(E\) representing the restricted root, through the inner product
of \(E\). Arthur's conclusion concerns the coroot \(\gamma^\vee\), so the
inner product must identify coroots with multiples of roots; this is what the
invariance under the Weyl group gives. Without it the statement fails. Take
\(G=\mathrm{GL}_2\) with its diagonal torus as \(M=A_0\), so that
\(\mathfrak a=\mathfrak a_0=\mathbb R^2\), and give \(\mathbb R^2\) the form
\(\langle u,u'\rangle=u_1u_1'+2u_2u_2'\), which is not invariant under the
transposition. The root \(\alpha=e_1^*-e_2^*\) is represented by
\(v=(1,-\tfrac12)\), while for \(x=\bar n\) as above the difference
\(-H_B(\bar n)+H_{\bar B}(\bar n)=\log|y|\,(1,-1)\) is not a multiple of
\(v\).

The roots of the auxiliary set `pad` of a `RootRealization` lie in the
orthogonal complement of the realized subspace. They restrict to \(0\) on
\(\mathfrak b\) and \(\mathfrak a\), so they bound no chamber and play no part
in the statement; `RealizesReflections` concerns only the realized roots.

## Consequences proved here

- `exists_actual_descentWeight_of_positivity`: from
  `CentralizerPositivityStatement`, `CentralizerArrangementStatement`,
  `CentralizerHeightStatement`, `WeightHullStatement` and
  `WeightProjectionStatement`, for every Levi `L` and twisted unit `UD` of
  \(D\) with hyperspecial subgroup `C.model.integralPoints` and origin \(1\),
  there are an arrangement `A`, an offset `ξ` with
  `IsTransverseOffset A.R 𝔟 𝔞 ξ` and actual heights `CH` with
  `twistedWeight A.R' 𝔟 (CH.twisted.height (CH.j x)) = descentWeight A.R 𝔟 (centralSpace A.R') 𝔞 ξ (CH.centralizer.height x)`
  for every \(x\in D(F)\). This is
  `exists_actual_descentWeight` of `CentralizerArrangement` with its two
  positivity premises discharged.
- `CentralizerArrangement.twistedWeight_eq_sum_leviWeight_of_positivity`:
  from `CentralizerPositivityStatement` and the hypotheses of
  `CentralizerArrangement.twistedWeight_eq_sum_leviWeight`, the formula
  \(v_{\tilde M}(x)=\sum_{L'}d^{\tilde G}_R(\tilde M,L')\,
  v^{L_{Q_{L'}}}_R(l_{L'})\) of p. 143 holds at every \(x\in D(F)\) and every
  decomposition \(x=l_{L'}u_{L'}k_{L'}\) along the faces, without the
  positivity premises.

Both proofs apply the statement to the given actual heights and pass its two
conclusions to the theorem with positivity premises.
