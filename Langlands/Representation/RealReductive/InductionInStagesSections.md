# The sections of induction in stages

Let \(P = M_P A_P N_P\) be a parabolic pair of \(G\), let \(Q = M_Q A_Q N_Q\) be a
parabolic pair of the zero Levi \(M_P\), and let \(P' = \)`P.refinement Q`, whose
Langlands decomposition is \(M' = M_Q\), \(A' = A_Q A_P\), \(N' = N_Q N_P\)
(`ParabolicRefinementLevi`, `ParabolicRefinementNilradical`). Induction in stages (Knapp, *Representation
Theory of Semisimple Groups*, 1986, §VII.2, (7.5), printed p. 171) identifies
\[
  \operatorname{Ind}_{P'}(\sigma' \otimes e^{\nu'}) \cong
  \operatorname{Ind}_P\bigl(\operatorname{Ind}_Q(\sigma \otimes e^{\nu_Q}) \otimes e^{\nu_P}\bigr).
\]
The inducing data are \(\sigma' = \)`refinementCoefficient σ` (the representation
\(\sigma\) on \(M' = M_Q\), through `refinementZeroLeviEquiv`) and
\(\nu' = \)`parabolicRefinementParameter νQ νP`, with
\(\nu'(X + Y) = \nu_Q(X) + \nu_P(Y)\). The Hilbert-space isomorphism is
`refinementEquivalence` of `ParabolicRefinementEquivalence`. This file supplies the
map on smooth vectors: it shows that the curried section of a smooth vector is
again smooth for the iterated induction.

All covers are the identity covers, and subgroups of \(M_P\) are seen in \(G\)
through the inclusion.

## Identity-cover facts

- `coe_zeroLevi_coverOneParameter_id`: the one-parameter subgroups of \(M_P\) are
  those of \(G\).
- `commute_coverA_id`: \(\exp X\), \(X \in \mathfrak a_P\), commutes with \(M_P\).
- `inv_mul_mul_mem_nilradicalSubgroup`: \(M_P\) normalizes \(N_P\).
- `coe_coverA_id_refinement_left`, `coverA_id_refinement_right`: \(\exp X\) for
  \(X \in \mathfrak a_Q\) (computed in \(M_P\)) and for \(X \in \mathfrak a_P\) is
  \(\exp\) of the same element of \(\mathfrak a' = \mathfrak a_Q \oplus \mathfrak a_P\).
- `refinementZeroLeviEquiv_symm_coverMIdHom`, `coe_mem_refinement_coverN_id`:
  \(M'\) is \(M_Q\), and \(N_Q \subseteq N'\).

## Facts about the refinement

- `coe_zeroLevi_exp`: the exponential of \(M_P\) is that of \(G\).
- `refinementCoefficient_action`: \(\sigma'(m) = \sigma(m)\) through
  `refinementZeroLeviEquiv`.
- `coe_mem_refinement_zeroLeviSubgroup`: \(M_Q \subseteq M'\), from the group
  isomorphism `refinementZeroLeviEquiv`, which is the identity on elements.
- `map_nilradicalSubgroup_le_refinement`, `nilradicalSubgroup_le_refinement`:
  \(N_Q \subseteq N'\) and \(N_P \subseteq N'\), from \(N' = N_Q N_P\)
  (`refinement_nilradicalSubgroup`).

## The level sections

`levelSection σ νQ νP g` sends a smooth vector \(f\) of
\(\operatorname{Ind}_{P'}(\sigma' \otimes e^{\nu'})\) to \(m \mapsto f(g m)\),
\(m \in M_P\), a smooth vector of \(\operatorname{Ind}_Q(\sigma \otimes e^{\nu_Q})\)
(`levelSection_apply`). Smoothness: the iterated derivatives along one-parameter
subgroups of \(M_P\) are those of \(f\) along the same subgroups of \(G\).
Covariance: for \(m_Q \in M_Q\), \(X \in \mathfrak a_Q\), \(n \in N_Q\), the
covariance of \(f\) under \(M' A' N'\) at \(m_Q \exp(X) n\) gives the
\(Q\)-covariance, using \(\rho'|_{\mathfrak a_Q} = \rho_Q\) (`rho_refinement` with
\(Y = 0\)).

`levelSection_mul`: for \(m \in M_P\), \(X \in \mathfrak a_P\), \(n \in N_P\), the
level section at \(g m \exp(X) n\) is \(e^{-(\nu_P + \rho_P)(X)}\) times the left
translate by \(m^{-1}\) of the level section at \(g\). The proof moves \(\exp X\)
and \(n\) past \(M_P\) (they commute with, resp. are normalized by, \(M_P\)) and
uses the covariance of \(f\) under \(A'\) and \(N'\) with
\(\rho'|_{\mathfrak a_P} = \rho_P\) (`rho_refinement` with \(X = 0\)).
`embed_levelSection_mul` is the same identity in the Hilbert space of
\(\operatorname{Ind}_Q\).

## Smoothness with values in a closed subspace

`isSmoothAlong_of_isClosed`: if a function into a closed subspace \(S\) of a
normed space has iterated right derivatives in the ambient space, it is smooth
with values in \(S\); each derivative is a limit of difference quotients of
elements of \(S\).

## The stage section

`stagesSection σ νQ νP` is the linear map
\[
  f \longmapsto \bigl(g \mapsto \text{class of } \texttt{levelSection}\ g\ f\bigr)
\]
from the smooth vectors of \(\operatorname{Ind}_{P'}(\sigma' \otimes e^{\nu'})\) to
those of \(\operatorname{Ind}_P(\operatorname{Ind}_Q(\sigma \otimes e^{\nu_Q}) \otimes e^{\nu_P})\)
(`stagesSection_apply`). `stagesSection_mem` proves that the image is smooth. In
\(L^2(K_M, \sigma)\), \(K_M = K \cap M_P\), the class of the level section at \(g\) is
the class of \(k \mapsto f(g k)\). Its derivatives are the classes of the
right-word derivatives of \(f\) (`coverTranslatedRightWord`), and they lie in the
closed subspace of \(\operatorname{Ind}_Q\) by `isSmoothAlong_of_isClosed`. The
\(P\)-covariance is `embed_levelSection_mul`.

`stagesSection_translation`: the stage section intertwines the left translations
of \(G\).
