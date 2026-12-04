# Modulus balance on an arbitrary covered Levi orbit

Module `Langlands.Covering.KazhdanPatterson.KPLeviVanishingModulusBalance`,
namespace `Langlands.KazhdanPatterson`.

Use the source and target relative parabolics \(P=M\ltimes U\) and
\(Q=L\ltimes V\) in the covered Levi \(\widetilde M_K\), with
\(I,J\subseteq K\). For \(w\) in `KPLeviMinimalReps I J K` with lift \(a\),
\(I_w=\texttt{vanishingRoots}\ I\ J\ w\) and
\(J_w=\texttt{conjugateRoots}\ I_w\ w\), let \(R=M'\ltimes U'\) be the
standard parabolic of \(\widetilde M_J\) with roots \(J_w\) (inside
\(\widetilde M_K\)), \(X=V\cap aPa^{-1}\), and let \(M''\) and
\(N'=\widetilde U_{I_w}\cap\widetilde M_I\) be the Levi and radical of the
standard parabolic of \(\widetilde M_I\) with roots \(I_w\), as subgroups of
\(M\). Let \(c:M'\simeq M''\) be inverse conjugation by \(a\).
`kpLevi_vanishingModulusBalance` proves, for \(l\in R\),
\[
  \delta_V(l)\,\delta_U(c(\operatorname{pr}_{M'}l))\,
  \delta_{N'}(c(\operatorname{pr}_{M'}l))
  =\delta_X(l)^2\,\delta_{U'}(l),
\]
where \(\delta_W\) is the Haar scaling character for conjugation on \(W\).

## Proof

The proof follows `kpLevi_survivorModulusBalance`. Both sides are positive
characters of \(R\). On \(M'\) they factor through the linear block Levi of
\(J_w\), because the central kernel of the cover acts trivially; a positive
character of a linear block Levi is determined by its values on diagonal
matrices. On a diagonal lift with entries \(t\), each modulus is a product of
normalized absolute values \(|t_a/t_b|\) over the entries of the
corresponding radical (`kpClosedNormalizerCharacter_relative_eq_entryProduct`
and `kpClosedNormalizerCharacter_eq_entryProduct`); for \(\delta_U\) and
\(\delta_{N'}\) the diagonal is transported by \(w\). The equality of the
resulting products is `leviRadical_entryProduct_balance_vanishing`. On
\(U'\) every factor is one: the conjugation characters by compact
containment, and \(\delta_U\), \(\delta_{N'}\) because the Levi projection
kills \(U'\). The semidirect decomposition of \(R\) gives the identity on
all of \(R\).

This is the type A calculation of the normalizing characters in
Bernstein–Zelevinsky, Theorem 5.2 with §§5.1–5.4, printed pp. 459–461
(PDF pp. 20–22), and §6.4, printed p. 469 (PDF p. 30) (literature ID
`bernstein-zelevinsky-1977-induced-i`, SHA-256
`8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`), as
applied to covers in Kaplan–Szpruch §3, printed p. 4369 (PDF p. 8)
(literature ID `kaplan-szpruch-2023-central-extensions`, SHA-256
`a1d8dd15ccce446b61ddd6f14766dbb194ade104968a776d621f64eeaf55d0cb`).
