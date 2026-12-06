# Matsushima's formula for Harris Hecke multiplicities from its analytic inputs

The module `Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeReduction`
proves

* `cmHarrisAutomorphicMatsushimaHecke_of_inputs h13 h2 h4 :
  CMHarrisAutomorphicMatsushimaHeckeStatement D C ρ`

for every coefficient representation \(\rho\) of the Harris similitude group
\(GG\) on a finite-dimensional vector space over a number field \(K\), from the
three analytic propositions stated in
`Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs`:

* `h13 : HarrisAutomorphicCharacterSpectralDecompositionStatement D C`, the
  decomposition of the automorphic forms \(\mathcal A_{\chi_0}\) of a character
  \(\chi_0\) of the positive real scalars into pieces
  \(\Psi_t((P_t)_K\otimes U_t)\);
* `h2 : HarrisAutomorphicCharacterFiniteLengthStatement D C`, Harish-Chandra's
  finiteness: only finitely many pieces of an independent family have nonzero
  \(J\)-fixed vectors and a given infinitesimal character;
* `h4 : HarrisRealFinitePartIrreducibilityStatement D C`, the irreducibility of
  the \((\mathfrak g_{\mathbb C},K_\infty)\)-module of \(K_\infty\)-finite
  vectors of a representation with a central character, under the rank
  alternative.

The vanishing results that single out the cohomological representations,
`harrisFinitePartInfinitesimalCharacter` and Wigner's lemma
`harrisCohomologyInfinitesimalCharacter`, are taken from the Library modules
`Langlands.Shimura.PEL.HarrisFinitePartInfinitesimalCharacterProof` and
`Langlands.Shimura.PEL.HarrisCohomologyInfinitesimalCharacterProof`.

The argument is the derivation of Matsushima's formula from the discrete
decomposition of the automorphic forms (Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second edition
(2000), VII.5.1–5.2), in the Hecke multiplicity form of Kottwitz, *On the
\(\lambda\)-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), p. 655.

## Statements

In the namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`:

* `finite_of_infinitesimalScalar h2 hdiv χ₀ J P σU Ψ hinj hind hK hL hG c Fs hP hJ hc`:
  assuming the fixed-level finiteness `h2`, a division algebra `A` (`hdiv`)
  and a compact open \(J\), for a family \(\Psi_t\) as in the decomposition
  (injective, independent ranges, intertwining the three actions), the
  indices \(t\) in a set \(F_s\)
  with \((P_t)_K\ne 0\), \(U_t^J\ne 0\) and on whose \((P_t)_K\) the centre
  of \(U(\mathfrak g_{\mathbb C})\) acts by given scalars \(c\) form a finite
  set.
* `exists_classRepresentatives F R hR`: for an equivalence relation \(R\) on a
  finite set \(F\), there are finitely many pairwise inequivalent elements of
  \(F\) to one of which every element of \(F\) is equivalent.
* `sum_eq_sum_card_filter_mul F p hdisj hcover f g hfg`: a sum over \(F\)
  split along classes \(p_j\), on each of which the summand is constant
  \(g_j\), equals \(\sum_j |\{t\in F : p_j(t)\}|\cdot g_j\).
* `exists_dualInfinitesimalScalar D C ρ hρ`: for irreducible coefficients
  \(\xi\), there are scalars \(c(z)\), \(z\) in the centre of
  \(U(\mathfrak g_{\mathbb C})\), by which \(z\) acts on every real
  representation with the infinitesimal character of the contragredient of
  \(\xi\) (`HasDualInfinitesimalCharacter`).
* `relevant_of_finrank_ne_zero D C ρ hρ hχ Q hω i hne`: a real representation
  \(Q\) with a central character and
  \(H^i(\mathfrak g_{\mathbb C},K_\infty;Q_K\otimes\xi)\ne 0\) has central
  character \(\chi^{-1}\) and the dual infinitesimal character of \(\xi\).
* `relevant_of_infinitesimallyEquivalent`: these two properties pass to an
  infinitesimally equivalent representation that is unitary on the norm-one
  slice and has a central character.
* `automorphicMultiplicity_eq_card_of_relevant`: the automorphic multiplicity
  \(m(Q,\pi)\) of a representation \(Q\) with central character \(\chi^{-1}\)
  and the dual infinitesimal character is the number of relevant summands
  \(t\) (in a finite set \(S\) of indices with \(\sigma_t\cong\pi\), central
  character \(\chi^{-1}\) and dual infinitesimal character) with
  \(Q\) infinitesimally equivalent to \(P_t\).
* `matsushimaHecke_of_decomposition`: from a decomposition of
  \(\mathcal A_{\chi_0}\), \(\chi_0 = (\chi|_{\mathbb R_{>0}})^{-1}\), with the
  properties provided by `h13`, together with the hypotheses of the target
  statement, the fixed-level finiteness `h2`, the finite-part irreducibility
  `h4`, and a common scalar \(c\) by which the centre of
  \(U(\mathfrak g_{\mathbb C})\) acts on every \(P\) with the dual
  infinitesimal character (`c`, `hc`), the conclusion of
  `CMHarrisAutomorphicMatsushimaHeckeStatement` for \(\pi\) and \(J\): there are
  \(r\) and pairwise infinitesimally inequivalent \(P_1,\dots,P_r\), unitary on
  the norm-one slice with central character \(\chi^{-1}\) and the dual
  infinitesimal character, such that every \(Q\) with central character
  \(\chi^{-1}\), the dual infinitesimal character and \(m(Q,\pi)\ne 0\) is
  infinitesimally equivalent to some \(P_j\) (unitarity is asserted for the
  chosen \(P_j\), not required of \(Q\)), and for every \(i\)
  \[
  \dim\operatorname{Hom}_{\mathcal H(J)}(\pi^J, M^i_J)
    = \sum_j m(P_j,\pi)\,
      \dim H^i(\mathfrak g_{\mathbb C},K_\infty;P_j\otimes\xi).
  \]
* `cmHarrisAutomorphicMatsushimaHecke_of_inputs h13 h2 h4`: the target
  statement.

## Proofs

*Finiteness.* For \(t\) in \(S\), choose \(0\ne v\in(P_t)_K\) and
\(0\ne u\in U_t^J\); then \(\Psi_t(v\otimes u)\) is a nonzero \(J\)-fixed
form, and the image \(\Psi_t((P_t)_K\otimes U_t^J)\) is a submodule of the
\(J\)-fixed forms stable under \(K_\infty\) and \(\mathfrak g_{\mathbb C}\) on
which the centre of \(U(\mathfrak g_{\mathbb C})\) acts by \(c\) (by
`lift_apply_of_intertwines`). These submodules are independent because the
ranges of the \(\Psi_t\) are, so `h2` bounds them to finitely many.

*Dual infinitesimal scalars.* The scalar \(c(z)\) is the scalar by which \(z\)
acts on the contragredient of \(\xi\) (nonzero since \(\xi\) is irreducible,
`nontrivial_of_isIrreducibleCoefficient`), chosen by `Classical.epsilon`; a
representation with the dual infinitesimal character has its \(z\)-scalar
equal to that one.

*Relevance.* If \(Q\) has central character \(\omega\) and nonzero cohomology,
then \(\omega = \chi^{-1}\) by
`relativeCohomology_subsingleton_of_centralCharacter_ne` and \(Q\) has the dual
infinitesimal character by `harrisCohomologyInfinitesimalCharacter`. Along an
infinitesimal equivalence, central characters agree
(`IsInfinitesimallyEquivalent.centralCharacter_eq`, using
`RealRepresentation.nontrivial_finitePart`) and the dual infinitesimal
character passes (`IsInfinitesimallyEquivalent.hasDualInfinitesimalCharacter`).

*Multiplicities.* `automorphicMultiplicity_eq_card` (from
`Langlands.Shimura.PEL.HarrisAutomorphicMultiplicityCount`) counts the \(t\)
with \(Q\) infinitesimally equivalent to \(P_t\) and \(\sigma_t\cong\pi\); its
irreducibility hypotheses on \((P_t)_K\) and \(Q_K\) come from `h4`. Such a
\(t\) is relevant by the previous step, so the count may be restricted to the
finite set of relevant indices.

*Assembly.* The target fixes the central character \(\chi\) of \(\xi\);
`h13` applied to \(\chi_0 = (\chi|_{\mathbb R_{>0}})^{-1}\) (`scalarCharacter`)
gives the decomposition. The relevant indices (\(\sigma_t\cong\pi\), central
character \(\chi^{-1}\), dual infinitesimal character) form a finite set
\(F\) by `finite_of_infinitesimalScalar` (the finite parts are nonzero by
`RealRepresentation.nontrivial_finitePart`, the \(J\)-fixed vectors of
\(\sigma_t\cong\pi\) are nonzero by `fixedVectors_ne_bot_iff_of_equiv`).
Representatives \(P_j = P_{x_j}\) of the classes of infinitesimal equivalence
on \(F\) (`exists_classRepresentatives`) give the \(P_j\). A relevant \(Q\) with
\(m(Q,\pi)\ne 0\) has a relevant \(t\) with \(Q\) equivalent to \(P_t\), hence
to some \(P_j\). For the formula,
`finrank_heckeHom_automorphicCohomology_eq_sum` (from
`Langlands.Shimura.PEL.HarrisAutomorphicHeckeCohomologyCount`) gives
\(\sum_{t\in F}\dim H^i(P_t\otimes\xi)\), since a \(t\) with
\(\sigma_t\cong\pi\) and nonzero cohomology is relevant; the cohomology is
constant on classes (`IsInfinitesimallyEquivalent.finrank_relativeCohomology_eq`)
and the class of \(P_j\) in \(F\) has \(m(P_j,\pi)\) elements, so
`sum_eq_sum_card_filter_mul` regroups the sum.

## Lean notes

The module switches off Mathlib's instance
`AlternatingMap.instModuleAddCommGroup`, which would give the cochain spaces a
module structure that is not syntactically the one in the target statement,
and the final step is elaborated with `maxHeartbeats 1000000`. Case analysis
on existentials whose goal is the full statement is slow, so the proof uses
`Exists.elim` instead of `obtain`.
