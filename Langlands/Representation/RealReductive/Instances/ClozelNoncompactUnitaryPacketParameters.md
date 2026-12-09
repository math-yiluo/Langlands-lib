# The parameters of a discrete-series packet of \(U(n-1,1)\)

Let \(\mathfrak t\) = `clozelCartan n` be the diagonal compact Cartan
subalgebra of \(\mathfrak u(n-1,1)\) (the Lie algebra of
`clozelNoncompactZero n`), \(B\) = `compactCartanSubgroup (clozelCartan n)`
its compact Cartan subgroup, and \(\mathrm{wt}\in\mathbb Z^n\) an antitone
(dominant) integral weight. Put
\(\rho_{\mathrm{std}}=(\tfrac{n-1}2,\tfrac{n-3}2,\dots,-\tfrac{n-1}2)\), a
fixed vector, so that `weightParameter wt` is
\(\mathrm{wt}+\rho_{\mathrm{std}}\) (module
`ClozelNoncompactUnitaryInfinitesimalCharacter`). This module describes the
regular forms \(\lambda\) on \(\mathfrak t\) whose infinitesimal character is
the one attached to \(\mathrm{wt}\). They are exactly the forms
`cartanForm ((wt + ρ_std) ∘ π)` for the permutations \(\pi\) of
\(\{0,\dots,n-1\}\), and all of them are regular Harish-Chandra
parameters. For each of them, a character of \(B\) with differential
\(\lambda-\rho_\lambda\), where \(\rho_\lambda\) is the half sum of the
roots pairing positively with \(\lambda\), takes the value \(t^{\sum_p\mathrm{wt}_p}\) at every element
of \(B\) with scalar matrix \(t\cdot1\). So on these elements the character
depends only on \(\mathrm{wt}\).

These are the inputs, for \(U(n-1,1)\), of Harish-Chandra's description of
the discrete series with a given infinitesimal character by the Weyl group
orbits of regular parameters (Harish-Chandra 1966, *Discrete series for
semisimple Lie groups II*, Acta Math. 116, Theorem 16, printed p. 96;
Kottwitz 1992, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108, §1, printed pp. 655 and 657, for the
unitary factors and the conditions on central and infinitesimal characters
defining the packet, and §3, Lemma 3.1, printed p. 659, for the sum over
the cosets of the real Weyl group in the complex Weyl group).

## The regular Harish-Chandra parameters \(\mathrm{wt}+\rho_{\mathrm{std}}\)

- `weightParameter_re_injective`: for antitone \(\mathrm{wt}\) the real parts
  of the coordinates of \(\mathrm{wt}+\rho_{\mathrm{std}}\) are pairwise distinct, since
  they decrease strictly (`weightParameter_re_strictAnti`).
- `isHarishChandraParameter_weightParameter`: for antitone \(\mathrm{wt}\)
  and every permutation \(\pi\), `cartanForm (weightParameter wt ∘ π)` is a
  regular Harish-Chandra parameter. By
  `isHarishChandraParameter_cartanForm_comp_iff` (module
  `ClozelNoncompactUnitaryWeylCount`) it suffices that
  \((\mathrm{wt}+\rho_{\mathrm{std}})_j-\)`rhoCoeff (weightParameter wt) j` is an integer,
  and it is \(\mathrm{wt}_j\) (`weightParameter_sub_rhoCoeff`).
- `re_injective_of_isRegularParameter`: if `cartanForm ν` is regular, the
  coordinates of \(\nu\) have pairwise distinct real parts
  (`isRegularParameter_cartanForm_iff`, module
  `ClozelNoncompactUnitaryRoots`).

## The packet parameters and their Weyl classes

- `IsPacketParameter wt lam`: \(\lambda\) = `cartanForm ((wt + ρ_std) ∘ π)` for
  a permutation \(\pi\), that is, \(\lambda\) is a reordering of
  \(\mathrm{wt}+\rho_{\mathrm{std}}\).
- `IsPacketParameter.isHarishChandraParameter`: for antitone
  \(\mathrm{wt}\), a packet parameter is a regular Harish-Chandra parameter
  (the previous section).
- `packetParameterClassesEquiv`: for \(n>0\) and antitone \(\mathrm{wt}\),
  the packet parameters modulo `IsWeylConjugate` are in bijection with the
  right cosets `HarrisWeylQuotient () hn` of the stabilizer of the last
  coordinate. This is `weylClassesEquiv` (module
  `ClozelNoncompactUnitaryWeylCount`) for \(\lambda_0=\mathrm{wt}+\rho_{\mathrm{std}}\),
  which is injective because its real parts are
  (`weightParameter_re_injective`). The theorem `harrisWeylQuotientCard`
  (module `HarrisKottwitzWeylQuotient`) shows that this quotient has \(n\)
  elements.

## The infinitesimal character

- `infinitesimalCharacter_eq_weight_iff`: let \(\mathrm{wt}\) be antitone,
  let the coordinates of \(\nu\) have pairwise distinct real parts, and let
  \(\chi\) satisfy `IsInfinitesimalCharacterOfParameter` for \(\mathfrak t\),
  the restrictions to \(\mathfrak t\cap\mathfrak k\) of the roots pairing
  positively with `cartanForm ν`, the restriction of `cartanForm ν`, and
  split part \(0\). Then
  \(\chi(\texttt{clozelCenterEquiv}\ z)\) equals the lower Verma character
  `VermaShifted.character n (fun p => wt p.rev) z` for every
  \(z\in Z(\mathfrak{gl}_n(\mathbb C))\) if and only if
  \(\nu=(\mathrm{wt}+\rho_{\mathrm{std}})\circ\pi\) for a permutation \(\pi\). The proof
  orders the coordinates of \(\nu\) by a permutation \(\tau\)
  (`exists_strictMono_re`), computes \(\chi\) by
  `infinitesimalCharacter_cartanForm` as the lower Verma character of
  `(ν - rhoCoeff ν) ∘ τ`, where `rhoCoeff ν` gives the coordinates of the
  half sum of the roots pairing positively with `cartanForm ν` (not the
  fixed vector \(\rho_{\mathrm{std}}\)), and applies `character_eq_weight_iff`. The lower
  Verma characters are algebra maps, compared by `AlgHom.ext`.
- `infinitesimalCharacter_eq_weight_iff_of_isRegular`: the same criterion
  for an arbitrary regular form \(\lambda\) on \(\mathfrak t\): the
  condition on \(\chi\) holds if and only if \(\lambda\) is a packet
  parameter (`IsPacketParameter wt lam`). Every form is `cartanForm ν` for some \(\nu\) (`eq_cartanForm`),
  and `cartanForm` is injective (`cartanForm_injective`).

## The central character

- `character_eq_zpow_of_scalar`: let \(\xi\) be a homomorphism from \(B\) to
  \(\mathbb C^\times\) with differential `cartanForm ν`
  (`IsCharacterDifferential`), and let \(\sum_j\nu_j=k\in\mathbb Z\). If
  \(b\in B\) has the scalar matrix \(t\cdot1\) (`clozelMatrix`) with
  \(|t|=1\), then \(\xi(b)=t^k\). Write \(t=e^{i\theta}\)
  (`Circle.exp_surjective`). Then \(b\) is the exponential of
  \(\operatorname{diag}(i\theta,\dots,i\theta)\) (`clozelMatrix_exp`,
  `clozelMatrix_injective`, module `ClozelNoncompactUnitaryTorus`). So
  \(\xi(b)=\exp\bigl(i\theta\sum_j\nu_j\bigr)=e^{ik\theta}=t^k\).
- `cartanForm_weightParameter_sub_rho`: for antitone \(\mathrm{wt}\) and
  \(\lambda=\)`cartanForm ((wt + ρ_std) ∘ π)`, the difference of \(\lambda\) and
  the half sum `RealReductiveGroup.rho` of the roots pairing positively with
  \(\lambda\) is the integral form `cartanForm (wt ∘ π)`. The half sum is
  `cartanForm (rhoCoeff ((wt + ρ_std) ∘ π))` (`rho_positiveRootsOfForm_cartanForm`),
  and `rhoCoeff_comp` with `weightParameter_sub_rhoCoeff` gives the
  coordinates.
- `character_weightParameter_of_scalar`: if \(\xi\) has differential
  \(\lambda-\rho_\lambda\) for \(\lambda=\)`cartanForm ((wt + ρ_std) ∘ π)`, with
  \(\rho_\lambda\) the half sum of the roots pairing positively with
  \(\lambda\), then
  \(\xi(b)=t^{\sum_p\mathrm{wt}_p}\) (as `Circle.toUnits t ^ ∑ p, wt p`) at
  every \(b\in B\) with scalar matrix \(t\cdot1\). This combines the two
  previous items, with \(\sum_j\mathrm{wt}_{\pi j}=\sum_p\mathrm{wt}_p\)
  (`Equiv.sum_comp`).
- `IsPacketParameter.character_of_scalar`: the same statement for a packet
  parameter \(\lambda\), with \(\xi\) of differential \(\lambda\) minus the
  half sum of the roots pairing positively with \(\lambda\).

## Sources

- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta
  Mathematica 116 (1966), Theorem 16, printed p. 96.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Inventiones Mathematicae 108 (1992), §1, printed
  pp. 655 and 657 (the unitary factors and the central and infinitesimal
  characters defining the packet), and §3, Lemma 3.1, printed p. 659 (the
  sum over the cosets of the real Weyl group in the complex Weyl group).
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview
  Based on Examples*, Princeton University Press, 1986, §VIII.5, Lemma 8.17
  and Theorem 8.18, printed pp. 219–221 (the infinitesimal character of a
  Harish-Chandra parameter).
