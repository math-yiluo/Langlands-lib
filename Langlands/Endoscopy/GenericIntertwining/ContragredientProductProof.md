# Tate's contragredient product at a fixed additive character

`contragredientProduct` proves
`Langlands.LocalFactor.LanglandsNormalization.ContragredientProductStatement`,
the common-closure formulation of Tate (1979), §3.6, formula (3.6.8)
(printed p.17): $\varepsilon_L(V,\psi)\,\varepsilon_L(V^*,\psi)=\det V(-1)$.
This is the ordinary Weil representation calculation used in the epsilon
comparison of AGIKMS, arXiv:2410.13504v3, Appendix A.6, proof of Lemma
A.6.1, pp. 154–155, where $\det$ is evaluated at a Weil element $u$ whose
image in $F^\times$ is $-1$. The local-constant system, reciprocity family
and self-dual measure are supplied. The assertion applies to the continuous
exact virtual group and does not include a monodromy quotient correction.

## Auxiliary results

- `weilDetAt F E w` is the determinant at a fixed Weil element $w$, as an
  additive homomorphism from the virtual group to `Additive ℂˣ`.
- `spectral_at_neg_one`: if the reciprocity image of $w$ is $-1$, then
  $\omega_s(w)=1$ for every $s$.
- `determinant_virtualTwist_neg_one`: for such $w$,
  $\det(x\otimes\omega_s)(w)=\det(x)(w)$ for every virtual class $x$.

## The proof

Let $w$ have reciprocity image $-1$. The spectral character $\omega_s$
is the square of $\omega_{s/2}$ (`SpectralTwist.character_add`). The latter
continuous character descends to the field units by `fieldCharacterEquiv`
(`weilCharacter_fieldCharacterEquiv`), so its value at $w$ is its value at
$-1$, whose square is one. This proves $\omega_s(w)=1$ without needing any
degree normalization of the supplied reciprocity family. In particular, on a
genuine representation the action of $w$ after spectral twisting is the
action before twisting, multiplied by the scalar one, and has the same
determinant. The two integer-linear maps $x\mapsto\det(x\otimes\omega_s)(w)$
and $x\mapsto\det(x)(w)$, built from `weilDetAt`, therefore agree on the
generators of the exact Grothendieck group, hence everywhere
(`ExactGrothendieckGroup.hom_ext`). This is
`determinant_virtualTwist_neg_one`.

For the main theorem, apply the spectral half of `dualFunctionalEquation`
at $s=1/2$ to the opposite additive character $\psi^{-1}=\psi(-\,\cdot)$
(`oppositeCharacter`) and the same measure on both sides; `oppositeMeasure`
shows that a measure self-dual for $\psi$ is self-dual for $\psi^{-1}$, which
is the Fourier-duality hypothesis needed. The opposite of $\psi^{-1}$ is
$\psi$. Since $1-1/2=1/2$, the product of the Langlands constant of $x$ for
$\psi^{-1}$ and the Langlands constant of its continuous dual for $\psi$ is
one. Next apply `epsilon_neg` to $x\otimes\omega_{1/2}$ with the character
$\psi^{-1}$: changing the character from $\psi^{-1}$ to its opposite $\psi$
multiplies the constant by $\det(x\otimes\omega_{1/2})(w)$, that is,
$\varepsilon_L(x,\psi)=\det(x\otimes\omega_{1/2})(w)\,\varepsilon_L(x,\psi^{-1})$.
By `determinant_virtualTwist_neg_one` the determinant is $\det(x)(w)$.
Substituting into the product gives
$\varepsilon_L(x,\psi)\,\varepsilon_L(x^*,\psi)
=\det(x)(w)\,\varepsilon_L(x,\psi^{-1})\,\varepsilon_L(x^*,\psi)=\det(x)(w)$.

## Sources

- J. Tate, *Number theoretic background*, Corvallis Part II (1979)
  (`tate-1979-number-theoretic-background`), §3.6, (3.6.8), printed p.17.
- H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin,
  arXiv:2410.13504v3 (`agikms-2410-13504-v3`), Appendix A.6, proof of
  Lemma A.6.1, pp. 154–155, which cites Tate's (3.6.8).
