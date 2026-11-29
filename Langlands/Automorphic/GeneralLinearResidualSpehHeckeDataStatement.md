# Spherical Hecke data of the Speh representations in the residual spectrum of `GL_n`

`Langlands.Automorphic.DiscreteHeckeIsolation.GeneralLinearResidualSpehHeckeDataStatement.{uV}`
has the hypotheses of `GeneralLinearResidualIsobaricHeckeDataStatement`. It uses a number field
`F : Type` with compact additive adele quotient and the canonical right action on
`L²([GL_{r+1}])`. `P` is a nonzero irreducible closed invariant subspace which is not contained
in the full almost-everywhere cuspidal subspace for the canonical measure. The conclusion gives
the following data.

- Natural numbers `m` and `d` with `m > 1` and `m (d + 1) = r + 1`.
- An actual cuspidal operator realization `S` of `GL_{d+1}` that is trivial on the positive
  split centre. This is `CuspidalPairPoles.IsTrivialOnSplitCentre S`: every function of `S` is
  invariant under the scalar matrices `a I` for the positive archimedean scalar ideles `a`.
- An actual cuspidal spectral presentation `Q` of `S` with carrier universe `uV`.

At every finite place `p` outside the exceptional set of `Q` the statement gives a multiset
`α` of `r + 1` nonzero complex numbers and a character `χ` of the spherical Hecke algebra.
The multiset `α` is the sum over `j : Fin m` of the spectrum of `Q` at `p`, scaled by the
value at the chosen uniformizer of `HeckeCharacter.normPower F ((m + 1)/2 - (j + 1))`. By
`Langlands.Global.NormPowerTwist.finiteUniformizerValue_normPower`, this value is
`q_p ^ (-((m + 1)/2 - (j + 1)))`, where `q_p` is the residue cardinality. The local
restriction of `P` at `p` has nonzero spherical vectors, the spherical Hecke algebra acts on
them through `χ`, and the values of `χ` on the standard diagonal double cosets are the
`standardHeckeScalar` values of `α`. As in `GeneralLinearResidualIsobaricHeckeDataStatement`,
these use the mass-one Haar normalization and the positive square root of the residue
cardinality.

## Mathematical source

Mœglin and Waldspurger prove that the discrete part of `L²(GL(N))` with a fixed unitary central
character is the direct sum of the representations `J(V)`, and that cuspidal data without
equal blocks contribute nothing (Théorème). Here `V` is a cuspidal datum with `m` equal blocks
and `J(V)` is the unique irreducible quotient of the induced representation at
`((m - 1)/2, …, (1 - m)/2)`. Getz–Hahn state this for `L²([GL_n])` with the split centre
divided out (Theorem 10.8.1 and (10.36)). Every irreducible subrepresentation is a Speh
representation `(σ, m)` with `m d = n`, for a unique cuspidal automorphic representation `σ` of
`A_{GL_d} \ GL_d(𝔸_F)`, and the discrete spectrum is multiplicity free. The case `m = 1` is
`σ` itself, whose space is cuspidal. An irreducible summand that is not contained in the
cuspidal subspace therefore has `m > 1`. In the Library the condition on `A_{GL_d}` is
`IsTrivialOnSplitCentre`. The rank `d` of the source corresponds to `d + 1` here.

Getz–Hahn display the unramified Euler factors: at a finite place `v` where `σ` is
unramified, `L(s, (σ, m)_v) = ∏_{i=1}^m L(s - i + (m + 1)/2, σ_v)`. Since
`L(s + t, σ_v)` is the factor of `σ_v ⊗ |det|^t`, whose Satake parameters are those of `σ_v`
multiplied by `q_v ^ (-t)`, the Satake multiset of `(σ, m)_v` is the sum over `i` of the Satake
multiset of `σ_v` scaled by `q_v ^ (-((m + 1)/2 - i))`. The index `j : Fin m` corresponds to
`i = j + 1`. A spherical representation is determined by its Hecke character (Getz–Hahn,
Proposition 7.1.2). The normalized Satake description of the spherical action in the Library
then gives the standard scalar equations for the local restrictions of `P`.

The proposition records only these numerical and spherical consequences of the identification
of `P` with `(σ, m)`, not the identification itself. Its exceptional set is that of the
existentially chosen presentation `Q`. `CuspidalSpectralPresentation.restrict` enlarges the
exceptional set of a presentation, for instance by the places where `P` is ramified.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup.
  22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`, Introduction and Théorème,
  pp. 605–606 (PDF pp. 2–3). The paper uses a fixed unitary central character.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, §10.8, Theorem 10.8.1 and
  (10.36), pp. 289–290 (PDF pp. 301–302), including the isobaric description and the displayed
  unramified Euler factors. The identification of a spherical representation by its Hecke
  character is Proposition 7.1.2, p. 184 (PDF p. 197).
