# Nonunitary Jacquet exponents of induced discrete series along nonconjugate Levis

This module states one proposition. It is a quantitative form of the
vanishing that closes the proof of Waldspurger VI.4.1(i). The module
contains the statement only, not its proof.

## Definitions

Let `p` and `q` be actual semistandard spectral indices. Write
`P = M U` for `p` (with `M = levi p` and `U = radical p`) and `Q = L V`
for `q`.

- `inducedJacquetModule p q B` is defined for a smooth complex
  representation `B` of `M(F)`. It is the normalized Jacquet module
  along `V` of the normalized parabolically induced representation
  `I_P^G B`. This is a smooth representation of `L(F)`. It is built
  with `normalizedInductionFunctor (decomposition p)` and
  `normalizedJacquetFunctor (radical q) (levi q)`. In Waldspurger's
  notation it is the normalized `(I_P^G E)_Q`.

- `InducedJacquetExponentGapStatement` has the following hypotheses:
  - `G` is connected reductive, and `i` is a maximal split torus.
  - `rq` is a cocharacter presentation `λ` of `q`, so `Q` is the
    dynamic parabolic of `λ`, `L` is its centralizer and `V` is its
    unipotent radical.
  - The relative semisimple rank of `L` is at most that of `M`. Each
    rank is computed at the maximal split torus inherited by the chosen
    Levi model, as in `NonconjugateConstantTermVanishingStatement`.
  - `M(F)` and `L(F)` are not conjugate by a rational point
    (`WavePacketPairing.LevisConjugate`).
  - `π` is an irreducible admissible representation of `M(F)`. It is
    square-integrable modulo the rational points of a split component
    `A` of the chosen Levi model, for a Haar measure on the quotient.
  - `t ∈ F^×` has powers tending to `0`.
  - `z` is a point of the centre of `L(F)` whose image in `G(F)` is
    `λ(t)`.

  The conclusion gives one real number `r < 1` that works for every
  actual representative `B` of the unitary unramified twist orbit of `π`
  (`UnitaryOrbitRepresentative`). Let `χ` be a central exponent of the
  normalized Jacquet module along `V` of `I_P^G B`, or of `I_P^G B~`,
  where `B~` is the smooth contragredient of `B`. Then
  `‖χ(z)‖ ≤ r`.

A central exponent (`IsCentralExponent`) is a character of the centre
of `L(F)` with open kernel whose generalized eigenspace is nonzero.

The point `λ(t)` is central in `L(F)`. Because `|t| < 1`, conjugation
by its powers contracts `V(F)` to the identity. The statement therefore
says that every central exponent is strictly smaller than one in the
contracting direction. The bound is uniform over the whole unitary
orbit and holds for both factors `B` and `B~`.

## Mathematical origin

The proof of VI.4.1(i) (printed p. 309) ends as follows. Waldspurger
defines on printed p. 288 the transporter
`𝒲(M'|G|M) = {s ∈ W^G ; s·M ⊂ M'}` and its quotient
`W(M'|G|M) = W^{M'} \ 𝒲(M'|G|M)`. Under the rank and nonconjugacy
hypotheses the transporter is empty, and therefore so is the quotient.
Proposition V.1.1 (printed p. 289) expresses the weak constant term
along `P'` as a sum over one representative of each class of the
quotient, so the weak constant term vanishes. In the proof of V.1.1 the
same representatives index the weak Jacquet module of `I_P^G E`, its
largest quotient on which the central exponents are unitary.

The present statement is derived from that argument and is stronger.
It says that no central exponent is unitary, and that every central
exponent is uniformly contracting at `λ(t)`. Proposition V.1.1 is
stated at `G`-regular points of the orbit. The present statement covers
every point of the orbit, together with the contragredient
representations.

The derivation uses the geometric lemma of Bernstein and Zelevinsky
(Lemma 2.12, printed p. 448, proved in §6.4, printed pp. 468–469). Its
normalized form is in Waldspurger I.3, printed pp. 243–244. Take `w` in
a system of representatives of `W^L \ W^G / W^M`, so that the cells
are the double cosets `P w⁻¹ Q`. The Jacquet module along `V` of
`I_P^G B` has a filtration, and the graded piece attached to `w` is the
normalized induction to `L`, from `L ∩ w P w⁻¹`, of the `w`-transport of
the normalized Jacquet module of `B` along `M ∩ w⁻¹ Q w`. The two kinds
of `w` are handled as follows.

- **`M ⊂ w⁻¹ Q w`.** Then `w M w⁻¹` is a Levi subgroup of `L`. By the
  rank hypothesis it has the same relative semisimple rank as `L`, so
  it equals `L`. This contradicts nonconjugacy, so this case does not
  occur.
- **`M ∩ w⁻¹ Q w` is a proper parabolic subgroup of `M`.** The point
  `w⁻¹ λ(t) w` lies in the split centre of its Levi and contracts its
  radical. Casselman's criterion for square-integrable representations
  (Waldspurger III.1.1, printed p. 263) makes every exponent of that
  Jacquet module of `π` strictly smaller than one at this point.

There are finitely many `w`, and `π` has finitely many exponents. A
unitary unramified twist leaves the absolute values unchanged. Together
these give one `r < 1` for the whole orbit. The contragredient case
uses `(I_P^G B)~ ≅ I_P^G B~` and the square-integrability of `π~`.

[Waldspurger (2003), I.3, III.1.1, V.1.1 and VI.4.1(i), printed pp. 243–244, 263, 288–289 and 306–309](https://doi.org/10.1017/S1474748003000082)

[Bernstein and Zelevinsky (1977), Lemma 2.12 and §6.4, printed pp. 448 and 468–469](https://doi.org/10.24033/asens.1333)
