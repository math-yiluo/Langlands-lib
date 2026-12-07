# Reduction of the Harris packet count to the one-place classification

`HarrisOnePlacePacketCountReductionStatement D C ρ` is the implication

\[
\texttt{HarrisOnePlaceDiscreteSeriesStatement} \;\Longrightarrow\;
\texttt{HarrisDiscreteSeriesPacketCountStatement}\ D\ C\ \rho ,
\]

for a central simple unitary datum `D`, Harris signature charts `C` and a
finite-dimensional algebraic coefficient `ρ` on `W` over `L`. The theorem
`harrisOnePlacePacketCountReduction` proves it. So the count of the Harris
discrete-series packet (a complete family of pairwise inequivalent
`IsPacketMember` representations has `n` members) follows from
Harish-Chandra's count for the single group \(U(n-1,1)\), stated as
`HarrisOnePlaceDiscreteSeriesStatement`. On the way the file proves that the
premise also implies `HarrisDiscreteSeriesWeylParametrizationStatement` and
Kottwitz's archimedean factor identity `HarrisArchimedeanFactorStatement`. This
file proves these implications; it does not prove the premise.

## Sources

Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992): the packet is fixed by the central and
infinitesimal characters of the contragredient of the coefficient (§1, printed
p. 657), and its size is the number of cosets of the real Weyl group in the
complex one (printed p. 659). For Harris signature charts the norm-one group is
\(U(n-1,1)\) at the distinguished real place and the compact \(U(n)\) at the others
(Harris–Taylor, *The geometry and cohomology of some simple Shimura varieties*,
Lemma I.7.1(2); in the Library, `harrisNormOneMatrixChart`). Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit
determination of the characters*, Acta Math. 116 (1966), Theorem 16 (printed
p. 96), classifies the discrete series of
\(U(n-1,1)\) with a regular integral infinitesimal character: they are the
\(n = n!/(n-1)!\) cosets of the compact Weyl group \(S_{n-1}\times S_1\) in
\(S_n\). The file `HarrisOnePlaceDiscreteSeriesStatement.md` derives the
premise from that theorem.

## The proof

The proof assembles results of the Library; the steps follow the declarations
of the file.

1. `exists_harrisDistinguishedOnePlaceParameters`. Let the coefficient be
   irreducible with central character `χ`, and write
   `ξ = (coefficientDualLie D ρ).comp (normOneLieInclusion D C)` for the dual
   coefficient as a representation of the complexified norm-one Lie algebra. The
   theorem gives a weakly decreasing integral weight `wt` with the two
   hypotheses of the premise at the distinguished factor `d`. It takes a highest
   weight vector `f` and a weight `wt'` of the dual coefficient from
   `exists_harrisCoefficientDualIntegralHighestWeight`, and puts
   `wt = wt' d`.
   - Central character. The character
     `(harrisNormOneMatrixCentralCharacter D C hr χ⁻¹).comp
     (harrisMatrixDistinguishedCenterInclusion n d)` takes the scalar \(t\cdot 1\)
     of the distinguished factor, \(|t| = 1\), to \(t^{\sum_p wt(p)}\). The proof
     writes the central element through `harrisNormOneMatrixCenterEquiv_spec`
     and applies `inv_centralCharacter_eq_zpow_sum_harrisCoefficientDualHighestWeight`
     to the element whose component at `d` is \(t\cdot 1\) and whose other
     components are \(1\).
   - Infinitesimal character. Through
     `harrisFactorLieInclusion n d` and `harrisMatrixPlaceLie n Unit ()`, the
     centre of the enveloping algebra of \(\mathfrak{gl}_n(\mathbb C)\) acts on
     the whole dual coefficient by
     `VermaShifted.character n (fun p => (wt p.rev : ℂ))`. The composite is
     `harrisMatrixPlaceLie n I d` by
     `harrisFactorLieInclusion_comp_harrisMatrixPlaceLie`. Each central element
     acts by some scalar `c` (`exists_lift_coefficientDual_harrisMatrixPlace_eq_smul`),
     and on `f` by the Verma character
     (`harrisCoefficientDualMatrixLie_lowerVermaCharacter_apply`). Since `f` is
     nonzero, `c` is that character.
2. `nonempty_harrisWeylQuotient_equiv`. Two Weyl coset types
   `HarrisWeylQuotient j₁ hn` and `HarrisWeylQuotient j₂ hn` are in bijection,
   because both have `n` elements (`harrisWeylQuotientCard`).
3. `harrisDiscreteSeriesWeylParametrization_of_onePlace`. The premise implies
   `HarrisDiscreteSeriesWeylParametrizationStatement D C ρ`. Given the rank
   alternative, an irreducible coefficient, a Haar measure `μ` on the norm-one
   group and a central character `χ`, take the Haar measure `μ₁` on
   `HarrisUnitaryGroup n Unit ()` (it is locally compact by
   `locallyCompactSpace_harrisUnitaryGroup`). The bijection is the composite of
   - `harrisDistinguishedPacketComparison`, from `HarrisPacketClasses D C ρ μ χ` to
     the one-place classes `HarrisMatrixPacketClasses n Unit () μ₁ η₁ ξ₁`, where
     `η₁` and `ξ₁` are the restrictions of step 1 to the distinguished factor;
   - the premise, applied to `μ₁`, `η₁`, `ξ₁` and the weight of step 1, from those
     classes to `HarrisWeylQuotient () hn`;
   - step 2, from `HarrisWeylQuotient () hn` to `HarrisWeylQuotient d hn`.
   Here \(n > 0\) because the charts have rank greater than one
   (`C.rank_gt_one`).
4. `harrisArchimedeanFactor_of_onePlace`. The premise implies Kottwitz's
   archimedean factor identity `HarrisArchimedeanFactorStatement D C ρ`: apply
   `harrisArchimedeanFactorReduction` to the Weyl parametrization of step 3.
5. `harrisDiscreteSeriesPacketCount_of_onePlace`. The premise implies
   `HarrisDiscreteSeriesPacketCountStatement D C ρ`: the theorem
   `harrisArchimedeanFactorReduction` turns the Weyl parametrization of step 3
   into the count \(n\cdot c\), where \(c\) is Kottwitz's component count, and
   \(c = 1\) under the rank alternative (`harrisKottwitzComponentCount`).
6. `harrisOnePlacePacketCountReduction` is step 5 as a proof of
   `HarrisOnePlacePacketCountReductionStatement D C ρ`.

## Remarks

The one-place statement is used for one measure, one central character and one
coefficient, all fixed by `D`, `C`, `ρ` and `χ`; the premise is general in
these data, and only its instance at the distinguished factor is needed. The
measure `μ₁` is the Haar measure `Measure.haar`; the comparison of step 3 holds
for every Haar measure on `HarrisUnitaryGroup n Unit ()`, so the choice does not
matter.
