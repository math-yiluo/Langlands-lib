# Kummer lines, the Gauss line and their Fourier transforms: proof

Module `Langlands.Correspondence.Laumon.TameFourierProof`. The theorem
`Langlands.Henniart.Laumon.kummerGaussFourier` proves
`Langlands.Henniart.Laumon.KummerGaussFourierStatement` (module
`Langlands.Correspondence.Laumon.TameFourier`) at its universe
parameter `u`.

## The statement

Let \(k\) be a finite field, \(\ell\) a prime different from the
characteristic of \(k\), \(n>0\) an integer, \(\zeta_0\) a primitive
\(n\)-th root of unity in \(k\), \(\chi\) a character of
\(\mathbf Z/n\) and \(\psi\) a nontrivial additive character of \(k\),
both with values in the algebraic closure \(E\) of \(\mathbf Q_\ell\).
Write \(j\) for the inclusion of the punctured line in the affine line
\(A\) over \(k\), \(\mathcal K_\chi\) for the Kummer line `kummerLine`
on the punctured line, \(G(\chi,\psi)\) for the Gauss line `gaussLine`
on \(\operatorname{Spec}k\), and \(\bar k\) for the algebraic closure
of \(k\). The statement has seven clauses. The first five are asserted
under the further hypothesis `χ ≠ 1`; the last two do not involve
\(\chi\).

1. \(\mathcal K_\chi\) in degree zero is a bounded constructible
   complex on the punctured line.
2. \(\mathcal K_{\chi^{-1}}\) in degree zero is a bounded constructible
   complex on the punctured line.
3. There is an isomorphism \(Rj_*\mathcal K_\chi\simeq j_!\mathcal
   K_\chi\) on \(A\), with \(j_!\) the compact pushforward for the
   compactification of \(j\) with identity proper part.
4. The derived pullback of \(G(\chi,\psi)\) to
   \(\operatorname{Spec}\bar k\) is isomorphic to the regular module in
   degree zero.
5. There is an isomorphism between the ambient arithmetic Fourier
   transform of \(j_!\mathcal K_\chi[1]\) and the tensor product of
   \(j_!\mathcal K_{\chi^{-1}}[1]\) with the derived pullback of
   \(G(\chi,\psi)\) to the line.
6. The bounded constructible arithmetic Fourier transform of the
   pushforward of the unit along the rational origin is isomorphic to
   the unit shifted by one.
7. The bounded constructible arithmetic Fourier transform of the unit
   is isomorphic to the pushforward along the rational origin of the
   Tate twist `boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-1)`.

## The proof

After introducing the data and the hypothesis `ψ ≠ 1`, the proof
splits the statement into its clauses and closes each one with a
declaration of the Library. The hypotheses each declaration takes
beyond the standing ones (finite \(k\), \(\ell\) different from the
characteristic, \(n>0\), the primitive root \(\zeta_0\)) are listed.

- Clauses 1 and 2: the membership proofs of
  `boundedConstructibleKummerLine k ℓ n hζ₀ χ` and of
  `boundedConstructibleKummerLine k ℓ n hζ₀ χ⁻¹` (module
  `ArithmeticKummerHomothety`). This object of the bounded
  constructible subcategory has underlying complex \(\mathcal K_\chi\)
  in degree zero by definition; it is bounded constructible because the
  Kummer line is a locally free module object
  (`isLocallyFree_kummerLine`). No hypothesis on \(\chi\) is used.
- Clause 3: `arithmeticKummerCleanIso k ℓ n hζ₀ χ hχ` (module
  `ArithmeticKummerClean`), which takes `χ ≠ 1`. The restriction to the
  origin of \(Rj_*\mathcal K_\chi\) vanishes for nontrivial \(\chi\),
  and the open–closed localization triangle then identifies
  \(Rj_*\mathcal K_\chi\) with the extension by zero.
- Clause 4: `nonempty_gaussLine_geometric_iso k ℓ n hζ₀ χ ψ hψ hχ`
  (module `ArithmeticGaussRank`), which takes `ψ ≠ 1` and `χ ≠ 1`. The
  product of the geometric Gauss lines of \(\chi^{-1}\) and \(\chi\) is
  the unit, so each is a shift of the unit, and a degree bound shows
  that both shifts are zero.
- Clause 5: `arithmeticKummerFourierIso k ℓ n hζ₀ χ ψ hχ` (module
  `ArithmeticKummerFourierFormula`), which takes `χ ≠ 1` and holds for
  every \(\psi\). The transform vanishes at the origin of the dual
  line, and on the punctured dual line the homothety change of
  variables identifies it with the Kummer line of \(\chi^{-1}\)
  tensored with the Gauss line.
- Clause 6: `arithmeticFourier_punctual k ℓ ψ` (module
  `ArithmeticFourierOrigin`), which holds for every \(\psi\). It is
  obtained by base change along the origin, the triviality of the
  Fourier kernel on \(\{0\}\times A\) and the projection formula.
- Clause 7: `arithmeticFourier_constant k ℓ ψ hψ` (module
  `ArithmeticFourierConstantFormula`), which takes `ψ ≠ 1`. The
  transform of the unit vanishes on the punctured dual line, and its
  fibre at the origin is \(E(-1)[-1]\).

Each of these modules has a page that describes its proof.

## Sources

The page of the statement, `TameFourier.md`, gives its sources: Laumon
1987, Remarque (1.1.3.7), p. 140, Lemme (1.4.3.1) and Proposition
(1.4.3.2)(i) and (iii), pp. 149–150, for the clauses about a
nontrivial \(\chi\), and (1.2.3.1), p. 144, and Proposition (1.2.2.2),
p. 142, for the punctual and constant formulas. The page of each module
named above states which result of that paper its declaration
corresponds to and describes the route of its proof. In particular the
proof of clause 4 does not follow the paper, which quotes SGA 4½,
*Sommes trigonométriques*, (4.3)(i) for the rank of the Gauss line: the
module `ArithmeticGaussRank` uses the product formula for the Gauss
lines of \(\chi\) and \(\chi^{-1}\) instead of a computation of the
cohomology of \(\mathcal K_\chi\otimes\mathcal L_\psi\).
