# Proof: a cusp form with nonvanishing `κ`-orbital integrals for unramified `κ`

The theorem `Langlands.BaseChange.kappaUnramifiedCuspidalTest` proves
`Langlands.BaseChange.KappaUnramifiedCuspidalTestStatement.{u}`. The statement and its
sources are described in the Markdown page of the module
`Langlands.BaseChange.KappaUnramifiedCuspidalTestStatement`. Those sources are
Deligne–Kazhdan–Vignéras (1984), A.2.c; Henniart (Ann. of Math. 123, 1986), 5.20; and
Waldspurger (Canad. J. Math. 43, 1991), Lemme III.1.

## Route

The proof is elementary and internal to the Library. It does not follow the sources' route
through cuspidal representations of `GL_n(F_q)` and their characters. In place of the character of
a cuspidal representation of `GL_n(F_q)` inflated to `GL_n(𝒪)`, it uses the explicit function

`f(x) = χ(res(ϖ⁻¹ (tr x − tr γ₀)))` for `x ∈ V = γ₀ + 𝔭 M_n(𝒪)`, and `f(x) = 0` otherwise.

Here `ϖ` is a uniformizer and `χ` a nontrivial additive character of the residue field. The
matrix `γ₀` is integral, and its reduction is invertible with irreducible characteristic
polynomial over the residue field. The open set of the statement is `U = V`. The proof uses the auxiliary lemma `Langlands.BushnellKutzko.SplitBlocks.coeff_zero_ne_zero_of_irreducible`: a monic irreducible polynomial
other than `X` has nonzero constant coefficient.

## Proof

Write `n = m + 1`. The proof equips `GL_n(F)` with its Borel σ-algebra and with the instances
`T2Space`, `LocallyCompactSpace` and `TotallyDisconnectedSpace` from
`Langlands.Group.GL.LocalFieldTopology`. It chooses:

- a uniformizer `ϖ` (`GeneralLinear.Iwasawa.exists_isUniformizingElement`);
- a nontrivial additive character `χ` of the finite residue field (`exists_addChar_ne_one`,
  module `Langlands.Representation.AffineGeneric.Kloosterman`);
- a monic irreducible polynomial `P` of degree `n` over the residue field with `P ≠ X`
  (`FiniteGeneralLinear.irreduciblePolynomialLabels_nonempty` and
  `FieldTheory.mem_irreduciblePolynomialLabels_iff`);
- a matrix `g ∈ GL_n` over the residue field with characteristic polynomial `P`
  (`exists_generalLinear_charpoly_eq`, module `Langlands.JacquetLanglands.RegularElliptic`). This
  needs `P.coeff 0 ≠ 0`, which holds by `Langlands.BushnellKutzko.SplitBlocks.coeff_zero_ne_zero_of_irreducible`;
- an integral matrix `γ₀` lifting `g` entrywise (`exists_resOf_eq`). Then `reduce γ₀ = g` has
  nonzero determinant and irreducible characteristic polynomial. By `valuation_det_eq_one`,
  `det γ₀ ≠ 0`.

The witnesses and their properties come from the following modules:

- The Schwartz–Bruhat function is `testFunction γ₀ ϖ χ`. It is locally constant and compactly
  supported by `isLocallyConstant_testFunction` and `hasCompactSupport_testFunction`
  (module `Langlands.BaseChange.ResidualTraceTest`).
- Vanishing constant terms: `hasVanishingConstantTerms_testFunction`
  (module `Langlands.BaseChange.ResidualTraceCuspidal`).
- `U = residualNbhd γ₀` is open (`isOpen_residualNbhd`) and contains `γ₀` as an element of
  `GL_n(F)`.
- For `γ ∈ U`: `γ` is regular elliptic by `isRegularElliptic_of_mem`, and `κ ∘ det` is trivial on
  its centralizer by `kappa_det_centralizer`. The `κ`-orbital integral is nonzero for all
  compatible measures by `kappaOrbitalIntegral_testFunction_ne_zero` (module
  `Langlands.BaseChange.ResidualTraceOrbital`).

As in the statement, the measurable structure on the quotient by the centralizer is the local
instance `leftQuotientMeasurableSpace`, with `leftQuotient_borelSpace`.
