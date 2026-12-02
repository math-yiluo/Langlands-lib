# Henniart's Corollaire 2.3: proof

Module `Langlands.Automorphic.AssociatedTemperedFactorProof`.

`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedTemperedFactor` proves
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedTemperedFactorStatement.{u, uV, uP, uQ, uE}`
(module `Langlands.Automorphic.AssociatedFactorStatement`) at all five independent
universe levels and with no hypothesis.

## Statement proved

Let `c` be an arithmetic class family, `E/F` a Galois extension of number fields with
`[CompactSpace (AdeleQuotient F)]`, and `ψ` a unitary additive character of the adeles
of `F` that is trivial on `F`. Let `S`, `S'` be finite-dimensional complex
representations of the relative Weil group `RelativeWeilGroup c F E`, weakly associated
(`IsWeaklyAssociatedClass`) with the classes of actual cuspidal realizations `T`, `T'`.
Let `P`, `P'` be spectral presentations of `T`, `T'`, and `v` a finite place of `F` at
which the local components `Π_v`, `Π'_v` of `P`, `P'` are irreducible and admissible and
their actions are tempered for the canonical topological data of `padicField v`. Let `w`
be a place of `E` above `v`, `e` a reciprocity candidate and `ι` a map with
`IsLocalRelativeWeilMap v w.1 e ι` such that `localComponent S ι` and
`localComponent S' ι` are unitary, and let `ψ_v` be the canonical finite additive
component of `ψ` at `v`. Then
`IsPairFactorMatch (padicField v) ψ_v Π_v Π'_v (localPairClass S ι) (localPairClass S' ι)
(localPairClass S.dual ι) (localPairClass S'.dual ι)` holds:

- `L(Π_v × Π'_v) = L(S_v ⊗ S'_v)`;
- `L(Π_v^∨ × Π'^∨_v) = L(S_v^∨ ⊗ S'^∨_v)` for all smooth dual classes of `Π_v`, `Π'_v`;
- `ε(Π_v × Π'_v, ψ_v) = ε(S_v ⊗ S'_v, ψ_v)` for every local-constant system.

No continuity, irreducibility or global unitarity of `S`, `S'`, no genericity of the
local factors, and no fixed presentation, local map or local-constant system is assumed
beyond the hypotheses of the published statement.

## Sources

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
  p-adique*, Invent. Math. 139 (2000), 439–455, §2.3, Théorème 2.3 and Corollaire 2.3,
  printed pp.444–445 (registered `henniart-2000-simple-proof`).
- G. Henniart, *On the local Langlands conjecture for GL(n): the cyclic case*, Ann. of
  Math. 123 (1986), Theorem 4.1, Lemma 4.4, Proposition 4.5 and its Corollary, printed
  pp.157–162 (registered `henniart-1986-cyclic`).

## Proof

The proof is a composition of theorems of the Library, in three steps. It follows the
source: Corollaire 2.3 is deduced from the gamma comparison of Théorème 2.3 by the
separation argument of Henniart (1986), Lemma 4.4 and Proposition 4.5.

1. **Global functional equation.**
   `Langlands.Global.cuspidalPairFunctionalEquationFactorization` (module
   `Langlands.Global.Factors.CuspidalPairPoleFactorizationReduction`) applied to
   `Langlands.Global.RankinSelbergGlobal.archimedeanFactorization` (module
   `Langlands.Global.RankinSelberg.ArchimedeanFactorizationProof`) gives the completed
   global Rankin–Selberg functional equation of actual cuspidal pairs,
   `Langlands.Global.CuspidalPairGlobalFunctionalEquationStatement.{u, u}`.
2. **Théorème 2.3.**
   `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedGamma_of_inputs`
   (module `Langlands.Automorphic.AssociatedGammaFinal`) applied to that equation and
   to the stable comparison under highly ramified twists,
   `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.stableTwistPairGammaMatchStatement`
   (module `Langlands.Automorphic.StableTwistGammaMatchProof`), gives
   `AssociatedGammaStatement.{u, uV, uP, uQ, uE}`: in the situation above, without the
   temperedness and unitarity hypotheses, the pair gamma factors of `(Π_v, Π'_v)` and
   of `(S_v, S'_v)` agree for every local-constant system.
3. **Separation.**
   `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedTemperedFactor_of_gamma_and_existence`
   (module `Langlands.Automorphic.AssociatedTemperedAssembly`) applied to
   - the gamma comparison of step 2,
   - `Langlands.LocalClassField.commonClosureReciprocityExistence` (module
     `Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof`), the existence of
     a normalized reciprocity family over every p-adic field, and
   - `Langlands.LocalFactor.NonabelianSystem.exists_system` (module
     `Langlands.LocalFactor.NonabelianSystemExistsProof`), the existence of a
     local-constant system for every normalized reciprocity family,

   gives the target. Inside that assembly, temperedness of `Π_v`, `Π'_v` yields the
   certified automorphic pole regions
   (`Langlands.Global.FactorSeparation.certifiedAutomorphicPoleRegions_of_tempered`,
   module `Langlands.Global.Factors.TemperedPoleRegions`), unitarity of `S ∘ ι`,
   `S' ∘ ι` yields the absence of a reflected common zero on the Weil side, and
   `isPairFactorMatch_localPairClass_of_unitary_gamma` (module
   `Langlands.Automorphic.AssociatedTemperedLocalProof`) separates the L-polynomials
   and the epsilon factor from the common gamma factors. One local-constant system,
   chosen from the two existence theorems, serves the L-factor equalities; the epsilon
   equality is obtained for every supplied system.

## Universes

The five universe levels of the target are those of the number fields (`u`), the
carriers of `S`, `S'` (`uV`), the presentation witnessing weak association (`uP`), the
compared presentations `P`, `P'` (`uQ`) and the local-constant systems (`uE`). The
functional equation of step 1 is used at the pair `(u, u)`; the theorems of steps 2
and 3 are universe polymorphic in all five levels, so the proof does not restrict any
of them.

## Theorems used

- `Langlands.Global.cuspidalPairFunctionalEquationFactorization`
- `Langlands.Global.RankinSelbergGlobal.archimedeanFactorization`
- `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedGamma_of_inputs`
- `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.stableTwistPairGammaMatchStatement`
- `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedTemperedFactor_of_gamma_and_existence`
- `Langlands.LocalClassField.commonClosureReciprocityExistence`
- `Langlands.LocalFactor.NonabelianSystem.exists_system`

The local Langlands correspondence is not used: the comparison rests on the global
functional equations, the stability of gamma factors under highly ramified twists, the
principal-series comparison and the separation of factors.

The theorem `associatedTemperedFactor` uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
