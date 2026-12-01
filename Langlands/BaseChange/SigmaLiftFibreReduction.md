# The fibre of a σ-lift on essentially discrete series from finite elliptic trace separation

The module `Langlands.BaseChange.SigmaLiftFibreReduction` proves that the fibre statement
`SigmaLiftFibreStatement` (the essentially square-integrable case of Henniart–Lemaire 2011,
II.4.8, Lemme (2)) follows from finite elliptic trace separation, the Library statement
`EllipticDiscreteTraceSeparationStatement`. The module does not prove that statement, so it does
not prove the fibre statement.

## The reduction statement

```lean
def SigmaLiftFibreReductionStatement.{u₁, v₁, uV₁, uV'₁, uW₁} : Prop :=
  EllipticDiscreteTraceSeparationStatement.{u₁, u₁, max uV₁ uV'₁, uV'₁} →
    SigmaLiftFibreStatement.{u₁, v₁, uV₁, uV'₁, uW₁}

theorem sigmaLiftFibre_of_ellipticTraceSeparation :
    SigmaLiftFibreReductionStatement.{u, v, uV, uV', uW}
```

The universes are those of `SigmaLiftFibreStatement`: `u` for `F`, `v` for `E`, and `uV`, `uV'`,
`uW` for the spaces of `π`, `π'` and `τ`. Separation is used once, through
`ellipticTwistRigidity_of_separation` (module `Langlands.BaseChange.EllipticTwistRigidity`), for
the pair `(π, π')`. In that use the finite index type lies in the universe `u` of `F`, the
carriers of the family are lifted to `max uV uV'`, and the compared representation `π'` keeps
its space in `uV'`. These are the universe parameters of the premise.

`EllipticDiscreteTraceSeparationStatement` (module of the same name) says: for irreducible
admissible essentially square-integrable representations of `GL_n(F)`, `0 < n`, `F` a
nonarchimedean local field of characteristic zero, if the trace of `π` is a fixed linear
combination of the traces of a finite family `ρ i` on all regular elliptic tests, then `π` is
equivalent to some `ρ i`. Its Markdown derives it from the elliptic orthogonality relations.

## `sigmaLiftFibre_rankZero`

In rank `0`, the group `GL_0(F)` is trivial. Two irreducible representations of it have
one-dimensional spaces (`Whittaker.MirabolicRigidity.nonempty_linearEquiv_of_subsingleton`), and
any linear equivalence between them intertwines the trivial actions
(`Whittaker.MirabolicRigidity.equivOfSubsingleton`). So `π' ≅ (1 ∘ det) ⊗ π`.

## The proof of `sigmaLiftFibre_of_ellipticTraceSeparation`

Fix the data of `SigmaLiftFibreStatement`: a cyclic extension `E/F` with generator `σ` of order
`l` (`IsCyclicAlgebra σ l`), irreducible admissible essentially square-integrable `π` and `π'`
of `GL_n(F)`, an irreducible admissible `τ` of `GL_n(E)`, σ-intertwiners `A`, `A'` of `τ` and
constants `c`, `c'` with `IsSigmaLift σ l π hπ τ hτ A c` and `IsSigmaLift σ l π' hπ' τ hτ A' c'`.
The required character is `κ : Fˣ →* ℂˣ` trivial on the norms `N_{E/F}(x)`, `x ∈ Eˣ`, with
`π' ≅ (κ ∘ det) ⊗ π`.

If `n = 0`, `κ = 1` works by `sigmaLiftFibre_rankZero`. Otherwise `0 < n`. Put the Borel
σ-algebras on `GL_n(F)` and `GL_n(E)`, let `μF` and `μE` be Haar measures, and let
`N = (Units.map (Algebra.norm F : E →* F)).range`. By
`IsCyclicAlgebra.normRange_isOpen_finiteIndex` (local class field theory), `N` is open and of
finite index in `Fˣ`.

1. *Schur.* `SigmaIntertwiner.exists_smul_toLinearMap` (module
   `Langlands.BaseChange.CommonShintaniLiftNonvanishing`, Schur's lemma for the irreducible
   admissible `τ`) gives `s ≠ 0` with `A' = s • A`. Put `t = s c / c'`; this is defined since
   the constant `c'` of a σ-lift is nonzero.
2. *Proportional characters on the elliptic norms.* Let `f` be a test function on `GL_n(F)`
   supported in the regular elliptic set (`IsEllipticSupported f`) with `det g ∈ N` whenever
   `f g ≠ 0`. By the elliptic norm criterion (`ellipticNormCriterion`), every `g` with
   `f g ≠ 0` is a norm, so the orbital integrals of `f` vanish at every regular semisimple
   non-norm (`vanishesOffNorms_of_isNorm_support`). The second half of regular transfer
   (`regularTransfer`, Henniart–Lemaire I.2.5) gives a test function `φ` on `GL_n(E)`
   concordant with `f` for `μF` and `μE`. The two σ-lift identities give
   `Θ^A_τ(φ) = c Θ_π(f)` and `Θ^{A'}_τ(φ) = c' Θ_{π'}(f)`, and `twistedDistribution_smul` gives
   `Θ^{A'}_τ(φ) = s Θ^A_τ(φ)`. Cancelling `c' ≠ 0` gives `Θ_{π'}(f) = t Θ_π(f)`.
3. *Conclusion.* The second component of `ellipticTwistRigidity_of_separation`, applied to the
   premise, `H = N`, `μF`, the pair `(π, π')` and the factor `t` of step 2, gives
   `κ : Fˣ →* ℂˣ` with `κ x = 1` for `x ∈ N` and `π' ≅ (κ ∘ det) ⊗ π`. Every norm
   `N_{E/F}(x)` lies in `N`, so `κ` is trivial on norms.

`ellipticTwistRigidity_of_separation` carries the averaging step: its proof writes the indicator
of `{g : det g ∈ N}` as the average over the characters of the finite group `Fˣ/N` composed with
the determinant, turns the identity of step 2 into one between the sums of the traces of the
twists of `π'` and of `π` on all regular elliptic tests, collects the self-twists of `π'` and
applies separation to the remaining finite family.

The proof uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Comparison with Henniart–Lemaire

Henniart–Lemaire's proof of Lemme II.4.8 (2) (printed pp. 90–91, PDF pp. 98–99) works with
character functions: the identity "à la Shintani" (II.2.9) relates the characters of `π` and
`π'` to the twisted character of the common lift on the elliptic norms, and formula (3), the
average over the characters of `Fˣ/N_{E/F}(Eˣ)`, together with the elliptic orthogonality
relations (II.4.8, formulas (1)–(2)) gives `π' ≅ κπ`. The proof here works with distributions.
Regular transfer (I.2.5, Proposition (2)) and the σ-lift identities (II.2.7, Définition) give
the proportionality of `Θ_π` and `Θ_{π'}` on the tests supported in the elliptic norms directly,
so the identity "à la Shintani" (`SigmaLiftCharacterIdentityStatement`) is not used. The
orthogonality relations enter only through `EllipticDiscreteTraceSeparationStatement`. The
elliptic norm criterion (I.6.12, printed p. 53) identifies the elliptic norms with the regular
elliptic elements of norm determinant.

The inputs of the proof are local theorems of the Library named above and the separation
statement.

## Source

Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011): I.2.5, Proposition, printed p. 18; I.6.12,
printed p. 53; II.2.7, Définition, printed p. 67; II.4.8, formula (3), Lemme (2) and its proof,
printed pp. 90–91 (PDF pp. 98–99). Literature ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
`7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
