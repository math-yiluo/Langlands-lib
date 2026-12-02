# Finiteness of étale cohomology of proper schemes with finite locally constant coefficients: proof

The module `Langlands.Cohomology.EtaleFiniteness.ProperProof` proves the proposition
`Langlands.Cohomology.ProperEtaleFinitenessStatement` of the module
`Langlands.Cohomology.EtaleFiniteness.ProperStatement`. Its theorem
`Langlands.Cohomology.properEtaleFiniteness` has the statement's binders
(`{K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
[IsProper f] (R : Type u) [CommRing R]`), the single universe parameter `u`, no further
hypotheses, and type `ProperEtaleFinitenessStatement f R`: every finite locally constant étale
sheaf `T` of `R`-modules on `X` (`IsFiniteLocallyConstantEtaleSheaf T`) has finite cohomology
groups `(EtaleDerivedSections.cohomology X R q).obj T` for all `q : ℕ`.

Its axioms, as reported by Lean's axiom inspection of the theorem, are `propext`,
`Classical.choice` and `Quot.sound`.

## Source

Michael Artin, SGA 4, Tome 3, Exposé XIV, *Théorème de finitude pour un morphisme propre;
dimension cohomologique des schémas algébriques affines*, Corollaire 1.2, printed p. 145
(PDF p. 148), in the 1973 original scan of SGA 4 Tome 3, Lecture Notes in Mathematics 305
(registered source ID `sga4-1973-tome3-deligne-xvii-original-scan`): for \(X\) proper over the
spectrum of a separably closed field and \(F\) a constructible torsion abelian sheaf on \(X\),
every \(H^q(X, F)\) is finite. The theorem of this module is the case of a finite locally
constant sheaf of modules over a commutative ring \(R\), with no condition prime to the
characteristic; the page of `Langlands.Cohomology.EtaleFiniteness.ProperStatement` explains
how the proposition specializes the corollary.

## The implemented proof

The proof is one application of
`Langlands.Cohomology.properEtaleFiniteness_of_statements` (module
`Langlands.Cohomology.EtaleFiniteness.ProperReduction`), which derives
`ProperEtaleFinitenessStatement f R` from three propositions, each assumed in universe `u` for
all objects of the indicated kind. The three arguments are the theorems of the Library that prove
these propositions:

1. **Module and abelian cohomology.** For every quasi-compact quasi-separated scheme `Y` and
   every commutative ring `S`, `EtaleModuleAbelianCohomologyStatement Y S` holds by
   `Langlands.Cohomology.etaleModuleAbelianCohomology Y S` (module
   `Langlands.Cohomology.EtaleFiniteness.ModuleAbelianProof`): the cohomology of an étale sheaf
   of `S`-modules is, as an abelian group, Mathlib's `Sheaf.H` of its underlying abelian sheaf
   lifted to `AddCommGrpCat.{u + 1}`.
2. **Constant coefficients `ℤ/ℓ`, `ℓ` invertible.** For every algebraically closed field `k`,
   every proper `g : Y ⟶ Spec k` and every prime `ℓ`,
   `ProperConstantPrimeEtaleFinitenessStatement g ℓ` holds by
   `Langlands.Cohomology.properConstantPrimeEtaleFiniteness g ℓ` (module
   `Langlands.Cohomology.EtaleFiniteness.ConstantPrimeProof`).
3. **Constant coefficients `ℤ/p` in characteristic `p`.** For every algebraically closed field
   `k` of characteristic `p`, every proper `g : Y ⟶ Spec k`,
   `ProperConstantCharEtaleFinitenessStatement g p` holds by
   `Langlands.Cohomology.properConstantCharEtaleFiniteness g p` (module
   `Langlands.Cohomology.EtaleFiniteness.ConstantCharProof`).

The page of `Langlands.Cohomology.EtaleFiniteness.ProperReduction` describes how the reduction
uses these inputs: a finite locally constant sheaf of `R`-modules is killed by a nonzero integer
`N`, and its underlying abelian sheaf is that of a constructible sheaf of `ℤ/N`-modules; the
comparison of item 1 identifies the cohomology of `T` with `Sheaf.H` of that abelian sheaf;
constructible sheaves embed into finite pushforwards of finite constant sheaves, so long exact
sequences and induction on the degree reduce finiteness to finite constant sheaves on schemes
proper over `K`; finite abelian groups reduce to `ℤ/ℓ`; the separably closed field `K` is
replaced by its algebraic closure; and items 2 and 3 cover the two cases `(ℓ : k) ≠ 0` and
`(ℓ : k) = 0`.
