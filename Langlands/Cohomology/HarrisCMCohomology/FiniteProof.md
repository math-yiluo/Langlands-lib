# Finiteness of geometric CM torsion cohomology: proof

The module `Langlands.Cohomology.HarrisCMCohomology.FiniteProof` proves the
proposition `Langlands.Cohomology.HarrisCMCohomology.HarrisCMCohomologyFiniteStatement`
of the module `Langlands.Cohomology.HarrisCMCohomology.Statement` as the theorem

```lean
theorem Langlands.Cohomology.HarrisCMCohomology.harrisCMCohomologyFinite :
    HarrisCMCohomologyFiniteStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
```

for every choice of the binders. Its binders are those of the statement, in the
same order and at universe zero; the page of
`Langlands.Cohomology.HarrisCMCohomology.Statement` lists them. Every premise
among them (the named premises `preservation` to `htor`, the representability
premise `q`, the premises `existence`, `geometry` and the coarse rigidity
`hRigid`) stays a hypothesis of the theorem, exactly as in the statement.

In words: write `F̄ = AlgebraicClosure F`, `X̄_U = X_U ×_{Spec F} Spec F̄`
for the geometric CM level, `R = HarrisCoefficientIntegers K p` and `B_r` for
the `r`-th stage of the original stable-lattice torsion coefficient system
pulled back to `X̄_U`. Then every étale cohomology module `H^d(X̄_U, B_r)` is
finite.

The axioms reported by Lean's axiom inspection of the theorem are `propext`,
`Classical.choice` and `Quot.sound`.

## Source

The mathematical input is SGA 4, Exposé XIV (M. Artin), Corollaire 1.2
(SGA 4 Tome 3, Lecture Notes in Mathematics 305, 1973, printed p. 145): for a
scheme proper over a separably closed field and a constructible torsion sheaf
on it, every étale cohomology group is finite. Harris uses the finiteness of
these cohomology modules in the proof of Proposition 4.10 of *Galois
properties of cohomological automorphic forms on GL(n)* (1999), printed
p. 312; the page of `Langlands.Cohomology.HarrisCMCohomology.Statement`
describes the argument in full.

## Lean proof

The proof is one term combining five Library theorems.

1. `harrisCMCohomologyFinite_of_properEtaleFiniteness` (module
   `Langlands.Cohomology.HarrisCMCohomology.FinitenessReduction`) proves the
   target from `ProperEtaleFinitenessStatement f R` for the structure morphism
   `f = ((cmGeometricOverTower … q).obj U).hom : X̄_U ⟶ Spec F̄` and
   `R = HarrisCoefficientIntegers K p`. It shows that every stage `B_r` is
   finite locally constant and applies that statement to `B_r` in each
   degree. The properness of `f` is the instance `cmGeometricOverTower_isProper`
   (module `Langlands.Shimura.PEL.HarrisTaylorCMGeometricProjective`), and `F̄`
   is separably closed by Mathlib's instance for algebraically closed fields.
2. `properEtaleFiniteness_of_statements` (module
   `Langlands.Cohomology.EtaleFiniteness.ProperReduction`) proves
   `ProperEtaleFinitenessStatement f R` for every proper `f : X ⟶ Spec K`, `K`
   separably closed, and every commutative ring `R`, all in one universe,
   from three statements, each quantified over all its parameters. The proof
   supplies them as follows.
3. The comparison `EtaleModuleAbelianCohomologyStatement X R`, for every
   quasi-compact quasi-separated `X` and every `R`, is
   `etaleModuleAbelianCohomology` (module
   `Langlands.Cohomology.EtaleFiniteness.ModuleAbelianProof`; The Stacks
   Project, Lemma 21.12.4, Tag 03FD).
4. `ProperConstantPrimeEtaleFinitenessStatement g ℓ`, finiteness of
   `H^q(Y, ℤ/ℓ)` for `g : Y ⟶ Spec k` proper over an algebraically closed
   field and `ℓ` a prime invertible in `k`, is
   `properConstantPrimeEtaleFiniteness g ℓ` (module
   `Langlands.Cohomology.EtaleFiniteness.ConstantPrimeProof`).
5. `ProperConstantCharEtaleFinitenessStatement g p`, the same finiteness for
   `p` the characteristic of `k`, is `properConstantCharEtaleFiniteness g p`
   (module `Langlands.Cohomology.EtaleFiniteness.ConstantCharProof`).

The second and third arguments of `properEtaleFiniteness_of_statements` are
written as functions that take the field, its instances, the scheme, the
proper morphism `g`, its properness instance, the prime and the prime (and
characteristic) instances, and return the theorem of step 4 or 5 for `g` and
the prime. The remaining two arguments, the morphism `f` and the ring `R`, are
found by unification with the hypothesis of step 1, at universe zero.

## Scope

The module adds one theorem and no definitions or instances, and it changes no
existing module. It proves only the finiteness statement; it does not prove
`HarrisCMGaloisCohomologySmoothStatement` of the same statement module.
