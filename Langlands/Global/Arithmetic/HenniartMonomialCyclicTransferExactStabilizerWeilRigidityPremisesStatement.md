# The spaced monomial cyclic transfer from its named premises

`Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerWeilRigidityPremisesStatement.{uK, uW, uP}`
is a proposition definition in the module
`Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerWeilRigidityPremisesStatement`.
It is an implication. Its ten premises are published proposition definitions that
state results of the literature. Its conclusion is
`HenniartMonomialCyclicTransferExactStabilizerStatement.{uK, uW, uP}` (module
`Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerStatement`).
That conclusion is the cyclic transfer of Henniart's monomial associations, for Hecke
characters carrying the spaced exact-stabilizer datum of Harris 1998, Proposition 4.8.
The module states the implication and proves nothing.

The premises come in a fixed curried order, listed below. Number fields are taken in
`Type`, so every field universe of a premise is `0`. Automorphic spectral presentations
live in `uP`, the carriers of Weil-group representations in `uW`, and the `p`-adic field
of the Proposition 4.8 datum in `uK`. The three universes are independent, and the
inspected level parameters are `[uK, uW, uP]`.

## The premises

Premises 1–8 are inputs of Harris's Proposition 4.8, in the form that the induction of
Harris 1998, §4 takes when its global input is Theorem 1.2 with multiplicity, for totally
complex (TC) base fields where the Library has such a form. Premise 9 is the joint rank
induction of Arthur–Clozel 1989, Chapter III, §4. Premise 10 formalizes, for relative Weil
groups, the variant of the Chebotarev density theorem that Henniart 2000, §2.2 invokes.

1. `Harris.Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement.{uK, uP}`
   (module `Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement`): the
   singleton branch of the induction for Proposition 4.8. In this branch the Mackey
   decomposition has one double coset, and the branch builds a parameter solution of a
   valid spaced exact-stabilizer problem from solutions of its children. The statement is
   itself an implication from seven inputs: Theorem 1.2 with multiplicity, TC cuspidal
   spectral rigidity, TC isobaric invariance, B1 TC, restricted B5 TC, restricted B7
   and the TC complex-parameter bridge. Source: Harris 1998, proof of Proposition 4.8,
   printed pp. 202–203; Henniart 2001, §§5.8–5.12, printed pp. 180–182.
2. `Langlands.GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement.{0, uP, uP}`
   (module `Langlands.Galois.Harris1998MultiplicityStatement`): Theorem 1.2 of Harris 1998,
   in the form with multiplicity of Henniart 2001, §5.5, printed pp. 178–179, specialized by
   three added hypotheses. Henniart states the theorem as essentially due to Clozel, using
   the work of Kottwitz: let `E = E₀ K₀` be a CM field with `E₀` totally real and `K₀`
   imaginary quadratic; a cuspidal representation `Π` of `GL_n(𝔸_E)` that is conjugate
   self-dual, regular algebraic, and a discrete series at some finite place of residue
   characteristic split in `K₀` has, for some `a ≥ 1`, a semisimple `ℓ`-adic Galois
   representation `Σ` of dimension `an` with `L(Σ_v, s) = L(Π_v, s + (n − 1)/2)^a` at
   almost every finite place `v`. The imported statement is a specialization: it applies at
   rank `n ≥ 2`, with `[E₀ : ℚ]` even, with regular highest weight at infinity (the weights
   at each complex embedding at distance at least `2` from one another), and with a
   supercuspidal local component at a finite place `v` whose residue characteristic splits
   in `K₀`. For every prime `ℓ` and every isomorphism `ℂ ≅ ℚ̄_ℓ` it gives `a ≥ 1` and a
   continuous semisimple representation of dimension `an` with the same cofinite Euler
   identity, with exponent `a` and the shift `(n − 1)/2`.
3. `Langlands.Automorphic.Unramified.CyclicRegularInductionTCStatement.{0, 0, uP, uP}`
   (input B2; module `Langlands.Automorphic.Unramified.CyclicTransferInputsTCStatement`):
   for a cyclic extension `E/F` of arbitrary degree `ℓ` over a totally complex base `F`,
   with a generator `σ` of `Gal(E/F)` and a Hecke character `η` of `F` with norm kernel, a
   cuspidal class `π_E` of `GL_n` over `E` with unitary central character that is isomorphic
   to none of its conjugates by `σ^i`, `0 < i < ℓ`, is weakly automorphically induced to a
   cuspidal class of `GL_{nℓ}` over `F`. That class is the only cuspidal class weakly induced
   from `π_E`, and it is isomorphic to its twist by `η`. Source: Arthur–Clozel 1989,
   Chapter III, Theorem 6.2 (cyclic extensions of any degree), printed pp. 215–217, and
   Lemma 6.4, printed pp. 217–218.
4. `Langlands.Automorphic.Unramified.CyclicRegularOrbitLiftTCStatement.{0, 0, uP, uP}`
   (input B3; same module): for the same data (a cyclic extension of arbitrary degree `ℓ`
   over a totally complex base, a generator `σ`, a norm-kernel character `η`, and a cuspidal
   class `π_E` of `GL_n` over `E` with unitary central character isomorphic to none of its
   proper conjugates), the isobaric sum `π_E ⊞ π_E^σ ⊞ ⋯ ⊞ π_E^{σ^{ℓ−1}}` is the weak base
   change of exactly one unitary isobaric datum over `F`. That datum is a cuspidal class `c`
   of `GL_{nℓ}` with `c ≅ c ⊗ η`. Source: Arthur–Clozel 1989, Chapter III, Lemma 6.4,
   printed pp. 217–218, with Theorem 4.2(e), printed p. 202, in prime degree.
5. `Langlands.Automorphic.Unramified.CyclicStableDescentTCStatement.{0, 0, uP, uP}`
   (input B1; same module): for a cyclic extension `E/F` of arbitrary degree `ℓ` over a
   totally complex base, with a generator `σ` and a norm-kernel character `η`, a
   `σ`-stable cuspidal class `Π` over `E` with unitary central character is the weak base
   change of a cuspidal class `c` over `F`. The classes of which `Π` is the weak base change
   are exactly the twists `c ⊗ η^i`, `0 ≤ i < ℓ`, and these `ℓ` twists are pairwise
   distinct. Source: Arthur–Clozel 1989, Chapter III, Lemma 6.3, printed p. 217, with
   Theorem 4.2(d), printed p. 202, in prime degree, and with the fibre statement
   Theorem 3.1, printed p. 201.
6. `Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement.{0, 0, uP, uP}`
   (restricted B5; module
   `Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalStatement`):
   supercuspidality descends from a cuspidal weak base change that is supercuspidal at two
   non-split places. It is a derived global input, meant to be proved with the twisted
   simple trace formula. Sources: Arthur–Clozel 1989, Chapter I, Lemmas 2.5, 2.8, 2.11,
   2.12, Corollary 2.10 and Theorem 6.2(b), and Chapter III, Theorems 3.1 and 4.2;
   Henniart–Lemaire 2011, II.6.11.
7. `Langlands.Automorphic.Unramified.TowerBaseChangeHeckeComponentTCStatement.{0, 0, uP, uP}`
   (input B6; module `Langlands.Automorphic.Unramified.TowerBaseChangeHeckeComponentStatement`):
   local components distinguished by terminal Hecke families through a prime cyclic tower.
   It rests on Arthur–Clozel 1989, Chapter III, 4.1, Theorem 4.2(c) and Theorem 5.1,
   printed pp. 202 and 212, and Chapter I, Theorem 6.2, printed p. 51.
8. `Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uP, uP}`
   (restricted B7; module of the same name): the parameters at complex places of unitary
   cuspidal cyclic weak transfers that are supercuspidal at an auxiliary conjugate pair,
   for base change and for automorphic induction. It rests on Arthur–Clozel 1989,
   Chapter III, Definitions 1.2 and 4.1, Theorem 4.2(b), (c), (e) and Theorem 5.1,
   printed pp. 199, 202 and 212–213.
9. `Langlands.Automorphic.Unramified.CyclicPrimeJointRankInductionStatement.{0, 0, uP, uP}`
   (module `Langlands.Automorphic.Unramified.CyclicPrimeJointRankInductionStatement`):
   for a cyclic extension of prime degree, going up (cuspidal lifts) and going down
   (cuspidal descents) at every positive rank. Source: Arthur–Clozel 1989, Chapter III,
   Theorem 4.2(a), (b), (d), (e), printed p. 202, and its proof, printed pp. 203–210.
10. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.WeakEquivalenceRigidityStatement.{0, uW, uW}`
    (module `Langlands.Automorphic.AssociatedUniquenessStatement`): for the relative Weil
    group `W_{E/F}` of an arithmetic fundamental class, two continuous semisimple complex
    representations that are weakly equivalent (at almost every finite place both are
    unramified with one common Euler polynomial) are equivalent. This direct comparison of
    two representations formalizes, for relative Weil groups, the variant of the Chebotarev
    density theorem that Henniart 2000, §2.2, printed p. 444, invokes. The conclusion of
    that passage is uniqueness for a fixed associated automorphic representation: if `Π` is
    fixed, there is up to isomorphism at most one continuous semisimple complex
    representation of degree `n` of the Weil group of `F` associated with `Π`. Its relative
    form for cuspidal classes, `AssociatedRepresentationUniquenessStatement`, follows from
    premise 10 (section "Why these premises suffice").

Premises 3–8 are the inputs B1–B3 and B5–B7 of Harris's Proposition 4.8 in the forms
named above; the Markdown pages of their modules state each in full. Premises 3–9 are
results of the Arthur–Clozel theory of cyclic base change, which rests on the comparison
of the twisted and the ordinary trace formula. Premise 2 rests on the cohomology of
Shimura varieties (Clozel, Kottwitz). Premise 1 is the singleton step of Harris's own
induction, given the seven inputs that it names.

## Why these premises suffice

The intended proof composes published statements; no premise is a reformulation of the
conclusion.

- `HenniartMonomialCyclicTransferExactStabilizerReductionStatement` (module
  `Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerReductionStatement`)
  derives the conclusion from three inputs. The first is the one-place spaced Proposition 4.8,
  `Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement`. The second is
  Arthur–Clozel III.4.2(a), `CyclicPrimeIsobaricLiftStatement`. The third is Weil-side
  uniqueness of association, `AssociatedRepresentationUniquenessStatement`.
- `Harris.Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionTCStatement` (module
  `Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryExactStabilizerSpacedReductionStatement`)
  derives the one-place spaced Proposition 4.8 from twenty-two inputs. Premises 1–8 are eight of them.
  Thirteen are theorems of the Library: the rank-one case, parity normalization and untwist,
  parameter untwist, the Mackey step, exact-stabilizer Mackey and parity inheritance, TC
  distinctness, the TC prime branch with multiplicity, `cuspidalSpectralRigidityTC`, TC
  isobaric invariance, `cyclicWeakInductionSupercuspidalTC` and
  `cuspidalComplexParameterBridgeTC`. The remaining one, Arthur–Clozel III.4.2(c) in TC
  form (`CyclicPrimeIsobaricBaseChangeTCStatement`), follows from premise 9 through the
  theorems `cyclicPrimeIsobaricBaseChangeReduction` and `cuspidalSpectralRigidity`.
- Arthur–Clozel III.4.2(a) follows from premise 9 and the Euler constituent recovery
  proved in `cuspidalSpectralRigidity`. Weil-side uniqueness of association follows from
  premise 10 with the comparison of two presentations of one cuspidal class,
  `IsWeaklyAssociatedClass.presentation` (module
  `Langlands.Automorphic.AssociatedPresentationSpectrum`).

## Sources

- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
  Invent. Math. 134 (1998), 177–210: Theorem 1.2 (printed p. 185) and Proposition 4.8 with
  its proof (printed pp. 201–203). Registered `harris-1998-local-langlands`.
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001), §5.5 (printed pp. 178–179) and §§5.8–5.12 (printed pp. 180–182).
  Registered `henniart-2001-langlands-locale-gln-jtnb`.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour `GL(n)` sur un corps
  `p`-adique*, Invent. Math. 139 (2000), 439–455, §2.2, printed p. 444. Registered
  `henniart-2000-simple-proof`.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Annals of Mathematics Studies 120 (1989), Chapters I and III, at the
  places named above. Registered `arthur-clozel-1989-base-change`.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.6.11, printed p. 127.
