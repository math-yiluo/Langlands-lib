# Multiplicity one and rigidity in the supercuspidal division class, from three inputs (statement)

This module states one proposition,
`Langlands.Shimura.HarrisClozel.DivisionAlgebraSupercuspidalUniquenessReductionStatement`, and
contains no proof.

## Statement

```
DivisionAlgebraSupercuspidalUniquenessReductionStatement : Prop :=
  DivisionOutsideComponentsPlaceLevelStatement →
    SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0} →
      JacquetLanglandsCharZeroStatement.{0, 0, 0} →
        DivisionAlgebraSupercuspidalMultiplicityOneStatement ∧
          DivisionAlgebraSupercuspidalRigidityStatement
```

- `DivisionOutsideComponentsPlaceLevelStatement` (namespace
  `Langlands.Automorphic.DivisionHeckeClass`, module
  `Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelStatement`): let `A` be a central
  division algebra of dimension `(r + 1)²` over a number field `E` with connected reductive unit
  group scheme `G'`, and `Ω` a finite set of finite places at each of which `E_v ⊗ A` is a
  division algebra or is isomorphic to `M_{r+1}(E_v)`. Fix charts `E_p ⊗ A ≃ M_{r+1}(E_p)` at the
  finite places `p ∉ Ω`, characters `χ_p` of the spherical Hecke algebras of `GL_{r+1}(E_p)` for
  `p ∉ Ω`, and an irreducible unitary representation `σ` of `G'(E_∞)`. Then for each `v ∈ Ω`
  there is one open subgroup `U` of `G'(E_v)` such that every closed irreducible summand of
  `L²([G'])` with spherical Hecke character `χ_p` at every `p ∉ Ω` (read through the chart at `p`)
  and containing an isometric copy of `σ` has a nonzero vector fixed by `U` (after
  Deligne–Kazhdan–Vignéras, B.1.e, Corollary).
- `SupercuspidalCoefficientDivisionMatchingTraceStatement` (module
  `Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement`): for a
  square-integrable supercuspidal `π` of `GL_n(F)` with Jacquet–Langlands partner `τ`, the
  determinant cutoff of an inverse coefficient of `π` and a rescaled reduced-norm cutoff of an
  inverse coefficient of `τ` with the same value at the identity match, the first has vanishing
  constant terms, and `tr π(f) = (-1)^(n-1) tr τ(f')`.
- `JacquetLanglandsCharZeroStatement` (module `Langlands.JacquetLanglands.Statements`): the local
  Jacquet–Langlands correspondence in characteristic zero.
- `DivisionAlgebraSupercuspidalMultiplicityOneStatement` and
  `DivisionAlgebraSupercuspidalRigidityStatement` (modules of the same names in
  `Langlands/Shimura/Unitary/`): for a central division algebra `A` of dimension `(r + 1)²` over
  a number field `F`, division at two distinct finite places `v₀`, `v₁`, split at every other
  finite place and over the infinite adele ring (`IsTwoPlaceDivisionDatum`), a closed
  irreducible summand of the canonical quotient `L²` of `Aˣ` whose component at `v₀` is the local
  Jacquet–Langlands partner of a supercuspidal representation
  (`IsSupercuspidalDivisionSummand`) occurs once: every closed irreducible summand isometrically
  equivalent to it is equal to it; and two such summands with a common finite constituent at all
  but finitely many finite places are equal.

The fields, algebras and local carriers are in `Type 0`, as in the two targets.

## Why the implication holds

The argument adapts that of Deligne–Kazhdan–Vignéras, B.1, to a class with a supercuspidal
component at the division place `v₀` and regular elliptic support at `v₁`; the selection at `v₀`
uses matching cutoff coefficients in place of a supercuspidal test at an auxiliary split place.

1. The normalized range comparison (`DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement`,
   proved in the Library) identifies the traces on the full canonical quotients of `GL_n` and of
   `Aˣ` of matching restricted tensor products with a factor with vanishing constant terms at
   `v₀` and regular elliptic support at `v₁`, with the constant fixed by the Haar volumes of
   corresponding product sets. With the exact restricted trace factorization and the isolation of
   the outside factors (DKV B.1.a–b) this gives, for each summand `i₀` of a Hilbert sum
   decomposition of `L²([Aˣ])` and a finite set `T₀ ∋ v₀, v₁` of finite places, an identity of
   finite sums of products of characters at `v₀` and `v₁`, over the summands of `L²([Aˣ])` and of
   the cuspidal `L²([GL_n])` with the Hecke characters of `i₀` off `T₀`, the archimedean component
   of `i₀` and the characters of `i₀` at the places of `T₀ \ {v₀, v₁}` (the fibre of `i₀`). The
   division side is finite by the finiteness of Hecke classes, which follows from
   `DivisionOutsideComponentsPlaceLevelStatement` (DKV B.1.d–e); the split side has at most one
   element by strong multiplicity one for the cuspidal spectrum of `GL_n`, and its members are
   generic at every place (DKV B.1.c).
2. At `v₀`, the cutoff coefficients of `SupercuspidalCoefficientDivisionMatchingTraceStatement`
   match, the one on `GL_n` has vanishing constant terms, and their traces are related by
   `tr π(f) = (-1)^(n-1) tr τ(f')`. Orthogonality of the coefficients of `τ` on the compact
   quotient by the centre, together with central translates of the tests, selects in the identity
   of step 1 the summands with component `τ` at `v₀` on the division side and `π` on the split
   side.
3. At `v₁`, the matching of regular and elliptic tests, the vanishing of the elliptic character of
   a generic representation that is not essentially square-integrable, the character relation of
   the local correspondence and the orthogonality of the characters of the units of a division
   algebra turn the selected identity into a count (DKV B.1.f): if `i₀` has component `τ` at `v₀`,
   then `i₀` is the only summand of its fibre with component `τ` at `v₀`, and the split side of
   the fibre has a member `a(i₀)`, a cuspidal summand of `L²([GL_n])` with the Hecke characters of
   `i₀` off `T₀`, the archimedean component of `i₀`, the characters of `i₀` at the places of
   `T₀ \ {v₀, v₁}` and component `π` at `v₀`.
4. Let `i₀`, `i₁` be two summands of the class with the same Hecke characters off `T₀`, with
   components `τ₀`, `τ₁` at `v₀` that are partners of supercuspidal `π₀`, `π₁`. The witnesses
   `a(i₀)`, `a(i₁)` of step 3 have the same Hecke characters off `T₀`, so they are equal by strong
   multiplicity one for `GL_n`. Hence `i₁` has the archimedean component of `i₀` and the
   characters of `i₀` at the places of `T₀ \ {v₀, v₁}`, so it lies in the fibre of `i₀`; moreover
   `π₁ ≃ π₀`, so `τ₁ ≃ τ₀` by the uniqueness of the local partner. The count of step 3 for `i₀`
   gives `i₁ = i₀`.
5. Two closed irreducible subrepresentations of the class with a common constituent at all finite
   places outside a finite set each project nontrivially onto a summand of the decomposition and
   have its components; choosing `T₀` to contain the exceptional places and the places where
   these summands are ramified, the summands have the same Hecke characters off `T₀`, so they are
   equal by step 4, and both subrepresentations are equal to this summand. Multiplicity one is
   the case of an isometrically equivalent pair, which has the same constituents at every finite
   place.

## Sources

- P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984
  (`bdkv-1984-representations-local-field`): Section B.1.a–f, printed pp. 78–81 (PDF pp. 82–85).
- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991) (`clozel-1991-selfdual-galois`): Théorème 3.3 (i)–(ii),
  printed p. 108 (PDF p. 13).
- D. Flath, *A comparison of the automorphic representations of GL(3) and its twisted forms*,
  Pacific J. Math. 97 (1981) (`flath-1981-gl3-twisted-forms`): Corollary 6.4 and Lemma 6.5,
  printed pp. 398–399.

This is derived content: the proposition records that the two targets follow from the three
premises, by the adaptation of the cited proofs described above.

## Boundary

This module states the implication and does not prove it. It does not prove any premise.
