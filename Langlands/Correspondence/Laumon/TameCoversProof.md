# The arithmetic and geometric tame comparisons for the punctured line

Module `Langlands.Correspondence.Laumon.TameCoversProof`, namespace `Langlands.Henniart.Laumon`.

`tamePuncturedLineEquivalence` has type `TamePuncturedLineEquivalenceStatement.{u}` (module
`Langlands.Correspondence.Laumon.TameCovers`). For a finite field `k : Type u` and an end `e`
(`0` or `∞`), write `ρ = gmLocalMonodromy k e` for the local monodromy from the Galois group of
the end field `endField k` to `π₁(𝔾_m) = Aut (fiber (gmEndPoint k e))`, and `N` for the kernel
of the action of `π₁(𝔾_m)` on the fibres of the finite étale covers of `𝔾_m` tame at `0` and at
`∞`. The theorem states:

1. `ρ(σ) ∈ N` if and only if `σ` lies in the wild inertia `endWildInertia k`;
2. every `g ∈ π₁(𝔾_m)` is `ρ(σ)` modulo `N` for some `σ`;
3. `ρ` maps the inertia group (the automorphisms fixing `endUnramifiedField k`) into the
   geometric fundamental group `gmGeometricSubgroup k (gmEndPoint k e)`;
4. every element of the geometric fundamental group is `ρ(σ)` modulo `N` for some `σ` in the
   inertia group.

Together, `ρ` induces an isomorphism from the tame quotient of the Galois group of `k((t))` onto
the tame fundamental group of `𝔾_m`, carrying tame inertia onto its geometric part.

## Proof

The theorem applies `tamePuncturedLineEquivalence_of_cofinality_of_localTameInertia` (module
`Langlands.Correspondence.Laumon.TameCoverSurjectivity`), which derives
`TamePuncturedLineEquivalenceStatement` from `GeometricTameKummerCofinalityStatement` and
`LocalTameInertiaQuotientStatement`, to the Library proofs of these two statements:

- `geometricTameKummerCofinality : GeometricTameKummerCofinalityStatement.{u}` (module
  `Langlands.Correspondence.Laumon.GeometricTameKummerCofinalityProof`): over an algebraically
  closed field the Kummer covers `u ^ n = x`, `n` prime to the characteristic, are connected and
  tame at both ends, and every connected cover of `𝔾_m` tame at both ends is one of them;
- `localTameInertiaQuotient : LocalTameInertiaQuotientStatement.{u}` (module
  `Langlands.Correspondence.Laumon.TameInertiaProof`): the tame inertia quotient of the Galois
  group of `k((t))` is the limit of the groups of roots of unity, through its action on the
  prime-to-characteristic roots of the uniformizer.

The conditional theorem combines three results; their pages have the details.

- `tamePuncturedLineEquivalence_of` (module `TamePuncturedLineReduction`) proves clauses 1 and 3
  from fibre computations on the Kummer and constant covers, deduces clause 4 from clause 2, and
  reduces clause 2 to two inputs. Input (A): an element of `π₁(𝔾_m)` acting trivially on the
  Kummer covers and on the constant covers acts trivially on all covers tame at both ends.
  Input (B): every `g` is `ρ(σ)` modulo the kernel on the Kummer and constant covers.
- `coverKernel_kummerOrConstant_le_tame` (module `TameCoverGeneration`) proves (A) from the
  geometric cofinality. After base change to an algebraic closure of `k`, a tame cover stays
  tame, and its connected components are Kummer covers by the cofinality. The exact sequence
  `1 → π₁(𝔾_m ⊗ k̄) → π₁(𝔾_m) → Gal(k̄/k) → 1` (Katz (1986), (1.1.4.1), p. 72) then gives (A).
- `exists_gmLocalMonodromy_kummerOrConstant` (module `TameCoverSurjectivity`) proves (B) from
  the tame inertia quotient. On the constant covers a Frobenius element of the end field and the
  density of the Weil group give `σ`. On the Kummer covers the remaining discrepancy is
  multiplication of the roots by a compatible family of roots of unity, which an inertia element
  realizes by `LocalTameInertiaQuotientStatement`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.1.1), p. 151, and Lemme (2.2.2.1), p. 157: the tame
  comparison for the punctured line.
- N. Katz, *Local-to-global extensions of representations of fundamental groups*, Ann. Inst.
  Fourier 36(4) (1986), (1.1)–(1.2), pp. 71–74: the tame fundamental group of `𝔾_m` through the
  constant covers and the Kummer covers.

## Axioms

`#print axioms Langlands.Henniart.Laumon.tamePuncturedLineEquivalence` reports `propext`,
`Classical.choice` and `Quot.sound`.
