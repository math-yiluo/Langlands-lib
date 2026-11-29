# Linear comparison of candidate pairs

The module `Langlands.Correspondence.HenniartCandidatePairLinearComparison` has one
definition and four theorems, all in `Langlands.Henniart.Numerical`:

- the submodule `candidatePairCompatibleSubmodule`;
- `cyclicBaseChangeLatticeMap_unramifiedTwist`;
- `isCandidatePairBaseChangeCompatible_of_exact_cover`;
- `exists_unitaryUnramifiedTwist_of_operationProperties`;
- `exists_mem_candidatePairCompatibleSubmodule_unramifiedTwist`.

It imports `Langlands.ClassFieldTheory.Local.WeilReciprocityExistenceProof`,
`Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement`,
`Langlands.Correspondence.UnramifiedReciprocityBridge`,
`Langlands.Global.Factors.HenniartCompositeOperationWeil`,
`Langlands.VirtualRepresentation.DescentProof`,
`Langlands.VirtualRepresentation.ExactInductionTwist` and
`Langlands.VirtualRepresentation.Weil.ExactOperations`. It changes no imported
definition; in particular `IsCandidatePairBaseChangeCompatible` is used as defined in
`Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement`.

## Notation

The notation is that of `Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement`.

- `S : CyclicPrimeStep.{uK} p` is a Galois extension \(M/L\) of \(p\)-adic fields of prime
  degree, with \(L=\) `S.base`, \(M=\) `S.top` and `S.embedding : L →ₐ[ℚ_p] M`.
  `S.residueDegree` is the residue degree \(f=f(M|L)\)
  (`Weil.Local.extensionResidueDegree S.base S.top S.embedding`).
- `Ch : CyclicBaseChangeMap.{uK, uV} S` sends a supercuspidal class of `GL_{k+1}(L)` to a
  multiset of supercuspidal classes over \(M\) with their ranks, and
  `cyclicBaseChangeLatticeMap S Ch` is its additive extension
  `PadicSupercuspidal.Lattice S.base →ₗ[ℤ] PadicSupercuspidal.Lattice S.top`.
- `Φ_L : W_L ≃ₗ[ℤ] A_L` and `Φ_M : W_M ≃ₗ[ℤ] A_M` are isomorphisms of sublattices:
  `W_L`, `W_M` of `LocalWeil.UnitaryLattice.{uK, uW}` of \(L\), \(M\), and `A_L`, `A_M` of
  `PadicSupercuspidal.UnitaryLattice.{uK, uV}` of \(L\), \(M\). They are not assumed to
  be candidates.
- The file writes three local abbreviations:
  - `R` is `ExactGrothendieckGroup.continuousRestrict (Weil.Local.extensionWeilMap S.base S.top S.embedding)`,
    restriction from \(W_L\) to \(W_M\) on exact Grothendieck groups of continuous
    representations;
  - `X[K]` is `LocalWeil.realizeExact K ∘ₗ LocalWeil.includeUnitary K`, the exact class of an
    element of the unitary Weil lattice of `K`;
  - `Y[K, Φ]` is `PadicSupercuspidal.includeUnitary K ∘ₗ Submodule.subtype _ ∘ₗ Φ`, the image of
    an element of the domain of `Φ` in the full supercuspidal lattice of `K`.
- Unramified twists. `Weil.Local.localUnramifiedCharacter K z` is the character
  \(w\mapsto z^{\deg w}\) of \(W_K\), with value `z` at geometric Frobenius.
  `LocalWeil.unitaryUnramifiedTwistLatticeEquiv K z hz` (for `‖z‖ = 1`) twists the unitary
  Weil lattice by it. `PadicSupercuspidal.unramifiedTwistLatticeEquiv K z` is the `ℤ`-linear
  extension to `PadicSupercuspidal.Lattice K` of the twist of each supercuspidal class by
  \(g\mapsto z^{\operatorname{ord}\det g}\) (`supercuspidalUnramifiedTwist`).
- `IsUnramifiedTwistEquivariant S Ch` says that for all `k`, `z` and `π`,
  `Ch k (supercuspidalUnramifiedTwist S.base k z π)` is `Ch k π` with each class twisted by
  `supercuspidalUnramifiedTwist S.top _ (z ^ S.residueDegree)`.
- `LatticeMap.OperationProperties K Φ` is the Library's form of the degree,
  contragredient and twist clauses of Henniart 2000, 3.8 (a), and of 3.8 (c). Its twist
  clause `LatticeMap.TwistCompatibility K Φ e χ hχ`, required for every geometric
  reciprocity candidate `e` of `K` and every modulus-one continuous character `χ` of
  \(K^\times\), says: for each `x` in the domain `W`, the twist of `x` by `χ` pulled back
  along `e` lies in `W`, and `Φ` sends it to the twist of `Φ x` by `χ ∘ det`. For a candidate
  `h : StableMap.IsCandidate K q Φ`, these clauses are `h.2.1`.

## Definition

### `candidatePairCompatibleSubmodule S Ch Φ_L Φ_M : Submodule ℤ W_L`

Its carrier is

```text
{x | ∃ y : W_M,
    R (X[S.base] x.val) = X[S.top] y.val ∧
      cyclicBaseChangeLatticeMap S Ch (Y[S.base, Φ_L] x) = Y[S.top, Φ_M] y}
```

An element `x` of the domain of `Φ_L` belongs to it when some witness `y` in the domain of
`Φ_M` satisfies the two equations of `IsCandidatePairBaseChangeCompatible`: the restriction
of the exact Weil class of `x` to \(W_M\) is the exact class of `y`, and the additive
extension of `Ch` sends the full automorphic image of `x` to the full automorphic image of
`y`. Unlike `IsCandidatePairBaseChangeCompatible`, the definition asks nothing of the
support of `x`: there is no finite quotient `q`. The two equations are between `ℤ`-linear
maps, so the witnesses `0`, `y + y'` and `m • y` show that the carrier contains `0` and is
closed under addition and integer scalars.

## Theorems

### `cyclicBaseChangeLatticeMap_unramifiedTwist`

For `hCh : IsUnramifiedTwistEquivariant S Ch`, `z : ℂˣ` and
`x : PadicSupercuspidal.Lattice S.base`,

```text
cyclicBaseChangeLatticeMap S Ch (PadicSupercuspidal.unramifiedTwistLatticeEquiv S.base z x) =
  PadicSupercuspidal.unramifiedTwistLatticeEquiv S.top (z ^ S.residueDegree)
    (cyclicBaseChangeLatticeMap S Ch x)
```

This extends the classwise formula `IsUnramifiedTwistEquivariant` to the full integral
lattices. No modulus condition on `z` is needed.

*Proof.* Both sides are `ℤ`-linear in `x`, so `Finsupp.induction_linear` reduces the
statement to `m • generator b`. Writing the rank of `b` as `k.succPNat`, `extend_generator`
computes the image of a basis element as the sum of the generators of the multiset
`Ch k π`. The twisted basis element is the generator of
`supercuspidalUnramifiedTwist S.base k z π`, and `hCh` rewrites its multiset. The twist of
a multiset sum of generators is the sum of the twisted generators
(`map_multiset_sum` and `PadicSupercuspidal.unramifiedTwistLatticeEquiv_generator`).

### `isCandidatePairBaseChangeCompatible_of_exact_cover`

Let `q : Field.absoluteGaloisGroup S.base.Carrier →* Q` with `Q : Type uQ` a finite group.
Assume that for every `x : W_L` whose value lies in
`LocalWeil.unitaryFiniteFactoringSupported S.base q`, the exact class `X[S.base] x.val`
lies in the image of `candidatePairCompatibleSubmodule S Ch Φ_L Φ_M` under
`X[S.base] ∘ₗ W_L.subtype`. Then `IsCandidatePairBaseChangeCompatible S Ch q Φ_L Φ_M`
holds.

*Proof.* For such `x`, the hypothesis gives `y` in the submodule with the same exact class
as `x`. Exact realization is injective on the unitary Weil lattice
(`Weil.realizeExact_includeUnitary_injective` for the local Weil group), so `y = x`, and the
witness of `y`'s membership is the witness that `IsCandidatePairBaseChangeCompatible` asks
for `x`. Stating the hypothesis through exact classes lets coverage be checked inside the
exact Grothendieck group.

### `exists_unitaryUnramifiedTwist_of_operationProperties`

Let `K` be a \(p\)-adic field, `T : W ≃ₗ[ℤ] A` an isomorphism of sublattices of the unitary
Weil and supercuspidal lattices of `K` with `hT : LatticeMap.OperationProperties K T`, and
`z : ℂˣ` with `hz : ‖(z : ℂ)‖ = 1`. For every `x : W` there is `x' : W` with

```text
x'.val = LocalWeil.unitaryUnramifiedTwistLatticeEquiv K z hz x.val ∧
  Y[K, T] x' = PadicSupercuspidal.unramifiedTwistLatticeEquiv K z (Y[K, T] x)
```

So the domain of `T` is closed under the unramified Weil twist of parameter `z`, and `T`
carries it to the unramified supercuspidal twist of the same parameter.

*Proof.* `LocalClassField.geometricWeilReciprocityExistenceUniqueness` gives a geometric
reciprocity candidate `e` of `K` for its canonical topological data. Let `χ` be the
continuous field character \(a\mapsto z^{\operatorname{ord} a}\)
(`unramifiedCharacterContinuous z`); it has modulus one by `norm_unramifiedCharacter`.
Because `e` is geometric, `ord_reciprocityHom` identifies the pullback
`LocalFactor.RankOne.weilCharacter K e χ` with `Weil.Local.localUnramifiedCharacter K z`.
The twist clause of `hT` for `e` and `χ` supplies `x'` and the automorphic equation; the
Weil twist by the pullback is rewritten with `Weil.unitaryTwistLatticeEquiv_congr`, and the
automorphic twist by `χ ∘ det` is the unramified twist after inclusion
(`PadicSupercuspidal.includeUnitary_unramifiedTwist`).

### `exists_mem_candidatePairCompatibleSubmodule_unramifiedTwist`

Assume `hCh : IsUnramifiedTwistEquivariant S Ch`,
`hL : LatticeMap.OperationProperties S.base Φ_L` and
`hM : LatticeMap.OperationProperties S.top Φ_M`. Let `x` belong to
`candidatePairCompatibleSubmodule S Ch Φ_L Φ_M` and let `z : ℂˣ` satisfy
`hz : ‖(z : ℂ)‖ = 1`. Then some `x'` in the submodule has

```text
x'.val = LocalWeil.unitaryUnramifiedTwistLatticeEquiv S.base z hz x.val
```

That is, the unramified twist of `x` lies in `W_L` and again in the submodule.

*Proof.* Let `y` be the witness for `x` and put `z' = z ^ S.residueDegree`, again of modulus
one. The previous theorem over \(L\) with `z` gives `x'`, and over \(M\) with `z'` gives
`y'`; `y'` is the new witness.

- Weil equation. The exact class of a unitary twist is the continuous twist of the exact
  class (`Weil.ExactExpansion.unitaryTwist`). Restriction commutes with twisting
  (`ExactGrothendieckGroup.continuousRestrict_continuousTwist`), which turns the twisting
  character into `localUnramifiedCharacter S.base z ∘ extensionWeilMap`. This is
  `localUnramifiedCharacter S.top z'` by
  `Weil.Local.localUnramifiedCharacter_extensionWeilMap`: a Weil element of degree \(d\)
  over \(M\) has degree \(fd\) over \(L\). The Weil equation of `y` then gives that of `y'`.
- Automorphic equation. The previous theorem writes `Y[S.base, Φ_L] x'` and
  `Y[S.top, Φ_M] y'` as the unramified twists, of parameters `z` and `z'`, of
  `Y[S.base, Φ_L] x` and `Y[S.top, Φ_M] y`. The equation then follows from
  `cyclicBaseChangeLatticeMap_unramifiedTwist` and the automorphic equation
  `cyclicBaseChangeLatticeMap S Ch (Y[S.base, Φ_L] x) = Y[S.top, Φ_M] y` of the witness `y`.

## Sources and role

- The two equations are those of `IsCandidatePairBaseChangeCompatible`, the Library's form
  of \(\mathrm{Ch}\circ\Phi_L=\Phi_M\circ\mathrm{Res}\) for candidates in the sense of
  Henniart 2000, §§3.8 and 4.1. The submodule drops the restriction to classes factoring
  through `q`, so that the set where the comparison holds is a `ℤ`-module.
  `isCandidatePairBaseChangeCompatible_of_exact_cover` returns to the predicate. This
  arrangement is internal to the Library and derived from that predicate.
- In Henniart 2000, §3.7, p. 451, the local component at the chosen place of the
  representation `S(X)`, built from a Hecke character of §3.4 (p. 449) given by Lemma 3 of
  §3.6, is the induction of the prescribed finite-order character twisted by an
  unramified character. `exists_mem_candidatePairCompatibleSubmodule_unramifiedTwist`
  shows that such an unramified twist, of modulus-one parameter, preserves the comparison,
  with the parameter raised to \(f(M|L)\) over \(M\).
- Henniart 2000, 3.8 (a), p. 451, states the twist clause \(\pi(\sigma\chi)=\pi(\sigma)
  (\chi\circ\det)\) for characters \(\chi\) of \(F^\times\) trivial on
  \(N_{E/F}(E^\times)\). The module uses the Library's `LatticeMap.OperationProperties`,
  whose twist clause is required for every modulus-one character, and applies it to the
  unramified character \(a\mapsto z^{\operatorname{ord} a}\).

Sources:

- `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`: G. Henniart, *Une
  preuve simple des conjectures de Langlands pour GL(n) sur un corps p-adique*, Invent.
  Math. 139 (2000), 439–455, §§3.4–3.8, pp. 449–451.
