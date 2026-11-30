# The regular-point weak expansion on a set of twists

This module restricts four statements of the regular-point weak expansion to the regular unitary
twists that satisfy a given predicate. The statements come from the proof of Proposition V.1.1
in J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), printed pp. 289–292. The module also proves
the restricted forms of the reductions between them. The setting and notation are those of
the modules `RationalWeakExpansionRegularPointInputs`, `RationalWeakExpansionPureTensor`,
`RationalWeakExpansionRegularDecomposition` and `RationalWeakExpansionRegularConstants`.

Throughout, `Q : unitaryUnramifiedCharacters νM → Prop` is an arbitrary predicate on the unitary
unramified characters of the standard Levi `M(F)`. Each restricted statement is the original
statement with one more premise `Q χ`, placed right after `χ ∈ regularUnitaryTwists i ν I π.obj`.
Everything else is unchanged: the arguments, then `Q`.

Why restrict? Waldspurger's proof uses Proposition IV.2.2(ii): at a regular unitary point each
factor of `c_{P'|P}(s, ·)` has a continuation that is regular there. A predicate `Q` can stand
for such a regularity condition at `χ`, so the restricted statements hold exactly where that
input is available. This module makes no assumption on `Q`. It contains no result that recovers
the original statements from the restricted ones.

## Statements

- `UnweightedRegularPointIdentityOnStatement … hsq … Q` restricts
  `UnweightedRegularPointIdentityStatement`. For `χ` regular with `Q χ`, all regular extensions
  `C s` of `c_{P'|P}(s, ·)` at `χ`, every orbit section `q` and every `m' ∈ M'(F)`:

  `rationalOrbitWeakConstantTerm … q (orbitMap χ) m' = Σ_s lowerCompactCoefficient … (PM s) χ ((C s).value (sectionCompactPicture … q χ)) m'`.

  As in the unrestricted statement, `hsq` (square integrability of `π` modulo `C_M`) is an
  argument, not a premise.
- `UnweightedRegularPureTensorIdentityOnStatement … Q` restricts
  `UnweightedRegularPureTensorIdentityStatement`, the same comparison on pure coefficient
  tensors `v ⊗ ℓ` for a stable Casselman pairing `b`.
- `WeakJacquetRegularDecompositionOnStatement … Q` restricts
  `WeakJacquetRegularDecompositionStatement`, assertion (1) of the proof. There are admissible,
  irreducible, pairwise inequivalent representations `τ_s` of `M'(F)`. The unitary weight part
  of `Jord`, the normalized Jacquet module of the induced representation along the radical
  `D.Nbar` of `P'`, is equivalent to the product of the `τ_s`. The unitary weight part of
  `Jopp`, the normalized Jacquet module of the smooth contragredient of the induced
  representation along the opposite radical `D.N`, is equivalent to the product of the smooth
  contragredients of the `τ_s`. Under these equivalences each paired coefficient is `γ(G|M')`
  times the corresponding lower coefficient.
- `WeakExpansionRegularConstantsOnStatement … Q` restricts
  `WeakExpansionRegularConstantsStatement`. Any constants `c_s` that expand the weak coefficient
  of every pure tensor along the lower coefficients are `1`.

## Reductions

- `weakJacquetRegularDecompositionOn_of_statement` and
  `weakExpansionRegularConstantsOn_of_statement`: each unrestricted statement implies its
  restriction to any `Q`. The proof discards the premise `Q χ`.
- `unweightedRegularPureTensorIdentityOn_of_steps`: for every `Q`, the restricted decomposition
  and constants statements imply the restricted pure-tensor comparison. The proof is that of
  `unweightedRegularPureTensorIdentity_of_steps`, with the premise `Q χ` passed to both
  hypotheses:
  1. Fix the data. The decomposition gives `τ_s`, `e` and `eDual`.
  2. `StablePairingData.weakJacquetPairingDiagonal` (Schur's lemma) gives constants `c_s` with
     `weakCasselmanTensorValue … b m' (v ⊗ ℓ) = Σ_s c_s ⟨eDual(ℓ̄)_s, τ_s(m') e(v̄)_s⟩`.
  3. The coefficient identity of the decomposition rewrites each summand as `c_s γ(G|M')`
     times the lower coefficient.
  4. The constants statement, applied to the family `c_s γ(G|M')`, shows that these products
     are `1`.
- `unweightedRegularPointIdentityOn_of_pureTensors`: for every `Q`, the restricted pure-tensor
  comparison implies `UnweightedRegularPointIdentityOnStatement`. The proof is that of
  `unweightedRegularPointIdentity_of_pureTensors`, with the premise `Q χ` passed on:
  1. Choose an adapted basis (`exists_standard_basis_for_component`) and a stable pairing `b`.
  2. Extend the pure-tensor identity linearly to all coefficient tensors.
  3. Evaluate it at the coefficient tensor of the orbit section. This uses
     `rationalOrbitWeakCasselman` for the left side and `rationalCompactCoefficientTensorEquiv_section`
     for the compact picture on the right.
