# Generic unitary representations of `GL_n` over a local field given by instances: exhaustion

Module
`Langlands.Representation.Classification.LocalFieldUnitaryGenericExhaustionProof`,
namespace `Langlands.Classification`. It proves the exhaustion statement of
`Langlands/Representation/Classification/LocalFieldUnitaryGenericStatement.lean`
from the same exhaustion over `PadicField p`, the published theorem
`unitaryGenericExhaustion`. The module has no `sorry` and adds no axioms.

## Statement proved

```lean
theorem Langlands.Classification.localFieldUnitaryGenericExhaustion :
    LocalFieldUnitaryGenericExhaustionStatement.{u, uW}
```

The type is exactly the proposition
`Langlands.Classification.LocalFieldUnitaryGenericExhaustionStatement` at its
two universe parameters: `u` for the field and `uW` for the representation
space. That statement and its module are unchanged. In words, the statement
says the following. Let `K` be a nonarchimedean local field of characteristic
zero, given by the instances `[Field K] [ValuativeRel K] [TopologicalSpace K]
[IsNonarchimedeanLocalField K] [CharZero K]`. Let
`τ : Representation ℂ (GeneralLinear n K) W` be unitarizable, and generic for
some nontrivial continuous unitary additive character `ψ`, after reindexing
along `r + 1 = n`. Then there are:

- a block shape `B` of `n`;
- representations `η a` of the blocks `GL_{n_a}(K)` on spaces in
  `Type (max u uW)`, each irreducible and square-integrable modulo the center
  (`JacquetLanglands.IsSquareIntegrable`);
- real exponents `s a` with `|s a| < 1/2`.

The family `(η a, s a)` satisfies `HasHermitianSymmetricExponents`, and `τ`
is equivalent to `(LocalFieldData.ofInstances K).normalizedProductInduced B`
applied to the family `realPowerTwist (determinantNorm K (B.size a)) (s a) (η a)`.

## Declarations

- `reindex_finCongr_self`, `comp_reindex_finCongr_self`: reindexing
  `GL_m(K)` along `finCongr h` for an equality `h : m = m` is the identity, on
  elements and on pulled-back representations.
- `nonempty_equiv_comp_reindex_of_iso`: for `F : PadicField p`,
  `T : F.TopologicalData` and `h : m = m'`, an isomorphism `(h ▸ A) ≅ A'` of
  smooth representations gives an equivalence between `A'` pulled back along
  `GeneralLinear.reindex (finCongr h)` and `A`. After `subst h` the reindexing
  is the identity, and the equivalence is the inverse isomorphism read through
  `SmoothRep.equivOfIso`.
- `hasHermitianSymmetricExponents_of_parameters`: if a family of smooth
  blocks `δ` and exponents `s` satisfies `HasHermitianSymmetricParameters F T B δ s`,
  then the underlying representations satisfy
  `HasHermitianSymmetricExponents B (fun a => (δ a).representation) s`. The
  first relation gives a permutation `e` of the blocks with
  `s a = -s (e a)`, rank equalities `B.size a = B.size (e a)`, and isomorphisms
  `(h ▸ δ a) ≅ δ (e a)`. The second asks for `s (e a) = -s a`, obtained by
  `linarith`, and for the reindexed equivalences, given by the previous lemma.
- `isSquareIntegrable_iff_padicField`: with the topology, valuative relation
  and local-field certificate of `T`, the instance-form
  `JacquetLanglands.IsSquareIntegrable π` and the `PadicField` form
  `T.IsSquareIntegrable π` agree. Both quantify over the Haar measures on the
  same central quotient, so they are definitionally equal and the proof is
  `rfl`.
- `nonempty_equiv_toLocalFieldData_normalizedProductInduced`: the
  `PadicField` induction `T.normalizedProductInduced B σ` is equivalent to the
  `LocalFieldData` induction `T.toLocalFieldData.normalizedProductInduced B σ`.
  After unfolding, both are `BlockShape.normalizedInducedOf χ (B.blockTensor σ)`
  for the half-modulus characters `T.leviHalfCharacter B` and
  `T.toLocalFieldData.leviHalfCharacter B`. These are definitionally equal. The
  equivalence comes from an auxiliary statement over arbitrary equal
  characters `χ = χ'`, which is proved by the identity equivalence.
- `twistedBlocks_representation_eq`: the representation of the twisted block
  `T.twistedBlocks B δ s a` is
  `realPowerTwist (determinantNorm F.Carrier (B.size a)) (s a) (δ a).representation`.
  The proof rewrites `determinantNorm F.Carrier (B.size a)` to
  `T.determinantNorm (B.size a)` with `determinantNorm_eq_padic`. The two
  sides are then the same twist by `realPowerCharacter`, so `rfl` closes the
  goal.
- `padicField_unitaryGenericExhaustion_instanceForm`: the statement of the
  exhaustion over the carrier `F.Carrier` of a `PadicField`, with the instances
  of `T` and the induction `T.toLocalFieldData.normalizedProductInduced`, for
  representations of `GL_{r+1}`.
- `localFieldUnitaryGenericExhaustion`: the theorem above.

## Proof

**The `PadicField` case.** This is
`padicField_unitaryGenericExhaustion_instanceForm`. Let
`τ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W` be unitarizable and
generic for `ψ`.

1. Lift the space to `ULift.{u} W`, which lies in `Type (max u uW)`. The lifted
   representation is `universeLiftRepresentation τ`, with the equivalence
   `universeLiftEquiv τ`. It is smooth by `isSmooth_universeLift_iff`; this
   gives an object `π` of `SmoothRep.{0, u, max u uW} ℂ (GeneralLinear (r + 1) F.Carrier)`.
2. Transport the hypotheses to `π`. Genericity transports by
   `Whittaker.isGeneric_iff_of_equiv`; unitarizability by
   `InvariantPositiveForm.ofEquiv` along the inverse equivalence.
3. Apply `unitaryGenericExhaustion F T r ψ π`. It gives a block shape `B`,
   blocks `δ a`, exponents `s a` and an isomorphism
   `π ≅ T.twistedProductInduced B δ s`. Each `δ a` is irreducible,
   unitarizable and satisfies `T.IsSquareIntegrable`. Each exponent satisfies
   `-1/2 < s a < 1/2`, and `HasHermitianSymmetricParameters F T B δ s` holds.
4. Take `η a := (δ a).representation` and the same `s`. Irreducibility is
   immediate. Square-integrability follows from
   `isSquareIntegrable_iff_padicField`, and `|s a| < 1/2` from `abs_lt`.
   Hermitian symmetry follows from `hasHermitianSymmetricExponents_of_parameters`.
5. Build the equivalence of `τ` with the product as a composite of four
   steps:
   - `universeLiftEquiv τ` from `τ` to the lift;
   - `SmoothRep.equivOfIso` of the isomorphism from step 3. Its target is
     definitionally
     `T.normalizedProductInduced B (fun a => (T.twistedBlocks B δ s a).representation)`;
   - `nonempty_equiv_toLocalFieldData_normalizedProductInduced`;
   - `LocalFieldData.normalizedProductInducedEquiv`, with blockwise
     equivalences `equivOfRepresentationEq` of the equalities
     `twistedBlocks_representation_eq`.

**The theorem.** Let `K` be as in the statement, and take `τ`, `r`, `hr` and `ψ`.
After `subst hr`, the reindexing along `finCongr rfl` is removed by
`comp_reindex_finCongr_self`. Let `L := LocalFieldData.ofInstances K` and
`p := ringChar L.ResidueField`, which is prime by
`LocalFieldData.residueCharacteristic_prime`. The module
`Langlands.LocalField.PadicRealization` gives the `PadicField` structure
`L.toPadicField p` on the carrier `K`, with the topological datum
`L.toPadicTopologicalData p`. That datum keeps the field structure, topology,
valuative relation and local-field certificate of `K`. Its `toLocalFieldData`
is `L` by `rfl` (`toPadicTopologicalData_toLocalFieldData`). Hence the
`PadicField` case at `T := L.toPadicTopologicalData p` has, up to definitional
unfolding, exactly the type of the statement at `K`. The theorem is that
application.

## Correspondence with the sources

The mathematics is the exhaustion part of the classification of generic
unitary representations. Henniart–Herb, 2.3, Lemma (printed p. 137,
attributed to Bernstein) states that the generic unitary representations of
`GL_n` are the irreducible products of square-integrable `δ_i` and pairs
`ν^{t}δ' × ν^{-t}δ'` with `0 < t < 1/2`. Henniart 2000, Appendix A.2 (printed
p. 453) derives this from Tadić's Theorem D (printed pp. 338–339) and
Zelevinsky's Theorem 9.7. The derivation itself is in the proof of
`unitaryGenericExhaustion`, whose Markdown page describes it. This module adds
no representation theory. It changes the presentation of the field (instances
on `K` instead of a `PadicField` with a topological datum), of the
representations (plain representations on a space in universe `uW` instead of
objects of `SmoothRep`), of square-integrability, of the induction (the
`LocalFieldData` normalized product instead of the `PadicField` one) and of the
Hermitian symmetry condition. The realization of a characteristic-zero
nonarchimedean local field as a finite extension of `ℚ_p` on its own carrier
is Weil, *Basic Number Theory*, Chapter I, §3, Theorem 5(b) and §4,
Theorem 6, as described on the page of `Langlands.LocalField.PadicRealization`.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
  2.3, Lemma, printed p. 137.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n)
  sur un corps p-adique*, Invent. Math. 139 (2000), 439–455.
  `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
  Appendix A.2, printed p. 453.
- M. Tadić, *Classification of unitary representations in irreducible
  representations of general linear group (non-archimedean case)*, Ann. Sci.
  ENS (4) 19 (1986), 335–382. `tadic-1986-unitary`, SHA-256
  `08e4e1e7c1ccc1e340999287867bc0448f3d8f4bab49906fbf1deda866ae4683`.
  Theorem D, printed pp. 338–339.
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II.
  On irreducible representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980),
  165–210. `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
  Theorem 9.7, printed pp. 198–199.
- A. Weil, *Basic Number Theory*, second edition, Springer, 1973.
  `weil-1973-basic-number-theory`, SHA-256
  `32fff78f8ccc5d6378907941e26746c34e20fc3adf5096508844cfe8a301e33b`. Chapter I, §3, Theorem 5(b), pp. 11–12;
  §4, Theorem 6, pp. 12–13.
