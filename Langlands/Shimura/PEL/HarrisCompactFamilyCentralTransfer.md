# Restricted compact equivalences from the compact part of `K∞`

Let `G` be the real points of the Harris similitude group, `K∞ = D.archimedeanCentralizer C`
the stabilizer of the Kottwitz homomorphism, and `K` the maximal compact subgroup of the
linear real reductive realization `Langlands.RealReductive.harrisSimilitude D C`. The Harris
compact equivalences `HarrisCompactFamilyEquivalent` and `HarrisCompactVirtualZero` (module
`Langlands.Shimura.PEL.HarrisEulerPoincareTemperedExtensionReduction`) ask for linear
equivalences of sums of `K∞`-finite parts that commute with all of `K∞`. Results about
Harish-Chandra modules of a real reductive group, such as the determination of the compact
restriction by the multiplicities of the `K`-types in `KTypeMultiplicityStatement`, give
equivalences that commute with `K` only. This module passes from `K∞ ∩ K` to `K∞` when all
the terms have the same central character.

## Results

- `compactAction_central_of_hasCentralCharacter`: if `P` has central character `χ`
  (`HasCentralCharacter σ P.linearAction χ`), a central element `z` of `G` that lies in `K∞`
  acts on the finite part of `P` by the scalar `χ z`. The finite part is a subrepresentation of
  the restriction of the action to `K∞`, so this is the central character applied to vectors of
  the finite part.
- `harrisCompactFamilyEquivalent_of_central_decomposition`: let `K'` be a subgroup of `G` such
  that every `k ∈ K∞` is a product `z c` with `z` central and `c ∈ K∞ ∩ K'`. Let `P` and `Q`
  be families of `RealRepresentation D C` whose terms all have the central character `χ`. Then
  a linear equivalence `e` of the products of the finite parts that commutes with the elements
  of `K∞` lying in `K'` gives `HarrisCompactFamilyEquivalent D C P Q`.
- `harrisStabilizer_central_decomposition`: given
  `Langlands.RealReductive.Bridge.HarrisSimilitudeGroupBridge D C`, every element of `K∞` is a
  central element times an element of `K∞ ∩ K`.
- `harrisCompactFamilyEquivalent_of_maximalCompact`: the previous two results together, for
  `K' = K`.
- `harrisCompactVirtualZero_of_maximalCompact`: the same for the virtual form. If all terms of
  a family `P` with integers `a` have the central character `χ`, an equivalence between the
  sum of the positive terms and the sum of the negative terms, with their multiplicities, that
  commutes with `K∞ ∩ K` gives `HarrisCompactVirtualZero D C P a`.
- `HarrisCompactFamilyCentralTransferStatement` states the transfer for families indexed by
  types in `Type`, with the group clause of the similitude bridge as hypothesis.
  `harrisCompactFamilyCentralTransferStatement` proves it.

The group clause `HarrisSimilitudeGroupBridge` and the central character are hypotheses here.
This module does not prove the group clause.

## Proof

Take `k ∈ K∞`. The decomposition gives `k = z c` with `z` central and `c ∈ K∞ ∩ K'`. Then
`z = k c⁻¹` lies in `K∞`, so `k` is the product of `z` and `c` in `K∞`, and the action of `k`
on each finite part is the action of `c` followed by the action of `z`. By
`compactAction_central_of_hasCentralCharacter`, `z` acts by the scalar `χ z` on every term of
`P` and of `Q`. The equivalence `e` is `ℂ`-linear, so it commutes with this scalar. By
hypothesis it commutes with `c`. Hence it commutes with `k`.

For `harrisStabilizer_central_decomposition`, the group clause writes `k = a c` with `a` in the
split component of `harrisSimilitude D C` and `c ∈ K∞ ∩ K`. The split component lies in the
centre of `G` (`Langlands.RealReductive.Bridge.harrisSimilitude_splitComponent_le_center`).
`HarrisCompactVirtualZero` is by definition `HarrisCompactFamilyEquivalent` for the families of
the positive and the negative terms, so the virtual form is a special case.

## Mathematical origin

The real group of Kottwitz 1992, §1 and §3, printed pp. 654–659
(`kottwitz-1992-lambda-adic-simple-shimura`), has the identity component `A_G(ℝ)⁰` of its
split centre made of positive real scalars. The stabilizer `K∞` of the Kottwitz homomorphism
contains `A_G(ℝ)⁰`, and `K∞` is `A_G(ℝ)⁰` times a compact group; this is the group clause of
`HarrisSimilitudeGroupBridge`. On a representation with a central character, `A_G(ℝ)⁰` acts by
scalars. So an equivalence of representations of the compact part, between representations on
which `A_G(ℝ)⁰` acts by the same character, is an equivalence of representations of `K∞`. In
the bridge from the general statements of `notes/representation/real-reductive-groups-design.md`
to `HarrisCommonBasicTraceExpansionStatement` (§5.7 of that note), this is the step that turns
the `K`-equivalence given by the multiplicities of `K`-types into the `K∞`-equivalence of
`HarrisCompactVirtualZero`.
