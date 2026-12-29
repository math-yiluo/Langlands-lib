# Outer automorphisms and coefficients of the regular elliptic triples of SL₂

The module `Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferCoefficient`
proves the second conjunct of
`Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferStatement` for an
arbitrary `TransferIndex I e M R`, where `R : TripleSection F L` is a section of the
equivalence classes of general elliptic triples (`GaloisEllipticTriple`). Its
three hypotheses describe the coefficients, regular pairs and strong classes.

- `GaloisTransfer.RegularCoefficientStatement` (the relative Tamagawa factors of the
  coefficient dictionary for general elliptic triples, Kottwitz (1986), §9),
- `GaloisTransfer.EndoscopicPairCorrespondenceStatement` (the torsor of classes
  of a triple over one regular pair under the outer group, Kottwitz (1986), Lemma 9.7),
- `SL2.StrongIndexStatement` (the strong classes of elliptic trace and their Kottwitz
  groups of order two).

It also uses the proved theorem `SL2.realization` of `SL2.RealizationStatement` (the
split group is quasi-split and simply connected, and every nonsquare gives a torus
model).

The result is `GaloisTransfer.SL2.coefficients_of`. Write `C = R.coeff i` for the
coordinates of the coefficient dictionary that the section attaches to the triple
`i`, with relative factors `C.G.tau` and `C.H.tau`. The dictionary coefficient is
`i.val.D.value C = C.G.tau · C.H.tau⁻¹ · |Out|⁻¹` (`ExtensionDatum.value`). For the
identity triple `B.index none` the outer group is trivial and both relative factors
and the coefficient equal `1`. For the torus triple `B.index (some E)` the outer
group has order `2`, the relative factors are `1` and `2`, and the coefficient equals
`D.iota = 1/4` for every `D : TorusDatum E`.

## Transported choices

`TransferCoefficient.transport` composes the maximal torus and the derived cover of a
choice `a : Choice k G` with an isomorphism `G ≅ G'`, using
`IsMaximalTorus.comp_iso_iff`, `IsDerivedSubgroup.comp_iso` and
`IsConnectedReductive.of_iso`.

If the torus inclusion is an isomorphism, the derived subgroup is trivial
(`IsDerivedSubgroup.comp_eq_one`), so the preimage torus maps trivially
(`scToTorus_eq_zero`) and the coroot image vanishes (`corootImage_eq_bot`).

## Relative factors

`groupTau a` is `tauOne` of the Galois action on `X_*(T)/X_*(T_sc)`.

- In `groupTau_eq_one`, the preimage torus maps isomorphically, so this quotient is
  zero. The fixed dual has one element and `SL2CoefficientProof.kerOne_card_eq_one`
  gives a denominator of one, so `groupTau a = 1`.
- In `groupTau_eq_two`, the torus is the whole group, so the quotient is the whole
  cocharacter lattice (`Submodule.quotEquivOfEqBot`). If the fixed dual torus has order
  two and the Galois kernel is the fixing group of a quadratic field, the component
  group has order two and the kernel order is one (`SL2CoefficientProof.isCyclic_of_ker`),
  so `groupTau a = 2`. `ker_eq_of_equiv` transports the kernel along the equivariant
  isomorphism.

## Points

- `exists_not_isSquare` obtains a nonsquare in the number field from
  `Langlands.Global.exists_nonsquare_near_neg_one` with no prescribed places.
- `nonempty_ellipticTrace` uses the trace `t = 2(1 + d)/(1 - d)` of a nonsquare
  parameter `d`. This trace is
  elliptic, since `t² - 4 = 16d/(1 - d)²`.
- `nonempty_regularPoints` uses `((1 + d) + 2η)/(1 - d)` with `η² = d` for a
  nonsquare `d`. This element has norm one and nonzero imaginary part.

## Orders of the outer groups

Both counts apply `EndoscopicPairCorrespondenceStatement` to one class and one pair,
which gives `Nat.card (PairFibre M A p) = Nat.card A.D.Out`, and compute the fibre
through the classes of the transfer.

- In `card_out_neutral`, for `NeutralTransfer e M A` and an elliptic trace `t`, the fibre
  over the pair `(e t, 1)` is the single class of `t`, since `e` is injective.
- In `card_out_torus`, for `TorusTransfer I e M A E`, a regular point `z` and the
  nontrivial element `κ` of the Kottwitz group of order two, the fibre over
  `(e (I.tr ⟨E, z⟩), κ)` consists of the classes of `z` and of `z⁻¹`, by
  `TraceIndex.fibre`.

## The coefficients

`TransferCoefficient.splitSetting` is the split group as its own quasi-split inner
form (`InnerIdentification.refl`) with the choice of a torus model. By
`RegularCoefficientStatement` the factor `G.tau` of every triple is `groupTau` of that
choice, which is `1`, and `H.tau` is `groupTau b` for every choice `b` of the
endoscopic group. The two cases use different transported choices.

- For the identity triple, `b` is the torus model transported along the isomorphism
  of `NeutralTransfer`. The composite of its covering map and derived inclusion
  is an isomorphism, so the preimage torus maps
  isomorphically to the torus (`Elliptic.isIso_scToTorus_of_isIso` of the module
  `Langlands.Stabilization.Elliptic.RepresentativeTransport`), so
  `H.tau = 1`.
- For the torus triple, `b` is the whole torus (`wholeTorusChoice`) transported along
  the isomorphism of `TorusTransfer`. Its Galois kernel is the fixing group of `E`
  (`normOne_comparison`) and its fixed dual torus has order two
  (`normOne_kottwitzGroup`), so `H.tau = 2`.

`RegularCoefficientStatement` also gives
`A.D.value C = groupTau S.a · (groupTau b)⁻¹ · |Out|⁻¹`. The proof unfolds
`ExtensionDatum.value` and obtains `1` and `1/4`. `D.iota = 1/4` is a conjunct of
`Coefficient.sl2Coefficient`.
