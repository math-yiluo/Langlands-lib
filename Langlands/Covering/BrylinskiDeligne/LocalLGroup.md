# Weissman's L-group of a Brylinski–Deligne cover over a `p`-adic field

Let `F : PadicField p` be a finite extension of \(\mathbb Q_p\), with its canonical
topology, valuation and local-field structure (`F.canonicalTopologicalData`), and let
\(W_F\) be its local Weil group `Weil.Local.localWeilGroup F`. This module specializes the
L-group extension of a lattice datum
(`Langlands.Covering.BrylinskiDeligne.FundamentalExtension`) to the data of Gan–Gao §5.2:
the pairing is the \(n\)-th Hilbert symbol of \(F\), the kernel is mapped into the centre
of the complex dual group (`Langlands.Covering.BrylinskiDeligne.DualGroup`), and the
quotient \(F^\times/F^{\times n}\) is reached from \(W_F\) through local reciprocity.
The reciprocity map to the quotient and the Hilbert pairing are universe-polymorphic in
\(F\). The L-group uses `F : PadicField.{0} p` because the construction of the pinned dual
group places \(F\) and \(\mathbb C\) in the same universe.

## From the Weil group to \(F^\times/F^{\times n}\)

- `weilPowerClass F n : localWeilGroup F →* UnitsModPow F.Carrier n` is the composite of
  `LocalFactor.RankOne.reciprocityUnits F (LocalClassField.canonicalStandaloneReciprocity F)`,
  the projection of \(W_F\) to its abelianization followed by the reciprocity isomorphism
  \(W_F^{ab}\cong F^\times\), with the quotient map \(F^\times\to F^\times/F^{\times n}\)
  (`weilPowerClass_apply`). The reciprocity isomorphism is
  `canonicalStandaloneReciprocity F`, the isomorphism supplied by the theorem
  `geometricWeilReciprocityExistenceUniqueness`, which states that a topological isomorphism
  satisfying `GeometricWeilReciprocityRelation` exists and is unique. It is geometrically
  normalized: it sends a geometric Frobenius to an element of valuation one
  (`LocalFactor.RankOne.reciprocityUnits_geometricFrobenius`).
- `weilPowerClass_surjective` proves that the map is onto. The projection to the
  abelianization is a quotient map, the reciprocity map is an isomorphism and the quotient
  map to \(F^\times/F^{\times n}\) is onto.

`weilPowerClass` uses this geometric normalization for the natural projection
\(W_F\to F^\times/F^{\times n}\) in Gan–Gao §5.2.

## The Hilbert pairing

For `hζ : (primitiveRoots n F.Carrier).Nonempty`, so that \(\mu_n(F)\) has \(n\) elements,
and a character `ε : rootsOfUnity n F.Carrier →* ℂˣ`:

- `complexHilbertPairing F n hζ ε` is the bimultiplicative pairing on
  \(F^\times/F^{\times n}\) induced (`KTheory.pairingOnUnitPowerQuotient`) by the
  Hilbert pairing `KTheory.hilbertNormResiduePairing hζ`, followed by `ε`.
- `complexHilbertPairing_mk` gives its value on the classes of \(a,b\in F^\times\) as
  \(\varepsilon((a,b)_n)\), where \((a,b)_n\) is `KTheory.hilbertNormResidue hζ a b`, the
  arithmetic Artin symbol of \(a\) acting on an \(n\)-th root of \(b\) (Milnor §15,
  Remarks 15.9–15.10, pp. 151–152).

Gan–Gao view \(\mu_n(F)\) as a subgroup of \(\mathbb C^\times\). The construction takes
any homomorphism `ε`, including the embedding used in the source. It uses the topology,
valuation and local-field structure of `F.canonicalTopologicalData` as local instances.

## The L-group

For an affine group scheme `G` over \(F\) with split pinning `P`, a Weyl-invariant
quadratic form `Q`, a lattice datum `𝔈 : LatticeDatum P Q E` (the extension of \(Y\) by
\(F^\times\) and the comparison \(f\) of a Brylinski–Deligne datum \((Q,\mathcal E,f)\)), a
positive integer \(n\), `hζ` and `ε`:

- `LocalLGroup F 𝔈 n hζ ε` is the group `LGroup 𝔈 n h ζ ρ` with
  `h = complexHilbertPairing F n hζ ε`, `ζ = dualCentreCharacter Q n` and
  `ρ = weilPowerClass F n`.
- `localLGroupExtension F 𝔈 n hζ ε` is the extension

  \[
  1\to\overline G^\vee(\mathbb C)\to {}^L\overline G\to W_F\to 1
  \]

  with kernel `DualGroupPoints Q n`. The fundamental extension \(E_1+E_2\) of
  \(F^\times/F^{\times n}\) by \(\operatorname{Hom}(Y_{Q,n}/Y^{sc}_{Q,n},\mathbb C^\times)\),
  built with the Hilbert pairing, is pushed out along `dualCentreCharacter Q n` into the
  centre of \(\overline G^\vee(\mathbb C)\) and pulled back along `weilPowerClass F n`
  by `lGroupExtension`.
- `localLGroupKerSplitting F 𝔈 n hζ ε` is the canonical splitting over
  \(W_{F,n}=\ker(W_F\to F^\times/F^{\times n})\) (`lGroupKerSplitting`), and
  `localLGroupExtension_rightHom_kerSplitting` states that it is a section over
  \(W_{F,n}\). The composite is the inclusion of the kernel by definitional equality.

The second twist \(E_2\) pulls the dual character extension back along
\(a\mapsto\chi_a\), with \(\chi_a(b)=h(b,a)=\varepsilon((b,a)_n)\).
With the embedding used by Gan–Gao, this is the isomorphism in (5.2).
The first twist \(E_1\) has cocycle \(c_1(a,b)(y)=\varepsilon((a,b)_n)^{Q(y)}\).

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018). Section 5.2, printed pp. 213–215, gives the first
  twist cocycle, the second twist (5.2) with the map \(a\mapsto(b\mapsto(b,a)_n)\),
  the pushout and pullback of their Baer sum, and the canonical splitting over \(W_{F,n}\).
  The source ID is `gan-gao-2018-langlands-weissman-program`, SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72
  (1971). Remarks 15.9–15.10, printed pp. 151–152, give the Hilbert symbol with the order
  of arguments and the arithmetic normalization used by `KTheory.hilbertNormResidue`.
  The source ID is `milnor-1971-introduction-algebraic-k-theory`, SHA-256
  `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
