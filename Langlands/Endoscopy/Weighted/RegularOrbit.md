# Fixed regular orbits and integral coordinates

The stable parameter sets in Waldspurger §7.1, pp. 1810–1811, are
described using Galois fixed points on Levi Weyl orbits.
`RegularOrbitStatement` isolates the restrictions needed to apply the
two equivalences of [`PairedOrbit`](PairedOrbit.md) to such orbits.
Its input is a common pinned action, a pair of Levis, a graded field,
the unit conditions of [`ToralLabel`](ToralLabel.md) in both coefficient
fields and two orbit equivalences with the prescribed formulas on
representatives.

* `ToralOrbit.Regular` requires a representative regular for the
  **ambient** root system. This tests nonvanishing in the field. It
  imposes no regularity on the reduction.
* `ToralOrbit.InPiece P r` asks that for some representative all
  integral character evaluations have valuation at least \(r\). At
  depth zero this is the integral Cartan lattice condition.
* `ToralOrbit.IsFixedBy` tests whether every representative is carried
  into its original orbit under the prescribed change of character
  coordinates and values. For `LabelOrbit.IsFixedBy`, the change of
  values may depend on the depth. For an action normalizing the Levi
  Weyl group this is the ordinary fixed point test on the quotient.
  Quantification over representatives makes the test meaningful for
  the more general changes of values allowed here.

The assertion is that these tests hold on one side if and only if they
hold at its image on the other. In the fixed point tests one takes the
two pinned actions of the same group element and identical additive
changes of values. Thus the statement can be applied separately to
each operator specifying a Galois action. The filtration assertion
comes from clearing the rational pullback in both directions and
cancelling a unit in the graded pieces. It does not identify the
integral lattice with the image of an integral conjugacy class.

This is a consequence of the joint orbit comparison for the rational
Lie map of Halleck-Dubé §17. The fixed point test and valuation bound
separate the two conditions used for stable parameters and for lattice
support.

## Sources

* J.-L. Waldspurger, *Endoscopie et changement de caractéristique, intégrales orbitales pondérées*, §§6.1–2, pp. 1795–1796 and §7.1, pp. 1809–1811. `waldspurger-2009-changement-integrales-ponderees`, SHA-256 `583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.
* Halleck-Dubé, Definitions 17.1, 17.3–4 and Proposition 17.5, pp. 172–173. `halleck-dube-2611-26750-v1`, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.
