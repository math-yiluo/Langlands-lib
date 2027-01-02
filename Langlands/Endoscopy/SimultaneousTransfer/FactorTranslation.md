# Relative factors under rational translations

Fix a matching index \(x\), a comparison index and a topological group
\(H\) of displacements. `Bifactor.Translation` describes the root terms at
\(x\) and the joint pairing at these two indices by data on \(H\).

* `RootTerm.NormCharacter` multiplies the central root norm by a character
  of \(H\) with values in the units of the root field. It includes continuity
  in this field, the topological hypotheses of `RootTerm.Motion` and
  continuity of the root's χ-data.
* `PairingTerm.RationalShift` is a homomorphism \(s\) into the degree-one
  group fixed by Galois. Assume regularity of the unit cochain and
  continuity of pairing \((1,s(h))\) with the given dual cycle. The fixed
  point equation makes this a total cycle. Multiplying a geometric cycle
  by it leaves the degree-zero cochain unchanged and preserves the
  differential equation because the factors \(s(h)^{-1}\) and
  \(\sigma s(h)\) cancel.

The condition `Describes` at a displaced index compares the translated
root norms to the new terms up to reindexing and field transport. For the
joint term it requires an adjoint comparison of complexes allowing
boundaries on both sides.

`Translation.variation` assumes \(H\) nonarchimedean and a displacement
function tending to the identity and taking that value at the center.
When `Describes` holds eventually, continuity gives each root motion and
the rational shifts give the pairing variation. Thus `FactorVariation`
applies to any relative factor with these comparisons. The existence of
the characters and of the comparisons is a separate geometric input.

This criterion is derived from the root product and the joint pairing
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.1–I.2.2, pp. 28–33 and I.2.4, pp. 34–35.
