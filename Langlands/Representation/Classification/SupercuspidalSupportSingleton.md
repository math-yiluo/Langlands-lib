# Supercuspidal supports with one member

Module `Langlands.Representation.Classification.SupercuspidalSupportSingleton`, namespace
`Langlands.PadicField.TopologicalData`. For a p-adic field `F` with topological data `T`, the
module relates supercuspidality of an irreducible representation of `GL_n(F)` to its
supercuspidal supports (`IsSupercuspidalSupport`, Zelevinsky 1980, 1.10) having a single
member.

## Results

- `IsSupercuspidalSupport.isIrreducible`: a representation with a supercuspidal support is
  irreducible (the definition requires it).
- `isSupercuspidal_of_isSupercuspidalSupport_singleton`: if `π` has the supercuspidal support
  `{d}` for one cuspidal datum `d`, then `π` is supercuspidal.
- `card_eq_one_of_isSupercuspidalSupport_of_isSupercuspidal`: if `n > 0` and `π` is irreducible
  and supercuspidal, every supercuspidal support of `π` has exactly one member.

## Proofs

- *Singleton support gives supercuspidality.* Unfold the support: an ordering of `{d}` has one
  member `ρ 0`, a supercuspidal representative `A 0` of it, and `π` is an irreducible
  subquotient of the normalized product `X` of the one-block shape. The one-block product is
  `A 0` after rank transport (`singleBlockNormalizedProductEquiv`, `castRankEquiv`). Hence `X`
  is irreducible (`isIrreducible_castRank`) and supercuspidal
  (`Classification.SegmentSocleDerivativesProof.isSupercuspidal_castRank`). An
  irreducible subquotient of an irreducible representation is equivalent to it
  (`Classification.LeftCuspidalDerivative.nonempty_equiv_of_isSubquotient_irreducible`), so `π`
  is supercuspidal (`GeneralLinear.isSupercuspidal_of_equiv`).
- *Supports of a supercuspidal representation.* With the carrier universe of the classes
  equal to that of `π`, the pair `⟨π, irreducible, supercuspidal⟩` is itself a supercuspidal
  representative `A`, and `π` has the support `{⟨n, A.isoClass⟩}`
  (`Classification.SegmentSocleDerivativesProof.isSupercuspidalSupport_singleton`). By
  uniqueness of the supercuspidal support (`glSupercuspidalSupportUniqueness`, Zelevinsky 1.10)
  every support of `π` is this singleton.

## Sources

A. V. Zelevinsky, *Induced representations of reductive p-adic groups II*, Ann. Sci. ENS
(1980), Proposition 1.10 gives existence and uniqueness of supercuspidal support (printed
p. 174, PDF p. 11). Source ID `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`. The singleton results are the case of a
support with one member: the representation is then supercuspidal, and a supercuspidal
representation has itself as its only support.
