# Local transfer on separated generators

Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 45–46,
(1.5.3)–(1.5.5) and Theorem 1.5.2, and Mok, arXiv:1206.0882v5,
pp. 34–35, (2.5.1)–(2.5.8) and Theorem 2.5.2, use restricted packet
products and component characters to describe a discrete Hecke module.
`SliceTransferStatement` is a derived step for comparing the traces of such
products with a weighted endoscopic expansion at a fixed radius and class.
The local distributions here are traces on tests. Component pairings are
separate scalars in `EllipticData.Values`.

Work over a number field with an affine, locally finite type Hecke stage,
a discrete model, a label map, a radius and a label. The Levi family has a
finite dimensional real inner product height space with its Borel structure,
finitely many indices and finitely many regular classes at each index. Fix a
Hecke system with class parts, symmetries and an occurrence model. Use one
initial finite set for the local models, admissible Hilbert factors, Haar
factors and slice family. Assume coverage by the prescribed compact subgroups,
`SliceFactorsStatement`, `SliceBoundsStatement` and `LocalModels.Completes`.

At each slice assume one of the following two sets of data.

* `EllipticSlice` requires empty proper selection and an elliptic orbit
  enumeration with its weights, signs and distinguished shift. For every
  generator, separated presentation and compatible family of finite
  Schwartz–Bruhat tests, require a matching lift with the stable expansion,
  product normalization and local transfer of `EllipticData.Values`.
  `LocalModels.values` uses the archimedean integrated traces and the smooth
  finite distributions for the same local measures. Its zero extension away
  from the displayed places never enters the product.
* `ProperSlice` requires an empty ambient copy type, the single-fibre
  comparison, and component forms with their finite-place product, adjoint
  sign and sigma statements. Assume descent and reciprocal scalars for one
  system of fibres, and a matching lift on every generator with both
  expansions of `ProperExpansions` using the same real multiplier. The proper
  term can be nonzero.

Then `OccurrenceModel.SliceIdentity` holds. Indeed, the bounds make the
finite factors of a nonzero separated generator compactly supported and
left invariant under open subgroups. Completion therefore preserves their
character values. The elliptic orbit sum gives the packet projection and
empty selection kills the proper term. In the second case the projection
vanishes, and the comparison of the two expansions identifies the weighted
sum with the proper term.

The hypotheses retain the actual transfer and descent conditions. This
statement neither assigns local models to labels nor determines the
ambient copy type, global sign or multiplicities.
