# Global functions and fibres of a regular proper model

Let \(R\) be a discrete valuation ring with fraction field \(K\). The generic
curve is smooth, proper and geometrically connected of dimension one over
\(K\). Its regular proper model is flat over \(R\) and comes with the
generic-fibre pullback identification.

`regularProperModelGlobalSectionsIso` is the canonical isomorphism from \(R\)
to the global functions on the model.
`regularProperModel_globalSections_isIso` proves that the global-sections
map is invertible. Properness makes the functions
integral over the base, and the flat model square makes restriction to
the generic fibre injective. The generic curve has only fraction-field
constants. The valuation ring is integrally closed in its fraction
field, so every global function comes from it.
`regularProperModel_geometricallyConnected` applies affine Stein
factorization with its base factor an isomorphism. Theorem 53.5 gives
geometrically connected fibres of the first factor, hence of the model map.
In *Semistable Reduction*, Lemma 9.4 deduces connectedness of the special
fibre from the geometric connectedness criterion in *More on Morphisms*,
Lemma 53.6.
The connected and locally Noetherian regular model is integral by
`regularProperModel_isIntegral`.

`regularProperModel_fibre_component_dim` compares local fibre dimension
at the generic point of the total space with local fibre dimension at
the generic point of each irreducible component of any fibre. The total
space is irreducible because it is connected and regular. Flatness and
local finite presentation preserve the local fibre dimension along the
specialization. The generic curve has dimension one, and local fibre
dimension at a component's generic point is its dimension.

## Sources

- The Stacks Project, *Semistable Reduction*, version ed88ff78,
  Situation 9.3 and Lemma 9.4 (p. 36).
  [Tag 0C61](https://stacks.math.columbia.edu/tag/0C61),
  [Tag 0C62](https://stacks.math.columbia.edu/tag/0C62)
- The Stacks Project, *More on Morphisms*, snapshot 2026-11-06,
  Lemma 22.10 (p. 64), Theorem 53.5 and Lemma 53.6 (pp. 159–160).
  [Tag 054U](https://stacks.math.columbia.edu/tag/054U),
  [Tag 03H2](https://stacks.math.columbia.edu/tag/03H2),
  [Tag 0AY8](https://stacks.math.columbia.edu/tag/0AY8)
