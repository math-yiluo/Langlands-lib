# Construction of the ordinary parameter of the inducing occurrence

`starSourceField` proves `StarSourceFieldStatement`, the fixed-field
construction of the inducing data and the source used in the scalar
calculation of AGIKMS (arXiv:2410.13504v3) §7.1. The statement's hypotheses
and universe parameters are kept unchanged.

## The full ordinary parameter

Fix the data of the statement and a `StarStandardRow` `X` at the residual
occurrence `d`. The theorem `StarFieldModels.tempered_param`, applied to the
tempered key `X.y`, gives an ordinary parameter `φ` of degree
`X.y.G.degree` on the Weil group of the fixed field times `SL₂`, together
with an Arthur representative of `X.y.ψ` whose character agrees with that of
`φ` through the coordinates `M.move X.y`.

Form the multiset of pieces consisting of `φ` and of the segment parameters
`E.segment s` for `s` in the multisegment `X.m`, paired with their duals
(conjugate duals in the unitary case) by `StandardParameter.paired`. Its
total degree is the residual degree: `degree_paired` says that pairing
doubles the degree, so the total is
`X.y.G.degree + 2 * (X.m.map S.size).sum`, and the rank equation
`X.degree` identifies this with `p.residual.G.degree`.
`StandardParameter.realizes_of_degree` then gives an ordinary parameter `φ₀`
of the residual degree that realizes this multiset.

## The inducing data

`starInducingField`, applied with the given models, coordinates, block
parameters, character, measure and presentation and with the parameter `φ₀`,
gives `A : StarInducing p` with `A.j = j`, `A.F.place A.base = P`,
`A.F.a = 1`, the prescribed additive character and measure, residual
ordinary parameter `A.F.φπ₀` heterogeneously equal to `φ₀`, first tensor
factor `A.F.δ` heterogeneously equal to `M.first (p.gl j)`, and Weil label
`A.F.ρ` heterogeneously equal to `wdWeil (artinNorm P.F P.E) (M.first (p.gl j))`,
the restriction of that first factor to the graph of the norm diagonal. The
place `P` and the index `j` are then replaced by `A.F.place A.base` and
`A.j`.

## The source

The `StarSource` structure `Q` is assembled field by field.

- The supercuspidal label, multisegment, tempered key, family relation,
  temperedness, occurrence and standard module are those of `X`.
- The coordinates of the tempered key are `M.move X.y` with the agreement
  `M.agrees X.y`; the tempered parameter and its Arthur representative are
  those from `tempered_param`.
- The Weil representatives of the labels, with their irreducibility and
  continuity, and the segment parameters are those of `E`; the entry formula
  of each segment is `E.coord.formula`.
- Marking. `X.marked` identifies the constituents of the Weil representative
  of `X.ρ` with those of `wdWeil (artinNorm P.F P.E) (M.first (p.gl j))`,
  of degree `lDim (p.gl j)`, while `A.F.ρ` has degree `A.F.h`. Since
  `A.ldim` gives `lDim (p.gl A.j) = A.F.h * A.F.a` and `A.F.a = 1`, the
  degrees agree, and the private lemma `constituents_heq` transports the
  constituents to those of `A.F.ρ`.
- Decomposition. The private lemma `realizes_heq` transports the realization
  of the multiset by `φ₀` to `A.F.φπ₀` along `A.degree₀`, the equality of
  the residual degree with the degree of the factor data.
- Tempered tails. The private lemma `family_trans`, proved by case analysis
  on the group indices, shows that the ambient group and the group of `X.y`
  lie in the same family, by transitivity through the residual group.
  `starCentralField` applied to `A`, `M`, `A.F.a = 1`, the identification of
  `A.F.δ`, the label `X.ρ`, the key `X.y` and the occurrence `X.c` gives the
  packet membership of every tempered representation permitted by
  `HNTTempered`. Its odd-length hypothesis is supplied by the central
  induction model `X.central`, after `A.adim` rewrites the Arthur length of
  `p.gl A.j` as `A.F.b`.

The remaining conclusions of the statement, the identifications of the
label, multisegment, key, occurrence, Weil representatives and segment
parameters of `Q` with those of `X` and `E`, hold by reflexivity.
