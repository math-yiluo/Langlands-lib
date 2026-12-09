# Theorem II.2.1 of Kazhdan and Patterson at the finite places, from its global inputs

Theorem II.2.1 of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2,
printed p. 118) describes the exceptional representation \(V_\theta\), the span of the residues
\(\theta(\cdot, f)\), \(f \in \mathcal F_0(\omega)\), of their Eisenstein series at an exceptional
quasicharacter \(\omega\). The Library states its finite-place part as
`Langlands.KazhdanPatterson.KPThetaFiniteComponentStatement`: at every finite place \(v\), \(V_\theta\)
is isotypic, under right translation by the local cover, of type the image
\(V_0(\omega_v) = I(V(P))\) of the standard intertwining integral of the longest Weyl element
(`IsRightTranslationIsotypic`, `kpPrincipalSeriesIntertwinerImage`). The module
`Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentReduction` proves, by linear algebra, that
this statement follows from three Library statements about the residue map \(\theta\):

- `KPExceptionalResidueStatement`: a residue \(\theta\) exists and commutes with right translation
  on \(\mathcal F_0(\omega)\);
- `KPExceptionalResidueLocalFactorizationStatement`: \(\mathcal F_0(\omega)\) is spanned by the
  images of the linear maps \(T : V(P) \to \mathcal F_0(\omega)\) that intertwine the principal
  series with right translation and along which \(\theta\) kills the kernel of \(I\);
- `KPExceptionalResidueNonvanishingStatement`: some \(\theta(f)\), \(f \in \mathcal F_0(\omega)\), is
  nonzero.

The linearity of \(\theta\) on \(\mathcal F_0(\omega)\) is proved in
`Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLinearity`
(`IsKPExceptionalResidue.map_add_smul`).

## Results

- `exists_comp_eq_of_surjective`: a linear map `f` vanishing on the kernel of a surjective linear
  map `q` factors as `f = φ ∘ q` (through `LinearMap.quotKerEquivOfSurjective` and
  `Submodule.liftQ`).
- `isRightTranslationIsotypic_iff`: `IsRightTranslationIsotypic ρ j W` holds exactly when some map in
  `rightTranslationIntertwiners ρ j W` is nonzero and `W` lies in the supremum of their ranges. It
  holds by definition.
- `isRightTranslationIsotypic_of_factorization`, the abstract form of the argument. Let `ρ`, `ρ'`
  and `ρ₀` be representations of a group `G`, `I : ρ → ρ'` an intertwining map, `q : V → V₀` a
  surjective linear map intertwining `ρ` with `ρ₀` whose kernel lies in that of `I`, `j : G →* X` a
  homomorphism and `F` a space of functions on `X`. Let `θ` be additive and homogeneous on `F` and
  commute there with right translation through `j`. Suppose `F` lies in the span of the ranges of
  the maps `T ∈ rightTranslationIntertwiners ρ j F` with `θ (T x) = 0` whenever `I x = 0`, and some
  `θ f`, `f ∈ F`, is nonzero. Then the span `W` of `θ '' F` satisfies
  `IsRightTranslationIsotypic ρ₀ j W`. Proof: for each such `T`, the linear map `x ↦ θ (T x)` kills
  the kernel of `q`, so it factors as `Φ ∘ q`. The map `Φ : V₀ → W` intertwines `ρ₀` with right
  translation, because `q`, `T` and `θ` do. The elements `f ∈ F` with `θ f` in the span `N` of the
  ranges of all intertwining maps `V₀ → W` form a subspace that contains the range of every
  admissible `T`, hence contains `F`; so `W ≤ N`. If every intertwining map were zero, `N` would be
  zero, contradicting the nonvanishing of some `θ f`.
- `kpThetaFiniteComponentStatement_of_inputs`: `KPExceptionalResidueStatement`,
  `KPExceptionalResidueLocalFactorizationStatement` and `KPExceptionalResidueNonvanishingStatement`
  imply `KPThetaFiniteComponentStatement`, all in the same universe. The hypotheses of the target
  are passed to the three inputs, and `isRightTranslationIsotypic_of_factorization` is applied
  with `q` the corestriction `I.toLinearMap.rangeRestrict` of the intertwining integral to its
  range, which is the space of `kpPrincipalSeriesIntertwinerImage`, and `ρ₀` the representation of
  that subrepresentation. The linearity of \(\theta\) comes from
  `IsKPExceptionalResidue.map_add_smul`, the meromorphy of the `Λ i j` it needs from
  `HeckeCharacter.IsCompletedLFunction`. The input statements and the target spell the section
  space with the same arguments; their types agree up to proof terms, which the final step checks
  with reducible transparency.
- `KPThetaFiniteComponentReduction`: the proposition that `KPExceptionalResidueStatement`,
  `KPExceptionalResidueLocalFactorizationStatement` and `KPExceptionalResidueNonvanishingStatement`
  together imply `KPThetaFiniteComponentStatement`, all at the same universe level.
- `kpThetaFiniteComponentReduction`: the proof of that proposition, by
  `kpThetaFiniteComponentStatement_of_inputs`.

## Comparison with the source

Theorem II.2.1 of Kazhdan and Patterson (§II.2, p. 118) concludes that \((\pi_\theta, V_\theta)\)
is the restricted tensor product over the places of the representations \(V_0(\omega_v)\), the image
of the local intertwining operator \(I_{w_0}\) on \(V(\omega_v)\) discussed in §I.2. Their proof
refers to Theorem II.1.4. The factorization behind it is on p. 114: the constant term of
\(\theta(\cdot, f_0)\) is the normalized global intertwining operator \(\tilde I_{w_0}(f_0, \omega)\),
and on pure tensors \(f_* = \bigotimes_v f_{*,v}\) of the second realization \(\mathcal F_*(\omega_*)\)
of the induced space (p. 109) this operator is a nonzero constant times
\(\bigotimes_v I''_{w_0,v}(f_{*,v})\). The normalized local operators \(I''_{w_0,v}\) of p. 112 are
the local intertwining operators \(I_{w_0,v}\) multiplied by local normalizing factors, which
include local \(\varepsilon\)-factors. The display on p. 114 gives the constant as a product of
inverse zeta values only. With the \(I''\) of p. 112 the constant also carries the factor
\(\prod_{\alpha > 0} \varepsilon(\omega_\alpha^n)^{-1}\): divide the second display of p. 112 for
the long element by \(\prod_{\alpha > 0} L(\omega_\alpha^n)\) and apply the Hecke–Tate functional
equation \(L(\chi) = \varepsilon(\chi) L(\|\cdot\|_{\mathbb A} \chi^{-1})\) of p. 111. The display
omits this factor. It is nonzero, so the constant is nonzero in either case.

`KPThetaFiniteComponentStatement` is the consequence of the theorem at a single finite place \(v\):
\(V_\theta\) is isotypic of type the image of the local intertwining integral \(I\) of the longest
Weyl element (`kpPrincipalSeriesIntertwinerImage`), the space \(V_0(\omega_v)\) of the theorem.
Multiplying \(I\) by a nonzero scalar, as a normalization does where its factor is finite and
nonzero, does not change this image. The module does not use the tensor product over the places. It
derives the single-place statement by linear algebra from three statements about \(\theta\) and
\(I\) at \(v\) (equivariance, local factorization and nonvanishing), which are stated in their own
modules and not proved here.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. PDF page = printed page − 33. §II.1, printed p. 109: the realizations
  \(\mathcal F_0(\omega_0)\) and \(\mathcal F_*(\omega_*)\); p. 111: the Hecke–Tate functional
  equation; p. 112: the normalized local operators \(I''_{w,v}\); pp. 113–114: the residue \(\theta(g, f_0)\), its constant term
  \(\tilde I_{w_0}(f_0, \omega)\) and the factorization of \(\tilde I_{w_0}\); §II.2, printed p. 118:
  \(V_\theta\) and Theorem II.2.1.
