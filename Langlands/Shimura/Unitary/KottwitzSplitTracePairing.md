# The trace pairing on the chart algebras of a split chart

At a prime `p` where every place of `E` above `p` splits in `K`, the chart of a unitary
similitude group identifies `S ⊗[ℚ] A`, for every commutative `ℚ_p`-algebra `S`, with
`Π_{w | p} M_n(K_w ⊗[ℚ_p] S)` (`extensionChart`, in `KottwitzSplitChartExtension`). The
splitting `extensionSplitting c S h` projects onto the upper places. Write
`Q_S = UpperExtensionMatrices E K n p S = Π_{w upper} M_n(K_w ⊗[ℚ_p] S)`.

The module defines one trace pairing on `Q_S × S` for all `S` at once. It is functorial in `S`,
invariant under conjugation and bilinear. It is used to compare the Gram determinants of the
tangent bases that normalize Haar measures on ordinary and twisted centralizers by one tangent
volume.

## Gram determinants

`det_gram_sum_smul`: for a bilinear form `B` over a commutative ring and families with
`y i = ∑ k, M k i • x k`, the Gram matrix of `y` is `Mᵀ G M` for the Gram matrix `G` of `x`. So
`det Gram(y) = (det M)² det Gram(x)`.

## The pairing

- `factorTrace S w : K_w ⊗[ℚ_p] S → S` sends `a ⊗ s` to `Tr_{K_w/ℚ_p}(a) s` (`factorTrace_tmul`).
- `upperTrace E K n p S : Q_S → S` is `q ↦ ∑_{w upper} factorTrace (tr (q w))`
  (`upperTrace_apply`). It satisfies `upperTrace (q q') = upperTrace (q' q)`
  (`upperTrace_mul_comm`), and conjugation by units leaves it unchanged (`upperTrace_conj`).
- `chartTracePairing E K n p S ((q, t), (q', t')) = upperTrace (q q') + t t'`. It is symmetric
  (`chartTracePairing_comm`). It is invariant under simultaneous conjugation of the matrix
  parts (`chartTracePairing_conj`, and `chartTracePairing_conj_mk` in components).

## Functoriality and transport

- `upperMatricesMap f : Q_S → Q_T` is the entrywise coefficient change `1 ⊗ f` along
  `f : S →ₐ[ℚ_p] T`. `factorTrace_map`, `upperTrace_map` and `chartTracePairing_map` show
  that the pairing commutes with it: `B_T(f_* v, f_* v') = f (B_S(v, v'))`.
- `extensionSplitting_projection_changeCoefficients`: the projection commutes with change of
  coefficients (`extensionChart_changeCoefficients`).
- `extensionSplitting_projection_conj`: the projection of a conjugate `g⁻¹ y g` is the conjugate
  by the projected unit.
- `chartTracePairing_transport`: for `e : S →ₐ[ℚ_p] T`, a unit `g` of `T ⊗ A` and
  `z, z' ∈ (S ⊗ A) × S`, pairing the chart images over `T` of `(g⁻¹ e(Z) g, e(t))` and
  `(g⁻¹ e(Z') g, e(t'))` gives `e` of the pairing of the chart images of `z` and `z'` over `S`.

## The pairing over `ℚ_p`

- `upperMatricesTensorOne` is `Π_{w upper} M_n(K_w) → Q_{ℚ_p}`, entrywise `a ↦ a ⊗ 1`.
  `tmul_eq_completionMap_smul_tmul_one` gives `X ⊗ s = (s X) ⊗ 1` in `K_w ⊗[ℚ_p] ℚ_p`.
- `extensionSplitting_projection_baseField`: over `S = ℚ_p` the projection is the projection of
  `chartSplitting` followed by `upperMatricesTensorOne`.
- `chartTracePairing_baseField`: over `ℚ_p` the pairing of chart images is
  `∑_{w upper} Tr_{K_w/ℚ_p}(tr(π Z · π Z')) + t t'`, with `π` the projection of
  `chartSplitting`.

## Bilinearity

In this part `S` acts on `K_w ⊗[ℚ_p] S` through the right factor
(`Algebra.TensorProduct.rightAlgebra`).

- `factorTrace_smul`, `upperTrace_smul`, `chartTracePairing_smul_left` and
  `chartTracePairing_add_left` show that the pairing is `S`-bilinear. `chartTraceBilinForm` is
  the resulting bilinear form, with `chartTraceBilinForm_apply`.
- `extensionSplitting_projection_algebraMap'`: the projection maps scalars of `S` to scalars.
  `extensionChartLinear S c h` is the `S`-linear map `(Z, t) ↦ (π Z, t)`.
- `chartTangentBilinForm S c h` is the bilinear form `(z, z') ↦ B_S((π Z, t), (π Z', t'))` on
  `(S ⊗ A) × S` (`chartTangentBilinForm_apply`).
- `map_det_gram_of_transport`: let `x` be a family in `(T ⊗ A) × T` with
  `(g⁻¹ e(b i).1 g, e(b i).2) = ∑ k, M k i • x k`. Then
  `e(det Gram_S(b)) = (det M)² det Gram_T(x)`. This combines `chartTracePairing_transport` with
  `det_gram_sum_smul`.

## Tangent volumes

`exists_tangentBases_gram_eq`: let `V` be a tangent volume at `γ`
(`CentralizerTangentVolume`), `mx` a Haar measure on the centralizer of `x ∈ G(ℚ_p)` with
`V.AssociatedOrdinaryHaar x mx`, and `md` a Haar measure on the Frobenius twisted centralizer of
`δ ∈ G(L)` with `V.AssociatedTwistedHaar D δ md`. Then there are tangent bases `bx` and `bδ` of
the two centralizers with the following properties:

- their Cayley boxes have measures `V.scale · p^{-m · dim}` at all high levels;
- `baseEmbedding (det Gram_{ℚ_p}(bx)) = extensionAlgHom D (det Gram_L(bδ))` for the forms
  `chartTangentBilinForm`.

Both normalizations transport their bases to `ℚ̄_p` (`transportTangent`) as the transported
reference basis `V.basis` times a matrix of determinant one. So `map_det_gram_of_transport`
identifies both images with the Gram determinant of the transported reference basis. In this
part `ℚ_p` acts on `ℚ̄_p` through `baseEmbedding`.

## Origin

The pairing `(X, Y) ↦ Tr(XY)` restricted to centralizers is the standard invariant form used to
normalize Haar measures on centralizers by self-dual measures. In the comparison of orbital
integrals for base change, the twisted centralizer and the centralizer of the norm become
isomorphic over a common extension (Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula* (1989), Chapter 1). The determinant-one matrices of the
Library's tangent-volume normalization (`KottwitzOrbitalCentralizer`) make the two Gram
determinants agree. This is the input needed to normalize ordinary and twisted centralizer
measures by one scalar, for the singular orbital identity at the split unramified charts.
