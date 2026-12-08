# Proof that Corollary II.2.6 of Kazhdan–Patterson transports along field isomorphisms

The module
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceTransportProof`
proves `KPExceptionalWhittakerExistenceTransportStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceTransportStatement`) as the
theorem `kpExceptionalWhittakerExistenceTransport`, for all universe levels `u` and `v`.

The statement says that the conclusion of Corollary II.2.6 of D. A. Kazhdan and
S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 127, in the
form `KPExceptionalWhittakerExistenceAt F r n`, passes from a nonarchimedean local field `F` to
a nonarchimedean local field `F'` along a ring isomorphism `e : F ≃+* F'` such that `e` and
`e.symm` are continuous. The paper uses this transport implicitly when it identifies a local
field with a completion of a number field. The proof below is a formal consequence of the
definitions; it does not follow an argument in the paper.

## Proof

Assume `KPExceptionalWhittakerExistenceAt F r n` (`hF`). Take the data at `F'` that
`KPExceptionalWhittakerExistenceAt F' r n` quantifies over: a primitive `n`-th root of unity
(`hζ'`), `hn' : (n : F') ≠ 0`, a pairing `H'` equal to the Hilbert norm residue pairing at `F'`
or its inverse, the parameter `c`, the centrality proof `hc'`, a character `ψ'` of the kernel
of the Steinberg projection at `F'` with `ψ' (typeASteinbergDefect α x y) = H'⁻¹ x y`, and a
proof `hσ'` that the cover `steinbergKPCocycle hc' ψ' n hn' hA' H' c` restricts to
`torusPairing H' c` on the diagonal torus. The proof builds the matching data at `F`, applies
`hF` to them and carries the conclusion back to `F'`.

1. **Roots of unity.** `μ := e.toMulEquiv.restrictRootsOfUnity n` identifies the `n`-th roots
   of unity of `F` and `F'`. A primitive root of unity at `F` is `e.symm ζ'`
   (`IsPrimitiveRoot.map_of_injective`), and `(n : F) ≠ 0` follows from `hn'` by
   `map_natCast`.
2. **The symbol.** Let `H` be `KTheory.hilbertNormResiduePairing hζ` if `H'` is the pairing at
   `F'`, and its inverse otherwise. The naturality of the Hilbert symbol under homeomorphic
   ring isomorphisms, `KTheory.hilbertNormResiduePairing_ringEquiv` (module
   `Langlands.KTheory.HilbertNormResidueRingEquiv`), gives
   `H' (e x) (e y) = μ (H x y)` for all units `x` and `y` of `F` (`hH`). The skew symmetry
   `H x y * H y x = 1` follows in both cases from `KTheory.hilbertNormResidue_mul_swap`.
3. **The Steinberg data.** The kernel of the Steinberg projection at `F` is central by
   `typeASteinberg_ker_le_center_of_ringEquiv`, applied to `hc'`. The character at `F` is
   `ψ := μ⁻¹ ∘ ψ' ∘ typeASteinbergKernelMap e`, where `typeASteinbergKernelMap e` maps the
   kernel at `F` to the kernel at `F'` (module
   `Langlands.Covering.KazhdanPatterson.RingEquivSteinberg`). Then
   `ψ' (typeASteinbergKernelMap e k) = μ (ψ k)` holds by construction. The identity
   `typeASteinbergKernelMap_defect` (the map sends `typeASteinbergDefect α x y` to
   `typeASteinbergDefect α (e x) (e y)`), together with `hψ'` and `hH`, gives
   `ψ (typeASteinbergDefect α x y) = H⁻¹ x y`.
4. **The torus cocycle at `F`.** `hσ` is proved directly, not transported:
   `steinbergKPCocycle_diagonal` (module `Langlands.Covering.KazhdanPatterson.SteinbergPushout`)
   applies, with the defect values from step 3 and the skew symmetry from step 2.
5. **The isomorphism of covers.** `steinbergKPCocycleRingEquiv` (module
   `Langlands.Covering.KazhdanPatterson.RingEquivSteinberg`) gives an isomorphism `Φ` from the
   cover `steinbergKPCocycle hc ψ n hn hA H c` of \(\mathrm{GL}_{r+1}(F)\) to the cover
   `steinbergKPCocycle hc' ψ' n hn' hA' H' c` of \(\mathrm{GL}_{r+1}(F')\). By
   `steinbergKPCocycleRingEquiv_right` it lies over the entrywise map `GL_{r+1}(e)`, and by
   `steinbergKPCocycleRingEquiv_inl` it restricts to `μ` on the central roots of unity.
6. **Conclusion.** `hF` applied to the data of steps 1–4 gives
   `KPExceptionalWhittakerExistenceAtCover` for the cover at `F`. The theorem
   `kpExceptionalWhittakerExistenceAtCover_ringEquiv` (module
   `Langlands.Covering.KazhdanPatterson.KPExceptionalRingEquiv`) carries this along `Φ`, `μ`
   and `hH` to `KPExceptionalWhittakerExistenceAtCover` for the cover at `F'`. That is the
   required conclusion.

## Supporting modules

The transport rests on the following modules, which contain no statements from the paper:

- `Langlands.LocalField.RingEquivTransport`: a homeomorphic ring isomorphism of
  nonarchimedean local fields preserves the valuation ring, the normalized valuation and the
  normalized absolute value.
- `Langlands.KTheory.HilbertNormResidueRingEquiv`: naturality of the Hilbert norm residue
  symbol under such isomorphisms.
- `Langlands.Covering.KazhdanPatterson.RingEquivSteinberg`: the Steinberg groups, their
  kernels and the covers `steinbergKPCocycle` at `F` and `F'` correspond.
- `Langlands.Representation.Induction.SmoothModuleTransport`: smooth induction along
  isomorphisms of topological groups.
- `Langlands.Covering.KazhdanPatterson.CoverRingEquivTransport`: splitting data, parabolic
  subgroups and intertwining subgroups correspond under an isomorphism of covers lying over
  `GL_{r+1}(e)`.
- `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesRingEquiv`: genuine principal series,
  standard intertwining operators and their integrals correspond.
- `Langlands.Covering.KazhdanPatterson.KPExceptionalRingEquiv`: the exceptional condition, the
  Whittaker characters and the Whittaker functionals on the image of the intertwining operator
  correspond, which gives `kpExceptionalWhittakerExistenceAtCover_ringEquiv`.
