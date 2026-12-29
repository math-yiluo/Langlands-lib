# Arthur's measures under conjugation that rescales the root vectors

Let `G` be a topological group of invertible `D × D` matrices over a field `L`, `F` a field
with `Algebra F L`, `μF` a σ-finite measure on `F` with `MeasurableMul F`, and
`X : ι → Matrix (Fin D) (Fin D) L` a finite family of root vectors with factors
`c : ι → [0, ∞]`. For parabolic decompositions `Q, Q'` of a Levi subgroup,
`arthurMeasure μF X c Q Q'` is the measure on `WeylQuotient Q.N Q'.N 1 = (N_Q ∩ N_{Q'}) \ N_{Q'}`
given by `(∏_{q ∈ movingRoots} c q) • (μF^{movingRoots}).map (t ↦ cosetOf (expMat (∑_q t_q X_q)))`
(Arthur 2013, §2.3, p. 82; definition in `Langlands.Endoscopy.GenericIntertwining.ArthurMeasure`).

The module `Langlands.Endoscopy.GenericIntertwining.ArthurMeasureConjugation` proves
`arthurMeasure_lintegral_conj`: conjugation by a Weyl lift carries this measure for `Q, Q'` to
the measure for the conjugate pair `R, R'`, assuming almost everywhere measurability of the
source coset map as in `hf` below and that the lift permutes the root vectors up to
scalars `ε_q` such that each multiplication by `ε_q` preserves `μF` and `c (σ q) = c q` for
every `q`. Here multiplication by `ε_q` may rescale `μF`, and a product identity over
the moving roots accounts for all these changes of scale together.

The weaker form is the one that holds for the quasi-split even orthogonal groups
`EvenOrthogonal.MatrixModel.points m d` with `d` not a square. There the root vectors are the
rational ones (`EvenOrthogonalArthurMeasure.rootVector`), and the factors
`EvenOrthogonalArthurMeasure.binaryFactor` are `|4d|^{∓1/4}` at the positions that meet the
binary plane. For example, suppose the signed permutation of a Weyl lift fixes the index
`i < m` and flips its sign. The Gram coefficients `2` and `-2d` at the binary plane
give scalars `±1/2` and `±1/(2d)` from the positions `(i, m)` and `(i, m + 1)` to
`(m, i)` and `(m + 1, i)`, respectively. This follows from the partner formula for
`rootScalar` in `EvenOrthogonalRootConjugation`. Thus `c_q |ε_q|⁻¹ / c_{σ q}` is
`|d|^{-1/2}` for the first root and `|d|^{1/2}` for the second. Their product is `1`
even when `|d| ≠ 1`.

## Main result

`arthurMeasure_lintegral_conj_of_prod μF X c x σ ε hε0 k hk hX h h' hc Φ Φ' hf hΦ`. Let
`x : Lift P P'` have representative `x̃` with matrix `W`, and suppose:

- `σ : ι ≃ ι` and `ε : ι → F` with `ε_q ≠ 0` (`hε0`) and `W X_q W⁻¹ = ε_q X_{σ q}` for all `q`
  (`hX`);
- `k : ι → ℝ≥0` with `μF.map (t ↦ ε_q t) = k_q • μF` for all `q` (`hk`). For a Haar measure on
  a p-adic field, `k_q = |ε_q|⁻¹`;
- `x` carries `Q, Q'` to `R, R'` (`h : x.Transports Q R`, `h' : x.Transports Q' R'`);
- `∏_{q ∈ movingRoots F X Q.N Q'.N} c_q k_q = ∏_{q ∈ movingRoots F X Q.N Q'.N} c_{σ q}`
  (`hc`);
- the map `t ↦ cosetOf (expMat (∑_q t_q X_q))` of `Q, Q'` is almost everywhere measurable for
  `μF^{movingRoots}` and the Borel σ-algebra of the quotient (`hf`).

Let `Φ` on `(N_Q ∩ N_{Q'}) \ N_{Q'}` and `Φ'` on `(N_R ∩ N_{R'}) \ N_{R'}`, with values in
`[0, ∞]`, satisfy `Φ(y) = Φ'(x̃ y x̃⁻¹)` (`hΦ`). Then
`∫⁻ Φ d(arthurMeasure μF X c Q Q') = ∫⁻ Φ' d(arthurMeasure μF X c R R')`.

With `k = 1` and `c ∘ σ = c` this is `arthurMeasure_lintegral_conj`.

The proof uses `hf` to compose the source pushforward with conjugation. Without almost
everywhere measurability, Mathlib's `Measure.map_of_not_aemeasurable_of_ne_zero`
gives a Dirac mass at a chosen point for a nonzero measure. The change of variables
does not specify how the chosen points in the two quotient spaces correspond.

## Scaling of finite product measures

For σ-finite measures `μ_i` on a finite family of measurable spaces and `k : ι → ℝ≥0`,
`Langlands.HarmonicAnalysis.pi_nnreal_smul` from `FiniteProductMeasureScaling` gives
`Measure.pi (fun i => k_i • μ_i) = (∏_i k_i) • Measure.pi μ` by comparing both sides
on boxes (`Measure.pi_eq`).

## Proof of the main result

The proof is that of `arthurMeasure_lintegral_conj`, except for the rescaling of the
product measure.

1. Conjugation by `x̃` restricts to a topological isomorphism `e : N_{Q'} ≃ N_{R'}` carrying
   `N_Q ∩ N_{Q'}` onto `N_R ∩ N_{R'}`. It induces a homeomorphism `T` of the quotients
   (`QuotientIntegration.leftQuotientHomeomorphOfOpenHom`) with `T [y] = [x̃ y x̃⁻¹]`.
2. `σ` restricts to a bijection `eM` from the moving roots of `Q, Q'` to those of `R, R'`
   (`ArthurMeasure.mem_movingRoots_conj`). Let
   `π : F^{movingRoots(Q, Q')} → F^{movingRoots(R, R')}` be the measurable equivalence with
   `π(t)_{σ q} = ε_q t_q`: coordinatewise multiplication by `ε_q`
   (`MeasurableEquiv.piCongrRight`), then reindexing along `eM`
   (`MeasurableEquiv.piCongrLeft`).
3. The image of `μF^{movingRoots(Q, Q')}` under the coordinatewise multiplication is
   `∏_q (k_q • μF) = (∏_q k_q) • μF^{movingRoots(Q, Q')}` (`Measure.pi_map_pi`, `hk`,
   `pi_nnreal_smul`). Reindexing preserves product measures (`Measure.pi_map_piCongrLeft`).
   Hence `π` carries `μF^{movingRoots(Q, Q')}` to `(∏_q k_q) • μF^{movingRoots(R, R')}`.
4. `T ∘ f_Q = f_R ∘ π` for the coset maps `f_Q, f_R`. This uses `ArthurMeasure.cosetOf_conj`,
   `ArthurMeasure.expMat_conj` and `hX`.
5. By `hf`, `T ∘ f_Q = f_R ∘ π` is almost everywhere measurable, so `f_R` is almost everywhere
   measurable for `(∏ k_q) • μF^{movingRoots(R, R')}`. When `∏ k_q ≠ 0` it is therefore almost
   everywhere measurable for `μF^{movingRoots(R, R')}` (`aemeasurable_smul_measure_iff`), and
   the image of the rescaled measure under `f_R` is the rescaled image (`Measure.map_smul`).
   When `∏ k_q = 0`, both sides below vanish.
6. Then `T_* arthurMeasure(Q, Q') = (∏_{movingRoots(Q, Q')} c_q)(∏ k_q) • (f_R)_* μF^{...}`.
   Since `∏_q c_q k_q = ∏_q c_{σ q} = ∏_{r ∈ movingRoots(R, R')} c_r` (by `hc` and reindexing
   along `eM`), this is `arthurMeasure(R, R')`. The integral identity follows from
   `MeasureTheory.lintegral_map_equiv` and `hΦ`.
