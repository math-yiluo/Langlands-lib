# Regrouping the regular elliptic sums for SL₂ by traces

This module proves `SL2.normalization_of`: `NormalizationStatement` follows from `StrongIndexStatement` and `RegularOrbitFinitenessStatement`. The pointwise comparison of the two normalizations comes from `SL2.NormalizationProof.pointwise_orbital` in [`NormalizationPointwise`](NormalizationPointwise.md). This module does the bookkeeping: it moves between representatives and classes and regroups sums over strong classes as sums over traces. It also proves that the supports are finite, so the finite sums `∑ᶠ` of `RegularOrbitalData` agree with the unconditional sums `∑'` of `OrbitalData`.

## Lemmas for a general group

Let `G` be an affine group scheme of finite type over a number field `F`, let `dg` be a Haar measure on `G(𝔸)`, and let `z₁ = z₂` be two descriptions of one geometric class.

- `cast_adelicClasses_val`: the cast of an adelic class along `z₁ = z₂` has the same underlying conjugacy class.
- `mul_orbitalValue_adelicPoint_cast`: let `m₁`, `m₂` be families of orbital measures on the two loci, with `m₂` conjugation-compatible (`CentralizerMeasuresConjugate`). Suppose `k₁ · O_{m₁}(y) = k₂ · O_{m₂}(y)` at every point `y` of the locus. Then the same identity holds between the chosen adelic representatives of corresponding classes. After substituting `z₁ = z₂`, the two representatives lie in the same adelic conjugacy class. Orbital values for `m₂` agree at conjugate points (`NormalizationProof.orbitalValue_eq_of_isConj`).
- `mul_orbitalValue_diagonalPoint_cast`: the same for the diagonal images of chosen rational representatives. Rationally conjugate sections have conjugate adelic images (`MonoidHom.map_isConj`).
- `orbitalValue_diagonalPoint_eq`: the diagonal image of a rational representative and the adelic representative of its localization are conjugate, so their orbital values agree.

## Finiteness for SL₂

- `localize_injective_cl`: for every elliptic trace `t`, localization from rational to adelic classes in `I.cl t` is injective. Let `w` be the point of `I.above t`. Then `I.cl t = geometric w` by `I.cl_spec`, and injectivity of localization in `geometric w` is a clause of `SL2.determinant`.
- `value_support_finite`: for a compactly supported test `f`, the pairs `(t, a)` of an elliptic trace and an adelic class over `I.cl t` with `M.value f t a ≠ 0` form a finite set. A nonzero orbital value forces the orbit to meet `support f` (`NormalizationProof.exists_conj_mem_support`). The map `(t, a) ↦ (e t, a)` into the orbits of `InnerIdentification.refl (group F)` is injective. `RegularOrbitFinitenessStatement`, applied to the compact set `tsupport f`, makes the set of orbits meeting it finite. `SL₂` is connected reductive because it is simply connected (`SpecialLinear.isSimplyConnected`).
- `diagonal_support_finite`: the corresponding finiteness for rational classes. It follows from `orbitalValue_diagonalPoint_eq` and `localize_injective_cl`.

## Regrouping

`sums_of_pointwise` assumes four things:

- `j.image (e t) = I.cl t` for every trace;
- `τ₁ = 2` for the reference torus of every `e t`;
- the adelic support is finite;
- the pointwise identity `vol(dt_{e t}) · O_m(y) = traceVolume I V t · O_M(y)` on the locus.

From these it proves the second part of `NormalizationStatement` for the test `f`:

- The normalized integral `m.normalized f (e t) a` is `vol(dt) · O_m / τ₁`. By `mul_orbitalValue_adelicPoint_cast` and `τ₁ = 2` it equals `traceVolume I V t · M.value f t (relabel h a) / 2`.
- The stable orbital integral is the finite sum of these. Reindex it along the bijection `relabel` and pull out the constant factor (`mul_finsum`). Finiteness of support turns the finite sum into the unconditional sum `M.stable f t` (`tsum_eq_finsum`).
- In `m.regularTerm f`, the strong classes are reindexed by traces through `e` (`finsum_comp_equiv`). For each trace, `mul_orbitalValue_diagonalPoint_cast` turns the rational values into `traceVolume I V t · M.diagonal f t c`, along the bijection of rational classes. Finiteness of the rational support, and of its image in the traces, turns both finite sums into the unconditional sums of `M.elliptic f V`.

## Assembly

`normalization_of hS hO` proves `NormalizationStatement`.

- **Image of each class.** By `NormalizationProof.refl_image`, the image of `e t` under the identity twisting is `(e t).geometric`. By hypothesis this equals `I.cl t`.
- **τ₁ = 2.** This is `NormalizationProof.tauOne_eq_two` applied to the point over `t`, using `NormalizationProof.rep_stable`.
- **Pointwise identity.** For `t`, take the point `⟨E, w₀⟩ = (I.above t).val` with `I.tr ⟨E, w₀⟩ = t`. Then `traceVolume I V t` is the covolume of `V E`, and the identity is `NormalizationProof.pointwise_orbital` after substituting the trace.
- **Finiteness.** The finite support is `value_support_finite`.
