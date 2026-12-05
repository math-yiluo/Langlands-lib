# Orbital integrals of the conjugates of a class-separating set

Let `G` be a group, `K` a subgroup and `B ⊆ G`. The conjugation box
`conjugationBox K B` is the set of conjugates `k⁻¹ s k` with `k ∈ K` and `s ∈ B`.

The box grows with `B` (`conjugationBox_mono`) and is the image of `K × B`
under `(k, s) ↦ k⁻¹ s k` (`conjugationBox_eq_image_prod`). So it is compact
when `K` and `B` are compact in a topological group (`isCompact_conjugationBox`).
Every point of the box is conjugate to a point of `B`
(`exists_isConj_of_mem_conjugationBox`). If a conjugate of `z` lies in the box,
then `z` is conjugate to a point of `B` (`exists_isConj_of_conj_mem_conjugationBox`).

Three general facts about orbital integrals are also proved here. With the trivial
character, the weighted orbital integral is the Library's `orbitalIntegral`
(`weightedOrbitalIntegral_one`). An orbital integral depends only on the values
of the test on the orbit (`orbitalIntegral_congr_orbit`). It is zero when the test
vanishes on the orbit (`orbitalIntegral_eq_zero_of_orbit`). The proofs compare the
descended integrands pointwise on the quotient.

Suppose that `B` meets each conjugacy class of `G` at most once and `r ∈ B`.
`conj_mem_conjugationBox_iff` shows that `g⁻¹ r g` lies in the box exactly when
`g = c k` with `c` in the centralizer of `r` and `k ∈ K`. If `g⁻¹ r g = k⁻¹ s k`,
then `r` and `s` are conjugate by `g k⁻¹`, so `s = r` and `g k⁻¹` centralizes `r`.

For an open subgroup `K` of a topological group,
`leftQuotientMap_mem_conjugationBox_iff` identifies these `g` in the left quotient
`C_r \ G` of the centralizer with the part of the quotient belonging to the
double coset `C_r · 1 · K`. In the Library this is
`compactOpenDoubleCoset C_r K (DoubleCoset.mk C_r K 1)`, the image of `K`.

Let `ω : G → Circle` be a character trivial on `K` and on `C_r`.
`weightedOrbitFunction_conjugationBox` shows that the weighted orbit integrand
of the constant `a` on the box is `a` on that image and zero elsewhere. On the
image, `g = c k` and `ω(g) = ω(c) ω(k) = 1`.

Now let `G` be a locally compact, second countable Hausdorff group, `K` a compact
open subgroup, and `C_r` closed. Take Haar measures `μ_G` on `G` and `τ` on `C_r`,
with `τ` right invariant, and a quotient measure `ν` compatible with them
(`IsCompatible`). `weightedOrbitalIntegral_conjugationBox` gives

`∫_{C_r \ G} ω(g) a 1_box(g⁻¹ r g) dν(g) = (μ_G(K) / τ(C_r ∩ K)) a`,

with the ratio taken in `ℝ≥0∞` and converted to a real number. The mass of the
image of `K` is the Library's `IsCompatible.measure_compactOpenDoubleCoset`
at the representative `1`. `orbitalIntegral_conjugationBox` is the case of the
trivial character, for the Library's unweighted `orbitalIntegral`.

Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, §3.11 (printed pp. 144–146), pass from the trace identity of the lift to
an identity of character values on the regular elliptic set by the Weyl
integration formula and the transfer of regular test functions. The conjugation
boxes implement a localized version of that argument: their indicators are test
functions concentrated near one regular elliptic element, and the formula above
is the orbital-integral computation that the Weyl integration formula supplies
there.
