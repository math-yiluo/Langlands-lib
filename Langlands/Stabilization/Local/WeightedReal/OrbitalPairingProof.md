# Proof of the orbital pairing on `D_orb ⊗ Mes(G)*`

Module `Langlands.Stabilization.Local.WeightedReal.OrbitalPairingProof`
proves `OrbitalPairingStatement` from
`Langlands.Stabilization.Local.WeightedReal.OrbitalPairing` as the theorem
`orbitalPairing`. It uses `spanDescent`
(`Langlands.Stabilization.Local.WeightedReal.OrbitalSpanProof`) and
`orbitalIndependence`
(`Langlands.Stabilization.Local.WeightedReal.OrbitalIndependenceProof`).

## Auxiliary results

- `orbital_conj_haar`: let `e : H ≃ₜ* K` be conjugation by `y`, from a
  subgroup of the centralizer of `p` to a subgroup of the centralizer of
  `y⁻¹ p y`. Let `m` be an orbit measure for `(dg, H)` and `m'` one for
  `(dg', K)`. Then
  `orbital (y⁻¹ p y) m' = c(dg', dg) / c(m'.dh, e_* m.dh) · ω(y)⁻¹ · orbital p m`.
  The proof builds an orbit measure `n` for `(dg, K)` with centralizer
  measure `e_* m.dh`. Its quotient measure is the rescaling of `m'.ν` given
  by `IsCompatible.of_haar_change`. Right invariance of `e_* m.dh` follows
  from that of `m'.dh` (`isMulRightInvariant_of_haar`), and local
  compactness of `K` from its closedness. Then
  `HaarLine.orbital_haar_change` compares `m'` with `n`, and
  `SimultaneousTransfer.orbitalCharacter` compares `n` with `m`.
- `orbitalForm_apply`: the orbital form of a datum is
  `SimultaneousTransfer.orbital` at its point and orbit measure.
- `orbitalForm_eq_zero`: the orbital form vanishes on tests vanishing on
  the `G`-class of its point, since the integrand `weightedOrbit` is then
  identically zero.

## The main proof

Fix a Haar measure `μ₀` on `G`. Put
`J' t = c(μ₀, dg_t)⁻¹ • J (p_t) (dh_t)`. Apply `spanDescent` to `O`, `J'` and
the relation "the points are `G`-conjugate":

- the relation is an equivalence (`isConjugate_equivalence`);
- for conjugate data `t`, `s` with `p_s = y⁻¹ p_t y`, the equivariance
  hypothesis gives `e`. The common scalar is
  `c(dg_s, dg_t) / c(dh_s, e_* dh_t) · ω(y)⁻¹`. For `O` this is
  `orbital_conj_haar`. For `J'` it follows from the Haar law (from
  `e_* dh_t` to `dh_s`), the conjugation law (with `e` measure preserving
  onto `e_* dh_t`), and `c(μ₀, dg_t) = c(μ₀, dg_s) c(dg_s, dg_t)`
  (`haarScalarFactor_eq_mul`), with all scalar factors positive;
- independence is `orbitalIndependence` with `H = ⊤`. Its support
  hypothesis is `orbitalForm_eq_zero`. Its detection hypothesis is needed
  only for `O t ≠ 0`; then `ω` is trivial on the centralizer of `p_t`, since
  otherwise `O t = 0` by the orbital vanishing hypothesis, and the detection
  hypothesis of the statement applies. The remaining hypotheses are those of
  the statement;
- if `O t = 0`, then `ω` is nontrivial on the centralizer of `p_t`: otherwise
  detection in the neighbourhood `X` of `p_t` gives a test `f` with
  `O t f ≠ 0`. Then `J (p_t) (dh_t) = 0` by the vanishing hypothesis on `J`,
  so `J' t = 0`.

This gives a linear map `L` on `orbitalSpan O` with `L (O t) = J' t`. Set
`Φ₀ = L ∘ distCoord μ₀`, where `HaarLine.distCoord μ₀` sends `d ⊗ λ` to
`λ (vec μ₀) • d`. Since `dualVec dg_t (vec μ₀) = c(μ₀, dg_t)`
(`HaarLine.coord_vec`), we get
`Φ₀ (O_t ⊗ dualVec dg_t) = c(μ₀, dg_t) • J' t = J (p_t) (dh_t)`.

Uniqueness: let `Φ` be another such map. By `TensorProduct.ext'` it suffices
to compare `Φ (d ⊗ λ)` and `Φ₀ (d ⊗ λ)`. For fixed `λ` both are linear in
`d`, so it suffices to compare them on the vectors `O t`, which span
(`LinearMap.ext_on`, `Submodule.span_span_coe_preimage`). There
`λ = c • dualVec dg_t` for some `c` (`HaarLine.exists_smul_dualVec_eq`), and
both maps give `c • J (p_t) (dh_t)`.
