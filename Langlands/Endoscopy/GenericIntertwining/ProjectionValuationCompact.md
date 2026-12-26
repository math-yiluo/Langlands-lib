# Levi valuations are trivial on compact subgroups

The module `Langlands.Endoscopy.GenericIntertwining.ProjectionValuationCompact` proves that
Harish-Chandra's map `H_M`, written in block coordinates and composed with the Levi projection
`proj_Q : Q.P → M` of a parabolic decomposition `Q = M ⋉ N`, is trivial on `Q.P ∩ K` for
every compact subgroup `K`. This is the hypothesis on the Levi components of `Q.P ∩ K` in
`UnramifiedFlatStatement` (proved as `unramifiedFlat`), under which the unramified twists
`π_s = π ⊗ q^{-⟨s, H(·)⟩}` (`unramifiedTwist`) have flat extensions to the compact picture.
The module also proves that the block valuations of the p-adic classical groups
(`splitBCBlockValuation`, `evenOrthogonalBlockValuation`, `unitaryBlockValuation`) are
continuous.

## Mathematical background

Let `G` be a topological group, `P = M ⋉ U` a semidirect decomposition with `P` closed, and
`H : M → ℤⁿ` a homomorphism such that `p ↦ H(proj p)` is continuous on `P` for the discrete
topology of `ℤⁿ`. If `K` is a compact subgroup of `G`, then `P ∩ K` is a compact subgroup of
`P`, so its image under `H ∘ proj` is a compact, hence finite, subgroup of `ℤⁿ`. Every element
of a finite group has finite order, and `ℤⁿ` is torsion-free; so the image is trivial.

For a p-adic reductive group this is the standard fact that `H_M` vanishes on
`M(F) ∩ K` for compact `K`: on the standard Levi `∏_i GL_{n_i}(F) × G₋` the map is
`m ↦ (ord det m_i)_i`, which is continuous because the determinant is continuous and the
order has open kernel `𝒪_F^×`. (J. Arthur, *The endoscopic classification of representations:
orthogonal and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, defines
`π_λ(m) = π(m) e^{λ(H_M(m))}` with Harish-Chandra's map `H_M`; the block-coordinate form is the
module `Langlands.Endoscopy.GenericIntertwining.BlockValuation`.)

## Results

- `integerVector_eq_one_of_isCompact`: a continuous homomorphism
  `f : G →* Multiplicative (Fin n → ℤ)` (discrete topology on the target) satisfies `f j = 1`
  for every `j` in a compact subgroup `J`. The proof takes `a < b` with `f(j)^a = f(j)^b`
  (the powers of `f(j)` lie in the finite set `f(J)`), so `(b - a) • f(j) = 0` in `ℤⁿ`, and
  concludes coordinatewise because `ℤ` has no `ℕ`-torsion.
- `projection_valuation_eq_one_of_isCompact h H hP hH hK p hp`: for
  `h : IsSemidirectDecomposition P M U` with `P` closed (`hP`), a homomorphism
  `H : M →* Multiplicative (Fin n → ℤ)` with `p ↦ H (h.projection p)` continuous (`hH`), a
  compact subgroup `K` (`hK`) and `p : P` with `(p : G) ∈ K`, `H (h.projection p) = 1`. It
  applies the previous result to `H ∘ h.projection` and the subgroup `K.subgroupOf P` of `P`,
  which is compact as the preimage of `K` under the closed embedding `P → G`.
- `LeviParabolic.isClosed_continuous_of_mem_parabolicsWithLevi hstd hQ`: in a topological
  group, if every standard decomposition `std i` has closed parabolic subgroup and continuous
  Levi projection (`hstd`), then so does every `Q ∈ parabolicsWithLevi std M`. With the
  witness `g M_i g⁻¹ = M`, `g P_i g⁻¹ = Q.P`, `g N_i g⁻¹ = Q.N` of the definition of
  `parabolicsWithLevi`, `Q.P` is the preimage of `P_i` under the continuous map
  `x ↦ g⁻¹ x g`, and `proj_Q p = g proj_i(g⁻¹ p g) g⁻¹` by
  `IsSemidirectDecomposition.projection_eq_iff`, because
  `g⁻¹ (g m g⁻¹)⁻¹ p g = m⁻¹ (g⁻¹ p g) ∈ N_i` for `m = proj_i(g⁻¹ p g)`.
- `parabolicsWithLevi_valuation_projection_eq_one std M H hH hstd hK`: under `hstd`, for a
  continuous homomorphism `H : M →* Multiplicative (Fin n → ℤ)` and a compact subgroup `K`,
  `∀ Q ∈ parabolicsWithLevi std M, ∀ p : Q.P, (p : G) ∈ K →
  H (Q.toParabolic.split.projection p) = 1`. This is the form of the hypothesis of
  `unramifiedFlat` for all `Q` in `P(M)` at once.
- `BlockValuation.continuous_levi B v hv`: for a topological commutative ring `R` and
  `v : Rˣ →* Multiplicative ℤ` with open kernel (`hv`), the block valuation
  `BlockValuation.levi B v` on `∏_i GL_{n_i}(R)` is continuous. A homomorphism with open
  kernel from a topological group is continuous into any topology on the target (it factors
  through the discrete quotient by its kernel); the determinant `GL_{n_i}(R) → Rˣ` is
  continuous (`Matrix.GeneralLinearGroup.continuous_det`).
- `BlockValuation.continuous_ofComap B v hv f hf`: for a continuous homomorphism
  `f : G →* GL_n(R)`, the block valuation `BlockValuation.ofComap B v f` is continuous; it is
  `BlockValuation.levi B v` composed with the inverse of the homeomorphism
  `B.leviEquivContinuous R` and the corestriction of `f`.
- `isOpen_ker_canonicalOrdUnits F`: for a p-adic field `F`, the normalized order
  `(PadicField.canonicalTopologicalData F).ordUnits` has open kernel. Its kernel is that of
  the normalized absolute value on units (`ker_ordUnits`), which is open
  (`isOpen_ker_normalizedAbsUnits`).
- `continuous_splitBCBlockValuation F b c`, `continuous_evenOrthogonalBlockValuation F s`,
  `continuous_unitaryBlockValuation F E b c`: the block valuations of the standard Levi
  subgroups of `Sp_{2n}` and `SO_{2n+1}`, of quasi-split `SO_{2m+2}`, and of quasi-split
  unitary groups over p-adic fields are continuous, by `BlockValuation.continuous_ofComap`
  with the inclusion of the matrix model into `GL_n` (for `SO_{2m+2}`, followed by conjugation
  by `(basis s)⁻¹`).

## Use

For one of these groups with standard decompositions `std`, `parabolicsWithLevi_valuation_projection_eq_one`
reduces the hypothesis of `unramifiedFlat` on all of `P(M)` to closedness of the standard
parabolic subgroups, continuity of their Levi projections, and continuity of the block
valuation, which the last results of this module supply.
