# Detection of the block constant term of `L²([GL_n])` by unfolded cuspidal pairings

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedDetectionProof` works in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It proves:

- `generalLinearCuspidalDatumUnfoldedDetection`:
  `GeneralLinearCuspidalDatumUnfoldedDetectionStatement`. If the constant terms of a canonical
  `L²([GL_{r+1}])` vector along the standard block parabolics strictly inside a block parabolic
  `P` vanish, and the unfolded pairings of the vector with all pseudo-Eisenstein packets of
  cuspidal data of the shape of `P` vanish, then its constant term along `P` vanishes almost
  everywhere. The page of `GeneralLinearCuspidalDatumUnfoldedDetectionStatement` states this
  precisely.
- `generalLinearCuspidalDatumAveragedPacketTranslation`:
  `GeneralLinearCuspidalDatumAveragedPacketTranslationStatement`. For a shape with blocks of
  sizes `d j + 1`, an adelic point `a`, a packet class `u` of the shape
  (`cuspidalDatumShapePacketClasses`) and a continuous weight `w` on the archimedean standard
  compact subgroup `K∞` with finite-dimensional left translation orbit (`finiteWeights`), the
  average `∫ w(κ) act(κ) act(a) u dκ` of right translates lies in the closed span of the packet
  classes of the shape (`cuspidalDatumShapePacketSpan`). Here `act` is the right action on
  canonical `L²` (`canonicalL2RightAction`).

## Route

`generalLinearCuspidalDatumUnfoldedDetection_of_packetTranslation` derives the detection
statement from `GeneralLinearCuspidalDatumPacketTranslationStatement` for every shape: right
translates of packet classes lie in the closed span of the packet classes.
`generalLinearCuspidalDatumPacketTranslation_of_averaged` derives that property from the averaged
form, because every vector is a limit of its compact averages against finite weights
(`mem_closure_compactFiniteAverages`) and the span is closed. The detection theorem is the
composition of these two reductions with `generalLinearCuspidalDatumAveragedPacketTranslation`.

## Reduction to points of norm one

- `canonicalL2RightAction_of_central`: a central adelic point `z` in the canonical rational
  subgroup `A_G GL_n(F)` acts trivially on canonical `L²`. Right translation by `z` fixes every
  coset, since `x z = z x` and `z` lies in the subgroup.
- `exists_normOne_canonicalL2RightAction_eq`: every adelic point `a` acts as some point `a₁` of
  norm one. The positive and norm-one decomposition of the canonical split component writes
  `a = z a₁` (`positivePointMap_mul_normOneFactor`). Here `z` is the positive point of the split
  component, which is central (`positivePointMap_commute`) and lies in the canonical subgroup
  (`canonicalSubgroup_eq_imageSubgroup`). So `act a = act z ∘ act a₁ = act a₁`.

## Averaged translates at points of norm one

`averagedTranslate_mem_shapePacketSpan_of_normOne` proves the averaged statement when `a` has
norm one. Let `u` be the class of the packet `Π(φ, h₀)` of a section `φ` of cuspidal data
`S_j` trivial on the split centres, with a smooth compactly supported profile `h₀`. Let `X` be
the average.

1. By `canonicalAveragedTranslateClass`, `X` is the canonical class of a continuous function
   with values `∫ w(κ) Π(φ, h₀)(g κ a) dκ`.
2. The height increment `c_a(g) = pr H(g a) - pr H(g)` is bounded, `‖c_a‖ ≤ C`
   (`exists_bound_cuspidalDatumHeightShift`). Put `K₀ = supp h₀ + B̄(0, C + 1)`, a compact set.
   `exists_smooth_hasCompactSupport_one_le` gives a smooth compactly supported `h₁` with
   `|h₁| ≥ 1` on `K₀ + B̄(0, C)`. By `lintegral_cuspidalDatumAbsolutePacket_sq_lt_top`, the
   absolute packet `|Π|(φ, h₁)` has finite square integral `B` over the norm-one rational
   quotient.
3. Fix `δ > 0`, and choose `ε > 0` with `ε² ‖w‖² B < δ²` (`ENNReal.exists_nnreal_pos_mul_lt`).
   `Langlands.Analysis.profilePartitionApproximation` gives finitely many points `y ∈ s` and
   smooth compactly supported profiles `χ_y` such that
   `‖h₀(x + c) - ∑_y χ_y(x) h₀(y + c)‖ ≤ ε 1_{K₀}(x)` for `‖c‖ ≤ C`.
4. For `y ∈ s`, the compact average `Θ_y(g) = ∫ w(κ) h₀(y + c_a(g κ)) φ(g κ a) dκ` is a section
   of the same data (`compactAveragedHeightSection`, which uses that `w` is a finite weight). By
   `generalLinearCuspidalDatumPacketUnfolding`, the packet `Π(Θ_y, χ_y)` has a canonical class
   `v_y`, so `v_y` is a packet class of the shape. Hence `∑_y v_y` lies in the span of the
   packet classes.
5. `enorm_sq_averagedPacket_sub_le` gives `‖X - ∑_y v_y‖² ≤ ε² ‖w‖² B < δ²`.

As `δ` is arbitrary, `X` lies in the closure of the span (`EMetric.mem_closure_iff`), which is
`cuspidalDatumShapePacketSpan`. For a general `a`, `generalLinearCuspidalDatumAveragedPacketTranslation`
replaces `a` by the point `a₁` of norm one with `act a u = act a₁ u`.

## Relation to the literature

The detection statement is the part of the induction step of C. Mœglin and J.-L. Waldspurger,
*Spectral decomposition and Eisenstein series*, Cambridge University Press, 1995, II.1.12
(pp. 99–100) that follows the unfolding, combined with the criterion of I.3.4 (pp. 45–47). There,
orthogonality to the pseudo-Eisenstein series of a cuspidal datum shows that the cuspidal part of
the constant term vanishes. The outline on the page of the statement treats the passage from a
vector to its right convolutions by writing convolved packets as finite sums of packets through
the Paley–Wiener theorem of II.1.4. The Lean proof uses translation invariance of the closed span
of packet classes in the corresponding place. That invariance comes from the square-mean
approximation of compact averages of translated packets by finite sums of packets of averaged
sections (`AveragedPacketSquareMeanApproximationStatement`), together with the partition of the
height profile.
