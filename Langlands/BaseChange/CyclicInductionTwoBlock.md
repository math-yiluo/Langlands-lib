# Local two-block descent of cyclic induction matching

`CyclicInductionTwoBlockAt F E b hH hn hBlocks L` derives the cyclic
induction matching identity at an element of a two-block Levi subgroup
from the matching identities for its two blocks.

## Statement

`F` and `E` are `p`-adic fields in independent universes. `E` is a
finite extension of `F`, compatible with the `ℚ_p`-structures, and `b`
is an `F`-basis of `E` indexed by `Fin d`. The standard two-block shapes
`succBlockShape mG hG` of `GL_{rG+1}(F)` and `succBlockShape mH hH` of
`GL_{rH+1}(E)` satisfy `rG + 1 = (rH + 1) d` and
`mG i + 1 = (mH i + 1) d`. Let `L` be an element of the Levi subgroup of
the smaller shape, `γ` its Levi embedding in `GL_{rH+1}(E)`, and
`L i` its two blocks. Assume the following.

- `F` and `E` have equal absolute ramification indices, so `E/F` is
  unramified.
- `σ` is an `F`-automorphism of `E` with `IsCyclicAlgebra σ d`.
- `κ : F^× → S¹` is a character whose kernel is the norm subgroup of
  `E^×`.
- `e` and `eBlock i` are units of `E` with
  `σ e = (-1)^{(rH+1)(d-1)} e` and
  `σ (eBlock i) = (-1)^{(mH i+1)(d-1)} eBlock i`. These are the
  eigenunits in the Henniart–Herb transfer factors
  `inductionTransferFactor` of the full group and of the two blocks.
- `B` and `BBlock i` are ℂ-algebra maps between the spherical Hecke
  algebras with the degree-`d` induction Satake property
  `IsUnramifiedInductionHeckeHom`, for the full groups and for each pair
  of blocks.
- The restriction of `γ` to `F` is regular semisimple.
- For each block `i` and every spherical function `φ` on
  `GL_{mG i+1}(F)`, `KappaMatchAtRank` holds at `L i` for `φ` and
  `BBlock i φ`. It uses the spherical Haar measures and the transfer
  factor with `eBlock i`.

Then `KappaMatchAtRank` holds at `γ` for every spherical function `φ` on
`GL_{rG+1}(F)` and its image `B φ`, with the spherical Haar measures and
the transfer factor with `e`. Spelled out, take Haar measures on the
centralizers of `γ` in `GL_{rH+1}(E)` and of its restriction `g` in
`GL_{rG+1}(F)`, both also right invariant. Take quotient measures
compatible with the spherical Haar measures. Suppose the two centralizer
measures agree when pushed into `GL_{rG+1}(F)`. Then
`Δ(γ) · O^κ_g(φ) = O_γ(B φ)`. Here `O^κ` is the `κ ∘ det`-weighted
orbital integral and `Δ` the transfer factor. The theorem
`cyclicInductionTwoBlockAt` proves the statement for every `L`.

## Proof

**Regularity.** At the identity power of `σ`,
`separable_charpoly_entrywiseAut_of_regular_restriction` shows that `γ`
is regular semisimple. By `restrictionEmbedding_leviEmbedding`, the
restriction of `γ`, reindexed, is the Levi embedding `g` of the
restricted blocks `LG = restrictionLeviComponents b hG hH hBlocks L`.
So `g` is regular semisimple. The characteristic polynomial of a Levi
embedding is the product of those of its blocks. Hence the blocks of
`L` and of `LG` are regular semisimple with pairwise coprime
characteristic polynomials
(`regularSemisimple_and_coprime_twoBlock_components`). The character
`κ ∘ det` is trivial on the centralizers of `g` and of each `LG i`
(`kappa_det_eq_one_of_mem_centralizer_restrictionEmbeddingAtRank`).

**Measures.** On each block centralizer in `GL_{mH i+1}(E)` the proof
chooses a Haar measure `μHi i`, which is right invariant because the
centralizer is commutative. It also chooses a compatible quotient
measure (`compatibleMeasureExists`). `μHi i` is transported to the
centralizer of `LG i` by
`restrictionCentralizerAtRankContinuousMulEquiv`, with its own
compatible quotient measure. Let `μH₀` and `μG₀` be the product measures
carried to the centralizers of `γ` and `g` by
`ordinaryLeviCentralizerEquiv`. By Haar uniqueness the supplied measure
on the centralizer of `γ` is `c · μH₀` for some `c > 0`.
`cyclicInductionLeviHaar` shows that `μH₀` and `μG₀` agree in
`GL_{rG+1}(F)`. The hypothesis on the supplied measures and injectivity
of pushforward along the closed embedding of the centralizer then give
`c · μG₀` on the centralizer of `g`. The block hypotheses, applied to
these block measures, give
`Δ(L i) · O^κ_{LG i}(f) = O_{L i}(BBlock i f)` for every spherical `f`.

**Constant terms.** The proof takes additive Haar measures on the two
radical rectangle spaces with integral rectangle mass one.
`exists_twoBlock_sphericalConstantTerm_expansion` gives spherical
functions `α j` and `β j` on the blocks `GL_{mG i+1}(F)` such that, as
functions on the Levi of `GL_{rG+1}(F)`, the normalized constant term
of `φ` is `V ↦ ∑ j, α j (V 0) · β j (V 1)`.
`sphericalConstantTerm_cyclicInduction` then shows that, as functions on
the Levi of `GL_{rH+1}(E)`, the normalized constant term of `B φ` is
`W ↦ ∑ j, BBlock 0 (α j) (W 0) · BBlock 1 (β j) (W 1)`. Both identities
hold at every Levi element, and the descent formulas below use them at
Levi conjugates, not only at `LG` and `L`.

**Descent.** The descent formulas integrate over the block centralizer
quotients, and at each point of such a quotient over the radical
rectangle space. Fix a representative `U` of a point of the quotient.
In the weighted descent on `GL_{rG+1}(F)`, put `V = U⁻¹ LG U`. The
integrand at `U` times a radical element carries the determinant weight
`κ(det U 0) · κ(det U 1)`. The radical change of variables at `V` and
the first expansion at `V` show that the inner radical integral equals
the inverse normalized absolute determinant of the radical operator
`ordinaryRadicalMatrix` at `LG`, times the inverse Levi half modulus at
`LG`, times `κ(det U 0) · κ(det U 1) · ∑ j, α j (V 0) · β j (V 1)`.
Both scalars at `V` equal those at `LG`, since `V` is a Levi conjugate
of `LG`. The weight `κ(det U i)` combines with the value of the block
function at `V i` to give the value of the weighted block orbit
function at `U i`. In the ordinary descent on `GL_{rH+1}(E)`, put
`W = U⁻¹ L U`. The inner radical integral equals the inverse normalized
absolute determinant of the radical operator at `L`, times the inverse
Levi half modulus at `L`, times
`∑ j, BBlock 0 (α j) (W 0) · BBlock 1 (β j) (W 1)`, with no
determinant weight. Integrating over the block quotients, together with
the inverse scale `c⁻¹` relating the quotient measures, gives the
following sums of products of block orbital integrals.

The ordinary formula `orbitalIntegral_twoBlock_of_expansion`
on `GL_{rH+1}(E)` writes `O_γ(B φ)` as
`ordinaryTwoBlockOrbitalFactor E hH L c` times
`∑ j, O_{L 0}(BBlock 0 (α j)) · O_{L 1}(BBlock 1 (β j))`. The weighted
formula `weightedSphericalTwoBlockOrbitalDescentAt` on `GL_{rG+1}(F)`
writes `O^κ_g(φ)` as `ordinaryTwoBlockOrbitalFactor F hG LG c` times
`∑ j, O^κ_{LG 0}(α j) · O^κ_{LG 1}(β j)`. It uses that `κ` is
continuous and that `κ ∘ det` is trivial on the spherical compact
subgroup (`continuous_kappa_of_unramified`,
`kappa_det_eq_one_of_mem_sphericalOpenSubgroup`). By
`ordinaryTwoBlockOrbitalFactor_eq_discriminant` both factors are `c⁻¹`
times the inverse square root `D` of the normalized absolute relative
parabolic discriminant.

**Assembly.** `cyclicInductionLeviTransfer` gives
`Δ(γ) · D_F(LG) = D_E(L) · Δ(L 0) · Δ(L 1)`. Substituting the block
matching identities term by term in the finite sum gives
`Δ(γ) · O^κ_g(φ) = O_γ(B φ)`.

## Source

This is the parabolic descent step in the proof of Waldspurger, *Sur
les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), Théorème VIII.5,
pp. 894–895, for two-block Levi subgroups, using `(b f)^Q = b(f^P)` and
the discriminant identity (1) there. The matching relation, the common
centralizer measure and the transfer factor are those of Henniart–Herb,
*Automorphic induction for GL(n) (over local nonarchimedean fields)*,
Duke Math. J. 78 (1995), 3.4–3.6, pp. 140–141. The spherical Haar
normalizations and the Hecke map at inert places are those of 7.8,
pp. 169–170.
