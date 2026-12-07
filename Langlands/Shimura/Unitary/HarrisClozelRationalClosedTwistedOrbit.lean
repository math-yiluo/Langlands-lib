import Langlands.Shimura.Unitary.HarrisClozelCompactTraceFormulas
import Langlands.TraceFormula.TwistedSupportCompact

/-! # Closed twisted orbits of rational norm-one points of the Harris division group

Let `Γ` be a discrete closed subgroup of a weakly locally compact topological group `G` with
compact quotient `Γ \ G`, and `θ` a continuous automorphism of `G` preserving `Γ`. Then the
`θ`-twisted orbit `{y⁻¹ r θ(y)}` of every point `r` of `Γ` is closed. Choose a compact set `L`
with `G = Γ L`. The orbit is the image of `L × S` under `(c, s) ↦ c⁻¹ s θ(c)`, where `S` is the
set of points of `Γ` on the orbit. `S` is closed, being a subset of a closed discrete subgroup,
and the image is closed because `L` is compact.

For the Harris division group this applies to the norm-one adelic group, its rational points and
Clozel's involution, since the rational quotient is compact. The adelic group is the product of
the positive split centre and the norm-one group, and Clozel's involution inverts the positive
split centre. Twisted conjugation of a norm-one point by `(a, m)` therefore gives
`(a⁻², m⁻¹ x θ(m))`, and squaring is surjective on the positive split centre, a real vector
group. So the twisted orbit of a norm-one point in the full adelic group is the product of the
positive split centre with its twisted orbit in the norm-one group. In particular the twisted
orbits of rational norm-one points in the full adelic group are closed. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

open Topology NumberField
open Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Shimura.HarrisClozel

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Twisted orbits of points of a cocompact discrete subgroup are closed.** Let `Γ` be a
closed subgroup of `G` with the discrete topology and compact quotient `Γ \ G`, and `θ` a
continuous automorphism of `G` mapping `Γ` into itself. Then the twisted orbit of every point of
`Γ` is closed. -/
theorem isClosed_twistedOrbit_of_compactQuotient [WeaklyLocallyCompactSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (hΓ : IsClosed (Γ : Set G))
    [CompactSpace (LeftQuotient Γ)] (θ : G ≃ₜ* G) (hθ : ∀ γ ∈ Γ, θ γ ∈ Γ) {r : G}
    (hr : r ∈ Γ) : IsClosed (TwistedOrbit θ r) := by
  obtain ⟨L, hLc, hL⟩ := exists_isCompact_subset_image_of_isOpenMap
    (leftQuotient_isOpenQuotientMap Γ).isOpenMap (leftQuotient_isOpenQuotientMap Γ).surjective
    (isCompact_univ (X := LeftQuotient Γ))
  have hdecomp : ∀ y : G, ∃ g ∈ Γ, ∃ c ∈ L, y = g * c := by
    intro y
    obtain ⟨c, hc, hcy⟩ := hL (Set.mem_univ (leftQuotientMap Γ y))
    have h : y * c⁻¹ ∈ Γ := by
      have h' : (QuotientGroup.rightRel Γ).r c y := Quotient.exact hcy
      rwa [QuotientGroup.rightRel_apply] at h'
    exact ⟨y * c⁻¹, h, c, hc, by group⟩
  let S : Set G := Subtype.val '' {γ : Γ | (γ : G) ∈ TwistedOrbit θ r}
  have hS : IsClosed S := hΓ.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)
  have : CompactSpace L := isCompact_iff_compactSpace.mp hLc
  let T : Set (L × G) := {p | (p.1 : G) * p.2 * (θ p.1)⁻¹ ∈ S}
  have hT : IsClosed T := hS.preimage (by fun_prop)
  have heq : TwistedOrbit θ r = Prod.snd '' T := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨g, hg, c, hc, rfl⟩ := hdecomp y
      refine ⟨(⟨c, hc⟩, twistedConj θ (g * c) r), ?_, rfl⟩
      have hmem : twistedConj θ g r ∈ Γ := by
        rw [twistedConj_apply]
        exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hg) hr) (hθ g hg)
      refine ⟨⟨twistedConj θ g r, hmem⟩, ⟨g, rfl⟩, ?_⟩
      change twistedConj θ g r = c * twistedConj θ (g * c) r * (θ c)⁻¹
      simp only [twistedConj_apply, map_mul]
      group
    · rintro ⟨⟨c, z'⟩, ⟨γ, ⟨x, hx⟩, hγ⟩, rfl⟩
      refine ⟨x * c, ?_⟩
      change (γ : G) = (c : G) * z' * (θ c)⁻¹ at hγ
      change twistedConj θ x r = γ at hx
      change twistedConj θ (x * c) r = z'
      rw [← twistedConj_mul, hx, hγ, twistedConj_apply]
      group
  rw [heq]
  exact isClosedMap_snd_of_compactSpace _ hT

end General

section Division

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [FiniteDimensional F A]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "A₀" => intrinsicSubgroup F (canonicalTorus F Gd)
local notation "θc" => divisionAdelicInvolutionContinuous D
local notation "θd" => divisionNormOneInvolution D

include D in
omit [NumberField E] [IsScalarTower E F A] [Algebra E (Adeles F)]
  [IsScalarTower E F (Adeles F)] [FiniteDimensional F A] in
private theorem nontrivial_of_unitaryData : Nontrivial A :=
  Module.nontrivial_of_finrank_pos (R := F) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)

/-- **The inverse square root on the positive split centre.** In the logarithmic coordinates
`positiveCentreEquiv` followed by `positiveCentreLogEquiv`, which identify the positive split
centre of the division group with a real vector space, the point with coordinate `-(1/2)`
times the coordinate of `b`. -/
def divisionPositiveCentreInvSqrt (hG : IsConnectedReductive Gd) (b : A₀) : A₀ :=
  ((positiveCentreEquiv F Gd hG).trans (positiveCentreLogEquiv F Gd hG)).symm
    (Multiplicative.ofAdd ((-(1 / 2 : ℝ)) • Multiplicative.toAdd
      ((positiveCentreEquiv F Gd hG).trans (positiveCentreLogEquiv F Gd hG) b)))

omit [IsTotallyComplex F] in
/-- `a⁻¹ a⁻¹ = b` for the inverse square root `a` of `b`. -/
theorem divisionPositiveCentreInvSqrt_inv_mul_inv (hG : IsConnectedReductive Gd) (b : A₀) :
    (divisionPositiveCentreInvSqrt hG b)⁻¹ * (divisionPositiveCentreInvSqrt hG b)⁻¹ = b := by
  let log := (positiveCentreEquiv F Gd hG).trans (positiveCentreLogEquiv F Gd hG)
  apply log.injective
  change log ((log.symm _)⁻¹ * (log.symm _)⁻¹) = log b
  rw [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
  rw [neg_smul, neg_neg, ← add_smul, add_halves, one_smul]

omit [IsTotallyComplex F] in
/-- Every point of the positive split centre of the division group is `a⁻¹ a⁻¹` for some
point `a`. -/
theorem exists_inv_mul_inv_eq_divisionPositiveCentre (hG : IsConnectedReductive Gd) (b : A₀) :
    ∃ a : A₀, a⁻¹ * a⁻¹ = b :=
  ⟨divisionPositiveCentreInvSqrt hG b, divisionPositiveCentreInvSqrt_inv_mul_inv hG b⟩

/-- **The full twisted orbit of a norm-one point.** For a norm-one point `x` of the division
group, its twisted orbit in `G(𝔸_F)` under Clozel's involution is the image, under the
intrinsic decomposition of `G(𝔸_F)` as positive split centre times norm-one group, of the
product of the whole positive split centre with the twisted orbit of `x` in the norm-one
group. -/
theorem twistedOrbit_divisionAdelic_eq_image (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (x : Nd) :
    TwistedOrbit θc (x : AG) =
      intrinsicNormOneDecomposition F Gd hG '' (Set.univ ×ˢ TwistedOrbit θd x) := by
  let : Nontrivial A := nontrivial_of_unitaryData D
  let d := intrinsicNormOneDecomposition F Gd hG
  have hθ (p : A₀ × Nd) : θc (d p) = d (p.1⁻¹, θd p.2) :=
    divisionAdelicInvolution_intrinsicNormOneDecomposition D hdiv hG p
  have hx1 : (x : AG) = d (1, x) := by
    change (x : AG) = intrinsicNormOneDecomposition F Gd hG (1, x)
    rw [intrinsicNormOneDecomposition_apply, map_one, one_mul]
  have hconj (a : A₀) (m : Nd) :
      twistedConj θc (d (a, m)) (x : AG) = d (a⁻¹ * a⁻¹, twistedConj θd m x) := by
    rw [hx1, twistedConj_apply, hθ (a, m), ← map_inv, ← map_mul, ← map_mul]
    congr 1
    refine Prod.ext ?_ rfl
    change a⁻¹ * 1 * a⁻¹ = a⁻¹ * a⁻¹
    rw [mul_one]
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨a, m⟩, rfl⟩ := d.surjective y
    change twistedConj θc (d (a, m)) (x : AG) ∈ _
    rw [hconj]
    exact ⟨(a⁻¹ * a⁻¹, twistedConj θd m x), ⟨Set.mem_univ _, m, rfl⟩, rfl⟩
  · rintro ⟨⟨b, w⟩, ⟨-, m, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := exists_inv_mul_inv_eq_divisionPositiveCentre hG b
    refine ⟨d (a, m), ?_⟩
    change twistedConj θc (d (a, m)) (x : AG) = d (b, twistedConj θd m x)
    rw [hconj, ha]

/-- **Closed norm-one twisted orbits give closed adelic twisted orbits.** If the twisted orbit
of a norm-one point `x` in the norm-one group is closed, so is its twisted orbit in `G(𝔸_F)`. -/
theorem isClosed_divisionTwistedOrbit_of_normOne (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (x : Nd) (hx : IsClosed (TwistedOrbit θd x)) :
    IsClosed (TwistedOrbit θc (x : AG)) := by
  rw [twistedOrbit_divisionAdelic_eq_image D hdiv hG x]
  exact (intrinsicNormOneDecomposition F Gd hG).toHomeomorph.isClosedMap _
    (isClosed_univ.prod hx)

/-- **Rational norm-one points have closed twisted orbits in the norm-one group.** The rational
norm-one points form a discrete subgroup with compact quotient, and Clozel's involution
preserves them. -/
theorem isClosed_divisionNormOneTwistedOrbit (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) {x : Nd} (hx : x ∈ rationalNormOneSubgroup F Gd) :
    IsClosed (TwistedOrbit θd x) := by
  let : Nontrivial A := nontrivial_of_unitaryData D
  let : Algebra.IsCentral F A := D.central
  let : CompactSpace (LeftQuotient (rationalNormOneSubgroup F Gd)) :=
    (divisionAlgebraUnitsCompactQuotient F A hdiv hG).1
  exact isClosed_twistedOrbit_of_compactQuotient (rationalNormOneSubgroup F Gd)
    Subgroup.isClosed_of_discreteTopology θd
    (fun g hg => (divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D g).2 hg) hx

/-- **Rational norm-one points have closed twisted orbits in `G(𝔸_F)`.** -/
theorem isClosed_divisionTwistedOrbit_of_rational (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) {x : Nd} (hx : x ∈ rationalNormOneSubgroup F Gd) :
    IsClosed (TwistedOrbit θc (x : AG)) :=
  isClosed_divisionTwistedOrbit_of_normOne D hdiv hG x
    (isClosed_divisionNormOneTwistedOrbit D hdiv hG hx)

end Division

end Langlands.Shimura.HarrisClozel
