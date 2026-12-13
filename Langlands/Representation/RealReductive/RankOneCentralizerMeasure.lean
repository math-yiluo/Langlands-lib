import Langlands.Representation.RealReductive.ImaginaryWallOrbits
import Langlands.Representation.RealReductive.RankOneOrbitComparison
import Langlands.Representation.RealReductive.RankOneOrbitScaling
import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Representation.RealReductive.CartanCoverExponential
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # The two measures of a semiregular connected centralizer -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open MeasureTheory Langlands.QuotientIntegration Langlands.Shimura.KottwitzReal

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open RealReductiveGroup
universe u v
local notation "E" => ℝ × ℂ

namespace RealReductiveGroup.ImaginaryWall

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {s : R.zeroGroup} (d : R.ImaginaryWall s)
local notation "D" => ↥(R.cartanDescentGroup s)

/-- The three coordinates in the ambient associative algebra. -/
def embed : E →ₗ[ℝ] A := R.lieAlgebra.toSubmodule.subtype.comp d.j

private theorem closedDescent (s : R.zeroGroup) :
    IsClosed (R.cartanDescentGroup s : Set R.zeroGroup) := by
  have := R.t2Space
  let C := Subgroup.centralizer ({s} : Set R.zeroGroup)
  have hc : IsClosed (C : Set R.zeroGroup) := Set.isClosed_centralizer _
  exact hc.isClosedMap_subtype_val (connectedComponent (1 : C)) isClosed_connectedComponent

private theorem compare
    (hR : R.IsConnectedRealPoints) {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsThetaStableCartan h) (η : Measure (LeftQuotient (R.cartanDescentSubgroup s h)))
    (hη : R.IsCartanDescentMeasure s h η) (p : E) (hp : p = (1,0) ∨ p = (0,1))
    (hs : ∀ g : D, g ∈ R.cartanDescentSubgroup s h ↔ d.act g p = p)
    (hr : Set.range (fun g : D => d.act g p) = rankOneOrbit 1 p) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ (F : A → ℂ), Continuous F → ∀ (Z : d.h), d.α Z = 0 →
      ∀ (t : ℝ), t ≠ 0 → ∀ X : R.cartanZeroLieAlgebra h,
      (X : A) = ((Z : R.lieAlgebra) : A) + t • d.embed p →
      R.cartanDescentIntegral s h η X F = a * rankOneNormalizedOrbitIntegral 1
        (t * p.1, |t| • p.2) (fun v => F (((Z : R.lieAlgebra) : A) + d.embed v)) := by
  have := R.t2Space
  have := R.secondCountableTopology_zeroGroup
  have : SecondCountableTopology D :=
    TopologicalSpace.Subtype.secondCountableTopology (R.cartanDescentGroup s : Set R.zeroGroup)
  have := R.locallyCompactSpace_zeroGroup
  have : LocallyCompactSpace D := (closedDescent s).locallyCompactSpace
  have := hη.2.1
  have hc : ∀ a b : R.cartanDescentSubgroup s h, a*b = b*a := by
    intro a b
    exact Subtype.ext (Subtype.ext (R.commute_of_mem_cartanSubgroup hR hh.1
      (x := a.val.val) (y := b.val.val) a.property b.property).eq)
  obtain ⟨cl, hm⟩ := rankOneUnitMass p hp
  obtain ⟨c, hpos, hint⟩ := rankOneOrbitComparison (R.cartanDescentSubgroup s h) hc
    d.equiv d.act_one d.act_mul d.continuous_act d.quadratic p hs hr cl hm η hη.1 hη.2.2
  refine ⟨c, Complex.ofReal_ne_zero.mpr hpos.ne', fun F hf Z hz t ht X hx => ?_⟩
  let φ : E → ℂ := fun v => F (((Z : R.lieAlgebra) : A) + d.embed v)
  have hφ : Continuous φ := hf.comp (continuous_const.add d.embed.continuous_of_finiteDimensional)
  have hX : (R.cartanZeroToCartan h X : R.lieAlgebra) = (Z : R.lieAlgebra) + t • d.j p := by
    apply Subtype.ext
    exact (cartanInclusion_cartanZeroToCartan X).trans hx
  rw [← rankOneOrbitScaling p hp φ hφ t ht, ← Complex.real_smul,
    ← hint (fun v => φ (t • v)) (hφ.comp (continuous_id.const_smul t))]
  unfold cartanDescentIntegral
  apply integral_congr_ae
  filter_upwards with q
  change F ((R.adjoint (inc s q.out)⁻¹ (R.cartanZeroToCartan h X : R.lieAlgebra)) : A) =
    F (((Z : R.lieAlgebra) : A) + (d.j (t • d.act q.out⁻¹ p) : A))
  rw [← map_inv, hX, map_add, map_smul, d.adjoint_kernel _ Z hz, map_smul, d.j_act]
  rfl

end RealReductiveGroup.ImaginaryWall

theorem rankOneCentralizerMeasure
    : RankOneCentralizerMeasureStatement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R hR h hh α ha T U V ht hplane huv h' V' κ he hv hk hh'
    P hP x hx hs s η η' hη hη'
  have single : ∀ β, R.IsCartanRoot h β → (R.cartanRootCharacter h β x.val.1 : ℂ) = 1 →
      β = α ∨ β = -α := by
    intro β hβ hξ
    by_contra! hne
    rcases (hP.1 β).mp hβ with hb | hb
    · exact hs β hb hne.1 hne.2 hξ
    · apply hs (-β) hb (fun heq => hne.2 (by rw [← heq, neg_neg]))
        (fun heq => hne.1 (neg_inj.mp heq))
      rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh) β x.val.1,
        Units.val_inv_eq_inv_val, hξ, inv_one]
  let d : R.ImaginaryWall s := ⟨h, hh, α, ha.1, R.cartanZeroToCartan h T, U, V, ht,
    hplane, huv, x.val.1.property, hx, single⟩
  obtain ⟨a, hna, ia⟩ := d.compare hR hh η hη (1,0) (Or.inl rfl)
    d.stabilizerT d.elliptic
  obtain ⟨b, hnb, ib⟩ := d.compare hR hh' η' hη' (0,1) (Or.inr rfl)
    (d.stabilizerV h' he) d.split
  refine ⟨a, b, d.embed, hna, hnb, Subtype.val_injective.comp d.injective, ?_⟩
  intro F hf _ Y t htn K φ
  let Z := R.cartanZeroToCartan h K
  have hz : α Z = 0 := by
    unfold Z K
    rw [map_sub, map_smul]
    exact root_sub_im_smul_eq_zero ha.1 ht _
  have hZ : ((Z : R.lieAlgebra) : A) = (K : A) := cartanInclusion_cartanZeroToCartan K
  have hT : d.embed (1,0) = (T : A) := by
    change (d.j (1,0) : A) = _
    rw [d.jT]
    exact cartanInclusion_cartanZeroToCartan T
  have hV : d.embed (0,1) = (V' : A) := by
    change (d.j (0,1) : A) = _
    rw [d.jV]
    exact hv.symm
  have hκ : (κ Y : A) = (K : A) := hk Y
  have ha' := ia F hf Z hz t htn (K + t • T) (by rw [hZ, hT]; rfl)
  have hb' := ib F hf Z hz t htn (κ Y + t • V') (by rw [hZ, hV, ← hκ]; rfl)
  constructor
  · simpa only [hZ, mul_one, smul_zero] using ha'
  · simpa only [hZ, mul_zero, Complex.real_smul, mul_one] using hb'

end Langlands.RealReductive
