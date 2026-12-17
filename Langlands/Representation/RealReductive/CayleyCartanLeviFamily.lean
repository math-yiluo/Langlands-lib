import Langlands.Representation.RealReductive.CartanInducingSum
import Langlands.Representation.RealReductive.StrongRegularityHaar
import Langlands.Representation.RealReductive.RegularCartanIncidence

/-! # Finite Cartan sums in the presence of a split center -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Langlands.RealReductive Classical
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

open private conj_zeroProjection from
  Langlands.Representation.RealReductive.CartanLeviWeylRepresentatives
open private Langlands.RealReductive.RealReductiveGroup.exists_compact_of_conj_mem_levi from
  Langlands.Representation.RealReductive.CartanLeviClassGeometry

/-- At a regular point with centralizer contained in the Cartan, equality
of Levi classes of conjugates amounts to equality of Levi cosets `L g`. -/
theorem leviConjugate_iff_same_coset (hI : R.IsInnerType) (y : R.cartanSubgroup 𝔥)
    (hc : Subgroup.centralizer {(y : R.zeroGroup)} ≤ R.cartanSubgroup 𝔥)
    (g t : G) (ht : ∀ z : R.cartanSubgroup 𝔥, t * (z : G) * t⁻¹ ∈ P.leviSubgroup) :
    (∃ m : P.leviSubgroup, t * (y : G) * t⁻¹ = (m : G) * (g * (y : G) * g⁻¹) * (m : G)⁻¹) ↔
      g * t⁻¹ ∈ P.leviSubgroup := by
  constructor
  · rintro ⟨m, hm⟩
    let d := t⁻¹ * (m : G) * g
    let a := R.zeroProjection hI d
    have ha : a * (y : R.zeroGroup) * a⁻¹ = y := by
      apply Subtype.ext
      rw [conj_zeroProjection hI d y.val]
      calc
        _ = t⁻¹ * ((m : G) * (g * (y : G) * g⁻¹) * (m : G)⁻¹) * t := by unfold d; group
        _ = _ := by rw [← hm]; group
    have haH := hc (Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp ha))
    let s := R.splitProjection hI d
    have hs : (s : G) ∈ P.leviSubgroup := by
      intro X hX
      have hfix : R.adjoint (s : G) ⟨X, P.splitPart_le hX⟩ = ⟨X, P.splitPart_le hX⟩ := by
        rw [R.adjoint_eq_one_of_splitComponent s.property]
        rfl
      simpa only [R.coe_adjoint_apply, ← R.ad_apply] using congrArg Subtype.val hfix
    have hmem := P.leviSubgroup.mul_mem (P.leviSubgroup.inv_mem m.property)
      (P.leviSubgroup.mul_mem (ht ⟨a,haH⟩) hs)
    change (m : G)⁻¹ * (t * (a : G) * t⁻¹ * (s : G)) ∈ P.leviSubgroup at hmem
    rw [mul_assoc _ t⁻¹, ← R.splitComponent_commute hI s, ← mul_assoc (t * (a : G)),
      mul_assoc t (a : G), R.zeroProjection_mul_splitProjection hI d] at hmem
    convert hmem using 1
    unfold d
    group
  · intro h
    refine ⟨⟨_, P.leviSubgroup.inv_mem h⟩, ?_⟩
    change _ = (g * t⁻¹)⁻¹ * _ * ((g * t⁻¹)⁻¹)⁻¹
    group

/-- A finite family of compact representatives for the Levi cosets `L g`
carrying a Cartan into the Levi. Its index type can be empty. -/
structure CartanLeviFamily (𝔥 : LieSubalgebra ℝ R.lieAlgebra) where
  Index : Type v
  finiteIndex : Fintype Index
  rep : Index → R.maximalCompact
  family : P.IsCartanLeviFamily 𝔥 rep

attribute [instance] CartanLeviFamily.finiteIndex

set_option maxHeartbeats 1200000 in
theorem nonempty_cartanLeviFamily (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥) :
    Nonempty (P.CartanLeviFamily 𝔥) := by
  have hI := connectedRealPointsInnerType A G R hR
  let := R.locallyCompactSpace_zeroGroup
  let := R.t2Space
  let : LocallyCompactSpace (R.cartanSubgroup 𝔥) := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  let μH : Measure (R.cartanSubgroup 𝔥) := Measure.haar
  obtain ⟨x,hx,hc⟩ := ((R.ae_isRegular_cartanSubgroup hR hh.1 μH).and
    (R.ae_centralizer_le_cartanSubgroup hR hh.1 μH)).exists
  obtain ⟨s,hs⟩ := leviClassRepresentatives R hR P x.val hx
  choose t ht using fun j : ↥s => hs.1 j.val j.property
  have hmem (j : ↥s) : (t j : G) * (x : G) * (t j : G)⁻¹ ∈ P.leviSubgroup := by
    rw [← show (j.val : G) = (t j : G) * (x : G) * (t j : G)⁻¹ from ht j]
    exact j.val.property
  choose u hu _ using fun j => Langlands.RealReductive.RealReductiveGroup.exists_compact_of_conj_mem_levi
    hR hh P hx (t j : G) (hmem j)
  let k (j : ↥s) := (u j)⁻¹
  have htk (j : ↥s) : (t j : G) * (k j : G)⁻¹ ∈ P.leviSubgroup := by
    simpa only [k,Subgroup.coe_inv,inv_inv] using hu j
  have hhj (j : ↥s) := P.conj_cartan_mem_levi_of_regular hh.1 hx (hmem j)
  have he (g : G) (j : ↥s) :
      (∃ m : P.leviSubgroup, (j.val : G) = (m : G) * (g * (x : G) * g⁻¹) * (m : G)⁻¹) ↔
        g * (k j : G)⁻¹ ∈ P.leviSubgroup := by
    rw [show (j.val : G) = (t j : G) * (x : G) * (t j : G)⁻¹ from ht j,
      P.leviConjugate_iff_same_coset hI x hc g (t j) (hhj j)]
    constructor
    · intro h
      simpa only [mul_assoc,inv_mul_cancel_left] using P.leviSubgroup.mul_mem h (htk j)
    · intro h
      simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using
        P.leviSubgroup.mul_mem h (P.leviSubgroup.inv_mem (htk j))
  refine ⟨⟨↥s,inferInstance,k,fun j z => ?_, ?_⟩⟩
  · rw [show (k j : G) * (z : G) * (k j : G)⁻¹ = ((t j : G) * (k j : G)⁻¹)⁻¹ *
      ((t j : G) * (z : G) * (t j : G)⁻¹) * ((t j : G) * (k j : G)⁻¹) by group]
    exact P.leviSubgroup.mul_mem (P.leviSubgroup.mul_mem (P.leviSubgroup.inv_mem (htk j))
      (hhj j z)) (htk j)
  intro y hy g hg
  have hg₀ := P.conj_cartan_mem_levi_of_regular hh.1 hy hg x
  rw [← conj_zeroProjection hI g x.val] at hg₀
  obtain ⟨a, ⟨ha,hm⟩, huq⟩ := hs.2 _ hg₀
  rw [conj_zeroProjection hI g x.val] at hm huq
  refine ⟨⟨a,ha⟩,(he g ⟨a,ha⟩).mp hm,?_⟩
  intro j hj
  exact Subtype.ext (huq _ ⟨j.property,(he g j).mpr hj⟩)

namespace CartanLeviFamily
variable {P} (F : P.CartanLeviFamily 𝔥)

/-- The finite numerator, counting a summand for each coset `L g` even
when two evaluations are conjugate at an exceptional element. -/
def numerator (Θ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual) (y : R.cartanSubgroup 𝔥) : ℂ :=
  F.family.cartanInducingSum Θ ν y

/-- The evaluations of the family give all Levi classes without repetitions
when the centralizer of the point is contained in the Cartan. -/
theorem representatives (hI : R.IsInnerType) (y : R.cartanSubgroup 𝔥) (hy : R.IsRegular (y : G))
    (hc : Subgroup.centralizer {(y : R.zeroGroup)} ≤ R.cartanSubgroup 𝔥) :
    P.IsLeviClassRepresentatives y.val (Finset.univ.image (F.family.point y)) ∧
      Function.Injective (F.family.point y) := by
  have he (g : G) (j : F.Index) :
      (∃ m : P.leviSubgroup, (F.family.point y j : G) = (m : G) * (g * (y : G) * g⁻¹) * (m : G)⁻¹) ↔
        g * (F.rep j : G)⁻¹ ∈ P.leviSubgroup :=
    P.leviConjugate_iff_same_coset hI y hc g (F.rep j) (F.family.1 j)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨⟨F.rep j, R.maximalCompact_le_zeroGroup (F.rep j).property⟩, rfl⟩
  · intro g hg
    obtain ⟨j,hj,hu⟩ := F.family.2 y hy g hg
    refine ⟨F.family.point y j, ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
      (he g j).mpr hj⟩, ?_⟩
    rintro a ⟨ha, hm⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact congrArg (F.family.point y) (hu i ((he g i).mp hm))
  · intro i j hij
    refine (F.family.2 y hy (F.rep j) (F.family.1 j y)).unique ((he (F.rep j) i).mp ⟨1, ?_⟩) ?_
    · rw [hij, IsCartanLeviFamily.coe_point, Subgroup.coe_one, one_mul, inv_one, mul_one]
    · rw [mul_inv_cancel]
      exact P.leviSubgroup.one_mem

variable {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
  {Θ : P.zeroLevi.zeroGroup → ℂ} {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
  {χ : P.zeroLevi.splitComponent →* ℂˣ}

/-- Strong regularity permits direct evaluation by the fixed family. -/
theorem numerator_eq (hR : R.IsConnectedRealPoints)
    (hΘ : IsRegularCharacterFunction (R := P.zeroLevi) δ χ μM Θ) (ν : P.ComplexDual)
    (y : R.cartanSubgroup 𝔥) (hy : R.IsRegular (y : G))
    (hc : Subgroup.centralizer {(y : R.zeroGroup)} ≤ R.cartanSubgroup 𝔥) :
    F.numerator Θ ν y =
      (Real.sqrt |R.weylDiscriminant (y : G)| : ℂ) * P.inducedCharacter Θ ν y.val := by
  obtain ⟨hs,hi⟩ := F.representatives (connectedRealPointsInnerType A G R hR) y hy hc
  have hF := inducingCharacterTermInvariance R hR P δ μM inferInstance χ Θ hΘ ν
  have hD : (Real.sqrt |R.weylDiscriminant (y : G)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hy))
  rw [P.inducedCharacter_eq Θ ν hF hy hs, ← mul_assoc, mul_inv_cancel₀ hD, one_mul,
    Finset.sum_image hi.injOn]
  rfl

/-- On the entire regular part the numerator is independent of the family.
This includes regular points with extra centralizing components. -/
theorem numerator_eq_of_regular (F' : P.CartanLeviFamily 𝔥) (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra 𝔥)
    (hΘ : IsRegularCharacterFunction (R := P.zeroLevi) δ χ μM Θ) (ν : P.ComplexDual)
    (y : R.cartanSubgroup 𝔥) (hy : R.IsRegular (y : G)) :
    F.numerator Θ ν y = F'.numerator Θ ν y := by
  let := R.locallyCompactSpace_zeroGroup
  let := R.t2Space
  let : LocallyCompactSpace (R.cartanSubgroup 𝔥) := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  let μH : Measure (R.cartanSubgroup 𝔥) := Measure.haar
  let U := {z : R.cartanSubgroup 𝔥 | R.IsRegular (z : G)}
  have hi : Continuous (fun z : R.cartanSubgroup 𝔥 => (z : G)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have ho : IsOpen U := R.isOpen_regularSet.preimage hi
  suffices hae : F.numerator Θ ν =ᵐ[μH.restrict U] F'.numerator Θ ν from
    Measure.eqOn_open_of_ae_eq hae ho (F.family.continuousOn_cartanInducingSum hR hΘ)
      (F'.family.continuousOn_cartanInducingSum hR hΘ) hy
  apply (ae_restrict_iff' ho.measurableSet).mpr
  filter_upwards [R.ae_centralizer_le_cartanSubgroup hR hh μH] with z hc hz
  exact (F.numerator_eq hR hΘ ν z hz hc).trans (F'.numerator_eq hR hΘ ν z hz hc).symm

end CartanLeviFamily
end Langlands.RealReductive.ParabolicPair
