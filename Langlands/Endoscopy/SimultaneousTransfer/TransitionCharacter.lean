import Langlands.Endoscopy.SimultaneousTransfer.TransitionOrbit
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Transition functions from characters of the fiber product -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {F : Type u} [Field F] {H J K V : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}

namespace ChartIso
variable (I : ChartIso θ σ) (E : Auxiliary θ φ) (B : Auxiliary σ ψ)

/-- Rational points of the ordinary fiber product, using the linear part
of the identification on the base. -/
def fiberGroup : Subgroup (rationalPoints J × rationalPoints V) where
  carrier := {x | rationalPoints.map I.group.hom (E.project x.1) = B.project x.2}
  one_mem' := by simp
  mul_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, map_mul] at *
    rw [ha, hb]
  inv_mem' := by
    rintro ⟨a,b⟩ ha
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv, map_inv] at *
    rw [ha]

/-- The space of simultaneous lifts is a translate of the ordinary fiber product. -/
def fiber : Set (rationalPoints J × rationalPoints V) :=
  {x | I.map (E.project x.1) = B.project x.2}

theorem fiber_nonempty : (I.fiber E B).Nonempty := by
  obtain ⟨q, hq⟩ := B.project_surjective (I.map (E.project 1))
  exact ⟨(1, q), hq.symm⟩

variable {I E B}

theorem mul_mem_fiber (g : I.fiberGroup E B) {x : rationalPoints J × rationalPoints V}
    (hx : x ∈ I.fiber E B) : g.val * x ∈ I.fiber E B := by
  have hg : rationalPoints.map I.group.hom (E.project g.val.1) = B.project g.val.2 := g.property
  change I.map (E.project (g.val.1 * x.1)) = B.project (g.val.2 * x.2)
  change I.map (E.project x.1) = B.project x.2 at hx
  rw [map, map_mul, map_mul, map_mul, hg, mul_assoc, ← hx, map]

def displacement {x y : rationalPoints J × rationalPoints V}
    (hx : x ∈ I.fiber E B) (hy : y ∈ I.fiber E B) : I.fiberGroup E B :=
  ⟨x * y⁻¹, by
    change rationalPoints.map I.group.hom (E.project (x.1 * y.1⁻¹)) = B.project (x.2 * y.2⁻¹)
    change I.map (E.project x.1) = B.project x.2 at hx
    change I.map (E.project y.1) = B.project y.2 at hy
    rw [map_mul, map_mul, map_inv, map_inv, map_mul, map_inv, ← hx, ← hy, map, map, mul_inv_rev,
      mul_assoc, ← mul_assoc I.offset, mul_inv_cancel, one_mul]⟩

theorem displacement_mul {x y z : rationalPoints J × rationalPoints V}
    (hx : x ∈ I.fiber E B) (hy : y ∈ I.fiber E B) (hz : z ∈ I.fiber E B) :
    displacement hx hy * displacement hy hz = displacement hx hz := by
  apply Subtype.ext
  change x * y⁻¹ * (y * z⁻¹) = x * z⁻¹
  rw [← mul_assoc, inv_mul_cancel_right]

variable (I E B)

private theorem project_center (c : rationalPoints E.C.toGrp) : E.project (E.includeCenter c) = 1 := by
  rw [← MonoidHom.mem_ker, E.project_ker]
  exact ⟨c, rfl⟩

def centerLeft (c : rationalPoints E.C.toGrp) : I.fiberGroup E B :=
  ⟨(E.includeCenter c, 1), by
    change rationalPoints.map I.group.hom (E.project (E.includeCenter c)) = B.project 1
    rw [project_center, map_one, map_one]⟩

def centerRight (c : rationalPoints B.C.toGrp) : I.fiberGroup E B :=
  ⟨(1, B.includeCenter c), by
    change rationalPoints.map I.group.hom (E.project 1) = B.project (B.includeCenter c)
    rw [project_center, map_one, map_one]⟩

end ChartIso

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {S : Stable E} {T : Stable B} {I : ChartIso θ σ}

/-- A continuous character of the group of simultaneous translations with
the prescribed restrictions on the two central tori. -/
structure TransitionCharacter (S : Stable E) (T : Stable B) (I : ChartIso θ σ) where
  χ : I.fiberGroup E B →* ℂˣ
  continuous : Continuous χ
  first : ∀ c, χ (I.centerLeft E B c) = S.χ c
  second : ∀ c, χ (I.centerRight E B c) = (T.χ c)⁻¹

namespace TransitionCharacter
open ChartIso
variable (D : TransitionCharacter S T I)

private theorem subgroup_nonarch {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] (A : Subgroup G) : NonarchimedeanGroup A where
  is_nonarchimedean U hU := by
    obtain ⟨W, hW, hWU⟩ := (mem_nhds_induced (Subtype.val : A → G) 1 U).mp hU
    obtain ⟨K, hK⟩ := NonarchimedeanGroup.is_nonarchimedean W hW
    exact ⟨K.comap A.subtype continuous_subtype_val, fun _ hx => hWU (hK hx)⟩

private theorem near_one [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom] : ∃ U ∈ 𝓝 (1 : rationalPoints J × rationalPoints V),
    ∀ u : I.fiberGroup E B, u.val ∈ U → D.χ u = 1 := by
  let := Plancherel.rationalPoints_nonarchimedeanGroup J
  let := Plancherel.rationalPoints_nonarchimedeanGroup V
  let := subgroup_nonarch (I.fiberGroup E B)
  have ht : ∀ᶠ x in 𝓝 (1 : I.fiberGroup E B), D.χ x = 1 := by
    filter_upwards [(RankinSelberg.isLocallyConstant_of_continuous_complex_character D.χ
      D.continuous).eventually_eq 1] with x hx
    rw [← map_one D.χ]
    exact Units.ext hx
  exact (mem_nhds_induced (Subtype.val : I.fiberGroup E B → _) 1 {u | D.χ u = 1}).mp ht

variable (o : I.fiber E B) (c : ℂˣ)

/-- The multiplier takes the value `c` at `o`. It is only used on the fiber. -/
def weight (p : rationalPoints J) (q : rationalPoints V) : ℂˣ := by
  classical
  exact if hp : (p, q) ∈ I.fiber E B then D.χ (displacement hp o.property) * c else 1

theorem weight_apply {p : rationalPoints J} {q : rationalPoints V} (h : (p, q) ∈ I.fiber E B) :
    D.weight o c p q = D.χ (displacement h o.property) * c := by
  rw [weight, dite_eq_left h]

@[simp] theorem weight_origin : D.weight o c o.val.1 o.val.2 = c := by
  have he : displacement o.property o.property = 1 := Subtype.ext (mul_inv_cancel _)
  rw [D.weight_apply o c o.property, he, map_one, one_mul]

theorem weight_mul {p r : rationalPoints J} {q z : rationalPoints V}
    (hp : (p, q) ∈ I.fiber E B) (hr : (r, z) ∈ I.fiber E B) :
    D.weight o c p q = D.χ (displacement hp hr) * D.weight o c r z := by
  rw [D.weight_apply o c hp, D.weight_apply o c hr, ← mul_assoc, ← map_mul, displacement_mul]

theorem weight_translate (g : I.fiberGroup E B) {p : rationalPoints J} {q : rationalPoints V}
    (hp : (p, q) ∈ I.fiber E B) :
    D.weight o c (g.val.1 * p) (g.val.2 * q) = D.χ g * D.weight o c p q := by
  have he : displacement (mul_mem_fiber g hp) hp = g := Subtype.ext (mul_inv_cancel_right _ _)
  rw [D.weight_mul o c (mul_mem_fiber g hp) hp, he]

/-- Translation equivariance and one prescribed value determine the multiplier
everywhere on simultaneous lifts. -/
theorem weight_unique (w : rationalPoints J → rationalPoints V → ℂˣ)
    (ho : w o.val.1 o.val.2 = c)
    (hw : ∀ g : I.fiberGroup E B, ∀ p q, (p, q) ∈ I.fiber E B →
      w (g.val.1 * p) (g.val.2 * q) = D.χ g * w p q)
    {p : rationalPoints J} {q : rationalPoints V} (hp : (p, q) ∈ I.fiber E B) :
    w p q = D.weight o c p q := by
  rw [D.weight_apply o c hp, ← ho, ← hw _ _ _ o.property]
  change w p q = w (p * o.val.1⁻¹ * o.val.1) (q * o.val.2⁻¹ * o.val.2)
  rw [inv_mul_cancel_right, inv_mul_cancel_right]

variable [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom]

/-- The test-space transition with this character and normalization. -/
def transition : Transition S T where
  base := I.points.toHomeomorph.trans (Homeomorph.mulRight I.offset)
  weight := D.weight o c
  first := by
    intro p q hp a
    have h := D.weight_translate o c (I.centerLeft E B a) (p := p) (q := q) hp
    rw [D.first] at h
    change D.weight o c (E.includeCenter a * p) (1 * q) = _ at h
    rwa [one_mul] at h
  second := by
    intro p q hp a
    have h := D.weight_translate o c (I.centerRight E B a) (p := p) (q := q) hp
    rw [D.second] at h
    change D.weight o c (1 * p) (B.includeCenter a * q) = _ at h
    rwa [one_mul] at h
  locally := by
    intro p q hp
    obtain ⟨U, hU, hu⟩ := D.near_one
    have h : (fun x => x * (p, q)⁻¹) ⁻¹' U ∈ 𝓝 (p, q) := by
      apply (continuous_id'.mul continuous_const).continuousAt.preimage_mem_nhds
      change U ∈ 𝓝 ((p, q) * (p, q)⁻¹)
      rwa [mul_inv_cancel]
    obtain ⟨W, Z, hW, hpW, hZ, hqZ, hWZ⟩ := mem_nhds_prod_iff'.mp h
    refine ⟨W, Z, hW, hZ, hpW, hqZ, ?_⟩
    intro r hr z hz hrz
    change (r, z) ∈ I.fiber E B at hrz
    change (p, q) ∈ I.fiber E B at hp
    rw [D.weight_mul o c hrz hp, hu (displacement hrz hp) (hWZ (show (r, z) ∈ W ×ˢ Z from ⟨hr, hz⟩)), one_mul]

theorem ratio {p r : rationalPoints J} {q z : rationalPoints V}
    (hp : (p, q) ∈ I.fiber E B) (hr : (r, z) ∈ I.fiber E B) :
    (D.transition o c).weight p q * ((D.transition o c).weight r z)⁻¹ =
      D.χ (displacement hp hr) := by
  exact mul_inv_eq_iff_eq_mul.mpr (D.weight_mul o c hp hr)

end TransitionCharacter
end Langlands.Endoscopy.SimultaneousTransfer
