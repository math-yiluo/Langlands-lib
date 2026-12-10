import Langlands.Representation.RealReductive.UnitaryBlockLieOrbital
import Langlands.Representation.RealReductive.UnitaryLieCartanCharacteristicEquations

/-!
# Coordinates at a simple angular wall

A simple wall has one repeated eigenangle. The increasing enumeration of
its eigenvalue block gives a rank-two normal line, while the other angle
blocks are fixed along that line.
-/

open Filter Function Set Topology
open scoped Classical

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} {n : ℕ}

local notation "Angles" => TorusAngles ι n

/-- The wall with the indicated equal angles and all other increasing pairs distinct. -/
def unitaryLieSimpleWall (i : ι) (k l : Fin n) : Set Angles :=
  {θ | θ (i, k) = θ (i, l) ∧ ∀ j a b, a < b → θ (j, a) = θ (j, b) →
    j = i ∧ a = k ∧ b = l}

/-- The difference of the two coordinate vectors at the wall. -/
def unitaryLieWallNormal (i : ι) (k l : Fin n) : Angles :=
  Pi.single (i, k) 1 - Pi.single (i, l) 1

theorem unitaryLieWallNormal_apply {i : ι} {k l : Fin n} (q : ι × Fin n) :
    unitaryLieWallNormal i k l q = (if q = (i, k) then 1 else 0) -
      (if q = (i, l) then 1 else 0) := by
  simp [unitaryLieWallNormal, Pi.single_apply]

variable {i : ι} {k l : Fin n}

@[simp]
theorem unitaryLieWallNormal_left (hkl : k < l) :
    unitaryLieWallNormal i k l (i, k) = 1 := by
  simp [unitaryLieWallNormal_apply, hkl.ne]

@[simp]
theorem unitaryLieWallNormal_right (hkl : k < l) :
    unitaryLieWallNormal i k l (i, l) = -1 := by
  simp [unitaryLieWallNormal_apply, hkl.ne']

theorem unitaryLieWallNormal_other (q : ι × Fin n) (hk : q ≠ (i, k)) (hl : q ≠ (i, l)) :
    unitaryLieWallNormal i k l q = 0 := by
  simp [unitaryLieWallNormal_apply, hk, hl]

private theorem mem_unitaryLieSimpleWall_pair {θ : Angles} (hθ : θ ∈ unitaryLieSimpleWall i k l)
    {j : ι} {a b : Fin n} (hne : a ≠ b) (h : θ (j, a) = θ (j, b)) :
    j = i ∧ (a = k ∧ b = l ∨ a = l ∧ b = k) := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · obtain ⟨rfl, rfl, rfl⟩ := hθ.2 j a b hab h
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hθ.2 j b a hba h.symm
    exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem eventually_unitaryLieRegularAngles_wallNormal [Fintype ι]
    {θ : TorusAngles ι n}
    (hθ : θ ∈ unitaryLieSimpleWall i k l) (hkl : k < l) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, θ + t • unitaryLieWallNormal i k l ∈ unitaryLieRegularAngles := by
  let v := unitaryLieWallNormal i k l
  let f (t : ℝ) (j : ι) (a b : Fin n) := (θ + t • v) (j, a) - (θ + t • v) (j, b)
  have hf (j : ι) (a b : Fin n) : Continuous fun t => f t j a b := by
    change Continuous fun t : ℝ => (θ (j, a) + t * v (j, a)) - (θ (j, b) + t * v (j, b))
    fun_prop
  have he (j : ι) (a b : Fin n) :
      ∀ᶠ t : ℝ in 𝓝[≠] 0, a < b → f t j a b ≠ 0 := by
    by_cases hab : a < b
    · by_cases hf0 : f 0 j a b = 0
      · have ht : θ (j, a) = θ (j, b) := by
          simpa [f, sub_eq_zero] using hf0
        obtain ⟨hj, ha, hb⟩ := hθ.2 j a b hab ht
        subst j
        subst a
        subst b
        filter_upwards [eventually_mem_nhdsWithin] with t ht _
        have ht' : t ≠ 0 := ht
        change θ (i, k) + t * v (i, k) - (θ (i, l) + t * v (i, l)) ≠ 0
        rw [show v (i, k) = 1 from unitaryLieWallNormal_left hkl,
          show v (i, l) = -1 from unitaryLieWallNormal_right hkl, hθ.1]
        intro he
        apply ht'
        linarith
      · exact ((hf j a b).continuousAt.eventually_ne hf0).filter_mono nhdsWithin_le_nhds |>.mono
          (fun _ ht _ => ht)
    · exact Eventually.of_forall fun _ h => (hab h).elim
  filter_upwards [Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr
    fun a => Filter.eventually_all.mpr (he j a)] with t ht
  intro j a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact ht j a b h (sub_eq_zero.mpr hab)
  · exact ht j b a h (sub_eq_zero.mpr hab.symm)

variable {θ : TorusAngles ι n} {d : ι → Fin n → ℂ}

local notation "c₀" => unitaryClusterLabel (d i) k
local notation "m₀" => unitaryClusterSize (d i) (unitaryClusterLabel (d i) k)
local notation "idx" j:max c:max u:max => unitaryClusterCoordinates (d j) ⟨c, u⟩

private theorem unitaryLieSimpleWall_label_iff (hθ : θ ∈ unitaryLieSimpleWall i k l)
    (hd : ∀ j a b, d j a = d j b ↔ θ (j, a) = θ (j, b)) (a : Fin n) :
    unitaryClusterLabel (d i) a = c₀ ↔ a = k ∨ a = l := by
  constructor
  · intro he
    by_cases ha : a = k
    · exact Or.inl ha
    · have h := mem_unitaryLieSimpleWall_pair hθ ha
        ((hd i a k).mp (congrArg Subtype.val he))
      exact Or.inr (h.2.resolve_left (by simp [ha])).1
  · intro h
    rcases h with he | he
    · rw [he]
    · rw [he]
      exact Subtype.ext ((hd i l k).mpr hθ.1.symm)

/-- The colliding block has two coordinates, in the order of the wall indices. -/
theorem unitaryLieSimpleWall_blockCoordinates (hθ : θ ∈ unitaryLieSimpleWall i k l)
    (hd : ∀ j a b, d j a = d j b ↔ θ (j, a) = θ (j, b)) (hkl : k < l) :
    ∃ hm : m₀ = 2, ∀ a : Fin 2,
      idx i c₀ ((finCongr hm).symm a) = if a = 0 then k else l := by
  classical
  have hlabel := unitaryLieSimpleWall_label_iff hθ hd
  let f (a : Fin 2) : UnitaryClusterFiber (d i) c₀ :=
    if h : a = 0 then ⟨k, rfl⟩ else ⟨l, (hlabel l).mpr (Or.inr rfl)⟩
  have hf : Bijective f := by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, hkl.ne, hkl.ne']
    · rintro ⟨j, hj⟩
      rcases (hlabel j).mp hj with rfl | rfl
      · exact ⟨0, by simp [f]⟩
      · exact ⟨1, by simp [f]⟩
  have hm : m₀ = 2 := (Fintype.card_congr (Equiv.ofBijective f hf).symm).trans (Fintype.card_fin 2)
  refine ⟨hm, ?_⟩
  let q (j : Fin 2) := idx i c₀ ((finCongr hm).symm j)
  have hmem (j : Fin 2) : q j = k ∨ q j = l := (hlabel _).mp (unitaryClusterLabel_coordinates _ _ _)
  have hq : q 0 < q 1 := (unitaryClusterOrderIso (d i) c₀).strictMono (by
    change ((finCongr hm).symm 0).val < ((finCongr hm).symm 1).val
    exact Nat.zero_lt_one)
  have h0 : q 0 = k := by
    rcases hmem 0 with h | h
    · exact h
    · rcases hmem 1 with h' | h' <;> rw [h, h'] at hq <;> omega
  have h1 : q 1 = l := by
    rcases hmem 1 with h | h
    · rw [h0, h] at hq
      exact (lt_irrefl _ hq).elim
    · exact h
  intro a
  fin_cases a
  · exact h0
  · exact h1

/-- The normal vector has zero projection in every block other than the colliding pair. -/
theorem unitaryLieSimpleWall_normal_otherBlocks [Fintype ι] (hθ : θ ∈ unitaryLieSimpleWall i k l)
    (hd : ∀ j a b, d j a = d j b ↔ θ (j, a) = θ (j, b)) (j : ι) (c : UnitaryCluster (d j))
    (hc : (⟨j, c⟩ : Σ j, UnitaryCluster (d j)) ≠ ⟨i, c₀⟩) :
    unitaryBlockAngleEquiv d (unitaryLieWallNormal i k l) j c = 0 := by
  have hlabel : unitaryClusterLabel (d i) l = c₀ :=
    (unitaryLieSimpleWall_label_iff hθ hd l).mpr (Or.inr rfl)
  funext u
  change unitaryLieWallNormal i k l (j, idx j c u) = 0
  apply unitaryLieWallNormal_other
  · rintro he
    have ⟨hji, hu⟩ := Prod.ext_iff.mp he
    change j = i at hji
    change idx j c u = k at hu
    subst j
    have h := unitaryClusterLabel_coordinates (d i) c u
    rw [hu] at h
    exact hc (congrArg (Sigma.mk i) h.symm)
  · rintro he
    have ⟨hji, hu⟩ := Prod.ext_iff.mp he
    change j = i at hji
    change idx j c u = l at hu
    subst j
    have h := unitaryClusterLabel_coordinates (d i) c u
    rw [hu, hlabel] at h
    exact hc (congrArg (Sigma.mk i) h.symm)

end

end Langlands.RealReductive
