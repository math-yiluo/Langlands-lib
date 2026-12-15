import Langlands.Representation.RealReductive.CartanLeviWeylRepresentatives
import Langlands.Representation.RealReductive.LeviClassRepresentativesProof
import Langlands.Representation.RealReductive.CartanConjugationParameters
import Langlands.Representation.RealReductive.CompactCartanSliceRoots

/-! # Uniform compact conjugators from a Cartan into a Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure Set
open scoped Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- Compact elements carrying the Cartan into the Levi, indexing the left Levi cosets of
all conjugators carrying any given regular point into the Levi. -/
def IsCartanLeviFamily (𝔥 : LieSubalgebra ℝ R.lieAlgebra) {J : Type v}
    (k : J → R.maximalCompact) : Prop :=
  (∀ j (y : R.cartanSubgroup 𝔥), (k j : G) * (y : G) * (k j : G)⁻¹ ∈ P.leviSubgroup) ∧
  ∀ y : R.cartanSubgroup 𝔥, R.IsRegular (y : G) →
    ∀ g : G, g * (y : G) * g⁻¹ ∈ P.leviSubgroup → ∃! j, g * (k j : G)⁻¹ ∈ P.leviSubgroup

/-- A conjugator taking one regular point into the Levi takes the entire Cartan there. -/
theorem conj_cartan_mem_levi_of_regular (hh : R.IsCartanSubalgebra 𝔥)
    {y : R.cartanSubgroup 𝔥} (hy : R.IsRegular (y : G)) {g : G}
    (hg : g * (y : G) * g⁻¹ ∈ P.leviSubgroup) (z : R.cartanSubgroup 𝔥) :
    g * (z : G) * g⁻¹ ∈ P.leviSubgroup := by
  have hfixed : 𝔥 = R.fixedSubalgebra (y : G) :=
    R.eq_fixedSubalgebra_of_isRegular_of_le hy hh
      (fun X hX => R.mem_fixedSubalgebra.mpr (R.mem_cartanSubgroup.mp y.2 X hX))
  intro X hX
  let Y : R.lieAlgebra := ⟨X, P.splitPart_le hX⟩
  let Z := R.adjoint g⁻¹ Y
  have hback : R.adjoint g Z = Y := R.adjoint_adjoint_inv g Y
  have hY : R.adjoint (g * (y : G) * g⁻¹) Y = Y :=
    Subtype.ext (by rw [R.coe_adjoint_apply, ← R.ad_apply]; exact hg X hX)
  rw [← hback, R.adjoint_conjugate_apply] at hY
  have hZ : Z ∈ 𝔥 := by
    rw [hfixed]
    exact R.mem_fixedSubalgebra.mpr ((R.adjoint g).injective hY)
  have h : R.adjoint (g * (z : G) * g⁻¹) Y = Y := by
    rw [← hback, R.adjoint_conjugate_apply, R.mem_cartanSubgroup.mp z.2 Z hZ]
  have he := congrArg Subtype.val h
  rw [R.coe_adjoint_apply, ← R.ad_apply] at he
  exact he

private theorem leviConj_iff_mul_inv_mem (h₀ : R.zeroGroup = ⊤) (y : R.cartanSubgroup 𝔥)
    (hc : Subgroup.centralizer {(y : R.zeroGroup)} ≤ R.cartanSubgroup 𝔥)
    (g t : G) (ht : ∀ z : R.cartanSubgroup 𝔥, t * (z : G) * t⁻¹ ∈ P.leviSubgroup) :
    (∃ m : P.leviSubgroup, t * (y : G) * t⁻¹ = (m : G) * (g * (y : G) * g⁻¹) * (m : G)⁻¹) ↔
      g * t⁻¹ ∈ P.leviSubgroup := by
  constructor
  · rintro ⟨m, hm⟩
    let a : R.zeroGroup := ⟨t⁻¹ * (m : G) * g, by rw [h₀]; exact Subgroup.mem_top _⟩
    have ha : a * (y : R.zeroGroup) * a⁻¹ = y := by
      apply Subtype.ext
      change (t⁻¹ * (m : G) * g) * (y : G) * (t⁻¹ * (m : G) * g)⁻¹ = (y : G)
      calc
        _ = t⁻¹ * ((m : G) * (g * (y : G) * g⁻¹) * (m : G)⁻¹) * t := by group
        _ = _ := by rw [← hm]; group
    have haH := hc (Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp ha))
    have h := P.leviSubgroup.mul_mem (P.leviSubgroup.inv_mem m.2) (ht ⟨a, haH⟩)
    change (m : G)⁻¹ * (t * (t⁻¹ * (m : G) * g) * t⁻¹) ∈ P.leviSubgroup at h
    convert h using 1
    group
  · intro h
    refine ⟨⟨_, P.leviSubgroup.inv_mem h⟩, ?_⟩
    change _ = (g * t⁻¹)⁻¹ * _ * ((g * t⁻¹)⁻¹)⁻¹
    group

open private Langlands.RealReductive.RealReductiveGroup.exists_compact_of_conj_mem_levi from
  Langlands.Representation.RealReductive.CartanLeviClassGeometry

private theorem exists_compact_at_class (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsThetaStableCartan 𝔥) (x : R.cartanSubgroup 𝔥) (hx : R.IsRegular (x : G))
    (hc : Subgroup.centralizer {(x : R.zeroGroup)} ≤ R.cartanSubgroup 𝔥)
    (a : P.leviSubgroup) (ha : ∃ t : R.zeroGroup, (a : G) = ((t * x.val * t⁻¹ : R.zeroGroup) : G)) :
    ∃ k : R.maximalCompact,
      (∀ z : R.cartanSubgroup 𝔥, (k : G) * (z : G) * (k : G)⁻¹ ∈ P.leviSubgroup) ∧
      ∀ g : G, (∃ m : P.leviSubgroup, (a : G) = (m : G) * (g * (x : G) * g⁻¹) * (m : G)⁻¹) ↔
        g * (k : G)⁻¹ ∈ P.leviSubgroup := by
  obtain ⟨t, ht⟩ := ha
  change (a : G) = (t : G) * (x : G) * (t : G)⁻¹ at ht
  have htL : (t : G) * (x : G) * (t : G)⁻¹ ∈ P.leviSubgroup := ht ▸ a.property
  obtain ⟨u, hu, _⟩ := Langlands.RealReductive.RealReductiveGroup.exists_compact_of_conj_mem_levi
    hR hh P hx (t : G) htL
  let k := u⁻¹
  have htk : (t : G) * (k : G)⁻¹ ∈ P.leviSubgroup := by
    simpa only [k, Subgroup.coe_inv, inv_inv] using hu
  have htp := P.conj_cartan_mem_levi_of_regular hh.1 hx htL
  refine ⟨k, ?_, fun g => ?_⟩
  · intro z
    rw [show (k : G) * (z : G) * (k : G)⁻¹ = ((t : G) * (k : G)⁻¹)⁻¹ *
      ((t : G) * (z : G) * (t : G)⁻¹) * ((t : G) * (k : G)⁻¹) by group]
    exact P.leviSubgroup.mul_mem (P.leviSubgroup.mul_mem (P.leviSubgroup.inv_mem htk) (htp z)) htk
  · rw [ht, P.leviConj_iff_mul_inv_mem h₀ x hc g t htp]
    constructor
    · intro h
      rw [show g * (k : G)⁻¹ = (g * (t : G)⁻¹) * ((t : G) * (k : G)⁻¹) by group]
      exact P.leviSubgroup.mul_mem h htk
    · intro h
      rw [show g * (t : G)⁻¹ = (g * (k : G)⁻¹) * ((t : G) * (k : G)⁻¹)⁻¹ by group]
      exact P.leviSubgroup.mul_mem h (P.leviSubgroup.inv_mem htk)

/-- A finite family works simultaneously for all regular points of a θ-stable Cartan.
The index type may be empty. -/
theorem exists_isCartanLeviFamily (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsThetaStableCartan 𝔥) :
    ∃ (J : Type v) (_ : Fintype J) (k : J → R.maximalCompact), P.IsCartanLeviFamily 𝔥 k := by
  classical
  have : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  have : T2Space G := R.t2Space
  have : LocallyCompactSpace (R.cartanSubgroup 𝔥) := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  let μH : Measure (R.cartanSubgroup 𝔥) := haar
  obtain ⟨x, hx, hc⟩ := ((R.ae_isRegular_cartanSubgroup hR hh.1 μH).and
    (R.ae_centralizer_le_cartanSubgroup hR hh.1 μH)).exists
  obtain ⟨s, hs⟩ := leviClassRepresentatives R hR P x.val hx
  choose k hk using fun j : ↥s => P.exists_compact_at_class hR h₀ hh x hx hc j.val (hs.1 _ j.2)
  refine ⟨↥s, inferInstance, k, fun j => (hk j).1, ?_⟩
  intro y hy g hg
  let g₀ : R.zeroGroup := ⟨g, by rw [h₀]; exact Subgroup.mem_top _⟩
  obtain ⟨a, ⟨ha, hm⟩, hu⟩ := hs.2 g₀ (P.conj_cartan_mem_levi_of_regular hh.1 hy hg x)
  refine ⟨⟨a, ha⟩, ((hk ⟨a, ha⟩).2 g).mp hm, ?_⟩
  intro j hj
  exact Subtype.ext (hu j.val ⟨j.property, ((hk j).2 g).mpr hj⟩)

namespace IsCartanLeviFamily

variable {P} {J : Type v} {k : J → R.maximalCompact}

/-- The Levi point obtained by one of the compact conjugators. -/
def point (hk : P.IsCartanLeviFamily 𝔥 k) (y : R.cartanSubgroup 𝔥) (j : J) : P.leviSubgroup :=
  ⟨_, hk.1 j y⟩

@[simp] theorem coe_point (hk : P.IsCartanLeviFamily 𝔥 k) (y : R.cartanSubgroup 𝔥) (j : J) :
    (hk.point y j : G) = (k j : G) * (y : G) * (k j : G)⁻¹ := rfl

open Classical in
/-- At a regular point whose centralizer lies in the Cartan, the images are distinct
and give representatives of precisely the Levi classes meeting the ambient orbit. -/
theorem representatives [Fintype J] (hk : P.IsCartanLeviFamily 𝔥 k) (h₀ : R.zeroGroup = ⊤)
    (y : R.cartanSubgroup 𝔥) (hy : R.IsRegular (y : G))
    (hc : Subgroup.centralizer {(y : R.zeroGroup)} ≤ R.cartanSubgroup 𝔥) :
    P.IsLeviClassRepresentatives y.val (Finset.univ.image (hk.point y)) ∧
      Function.Injective (hk.point y) := by
  have he (g : G) (j : J) :
      (∃ m : P.leviSubgroup, (hk.point y j : G) = (m : G) * (g * (y : G) * g⁻¹) * (m : G)⁻¹) ↔
        g * (k j : G)⁻¹ ∈ P.leviSubgroup :=
    P.leviConj_iff_mul_inv_mem h₀ y hc g (k j) (hk.1 j)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨⟨(k j : G), by rw [h₀]; exact Subgroup.mem_top _⟩, rfl⟩
  · intro g hg
    obtain ⟨j, hj, hu⟩ := hk.2 y hy g hg
    refine ⟨hk.point y j, ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
      (he g j).mpr hj⟩, ?_⟩
    rintro a ⟨ha, hm⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact congrArg (hk.point y) (hu i ((he g i).mp hm))
  · intro i j hij
    refine (hk.2 y hy (k j) (hk.1 j y)).unique ((he (k j) i).mp ⟨1, ?_⟩) ?_
    · rw [hij, coe_point, Subgroup.coe_one, one_mul, inv_one, mul_one]
    · rw [mul_inv_cancel]
      exact P.leviSubgroup.one_mem

end IsCartanLeviFamily

end Langlands.RealReductive.ParabolicPair
