import Langlands.Endoscopy.Weighted.RestrictedCoinvariants
import Langlands.Endoscopy.Weighted.RestrictedLevels
import Langlands.GroupTheory.TwistCoinvariants

/-! # Computing the image of the principal subgroup on restricted coinvariants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily
open Filter
open scoped Classical
universe u t w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
    {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
    (R : OrbitFamily S J I)

/-- The adele supported at one place. -/
def single (i : V) (a : J i) : R.center := RestrictedProduct.mulSingle R.model i a

namespace LocalAction
variable {R} {A : FrobeniusCentralizer R.center} (P : R.LocalAction A)

theorem coordinates_single (i : V) (a : J i) :
    P.coordinates (R.single i a) = DFinsupp.single i (P.component i a) := by
  apply DFinsupp.ext
  intro j
  change P.component j (RestrictedProduct.mulSingle R.model i a j) = _
  by_cases h : j = i
  · subst j
    rw [RestrictedProduct.mulSingle_eq_same, DFinsupp.single_eq_same]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h, DFinsupp.single_eq_of_ne h]
    rfl

/-- An everywhere Lang-solvable integral level maps to zero on the direct sum.
The level may differ from the restricted product model at finitely many places. -/
theorem productLevel_le (K : ∀ i, Subgroup (J i))
    (hl : ∀ i, ∀ a ∈ K i, ∃ b, a * P.F i b = b) : R.productLevel K ≤ A.boundary.range := by
  rw [← P.ker_proj]
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply Multiplicative.toAdd.injective
  apply DFinsupp.ext
  intro i
  obtain ⟨b, hb⟩ := hl i _ (hx i)
  exact (P.component_eq_zero i (x i)).mpr ⟨b, (eq_div_iff_mul_eq'.mpr hb).symm⟩

variable {B : Type w} [AddCommGroup B] (f : ∀ i, P.Local i →+ B)

theorem total_single (i : V) (a : J i) : P.total f (R.single i a) = f i (P.component i a) := by
  rw [total, coordinates_single, DFinsupp.sumAddHom_single]

/-- The direct sum determines every character trivial on boundaries, without
continuity hypotheses on the character. -/
theorem total_eq (q : R.center →* Multiplicative B) (hk : A.boundary.range ≤ q.ker)
    (hs : ∀ i a, q (R.single i a) = Multiplicative.ofAdd (f i (P.component i a)))
    (x : R.center) : q x = Multiplicative.ofAdd (P.total f x) := by
  have h (c : P.Classes) : ∀ y, P.coordinates y = c →
      q y = Multiplicative.ofAdd (DFinsupp.sumAddHom f c) := by
    induction c using DFinsupp.induction with
    | h0 =>
      intro y hy
      rw [map_zero]
      apply MonoidHom.mem_ker.mp
      apply hk
      rw [← P.ker_proj]
      exact MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd hy)
    | ha i a c _ _ ih =>
      intro y hy
      let z := a.toMul.out
      have hz : P.component i z = a := congrArg Additive.ofMul (QuotientGroup.out_eq' _)
      have he : P.coordinates (y / R.single i z) = c := by
        change (P.proj (y / R.single i z)).toAdd = _
        rw [map_div]
        change P.coordinates y - P.coordinates (R.single i z) = _
        rw [hy, P.coordinates_single, hz, add_sub_cancel_left]
      have hu := ih _ he
      rw [map_div, hs, hz, div_eq_iff_eq_mul] at hu
      rw [hu, map_add, DFinsupp.sumAddHom_single, add_comm]
      rfl
  exact h _ x rfl

/-- If the global class kills exactly principal elements times boundaries, the image
of principal elements in the direct sum is the kernel of the sum of local maps. -/
theorem principal_image (q : R.center →* Multiplicative B)
    (hk : q.ker = A.principal ⊔ A.boundary.range)
    (hs : ∀ i a, q (R.single i a) = Multiplicative.ofAdd (f i (P.component i a))) :
    A.principal.map P.proj = (AddMonoidHom.toMultiplicative (DFinsupp.sumAddHom f)).ker := by
  have he := P.total_eq f q (hk.symm ▸ (le_sup_right : A.boundary.range ≤ A.principal ⊔ _)) hs
  ext c
  obtain ⟨x, rfl⟩ := P.proj_surjective c
  change x ∈ (A.principal.map P.proj).comap P.proj ↔ Multiplicative.ofAdd (P.total f x) = 1
  rw [Subgroup.comap_map_eq, P.ker_proj, ← he, ← MonoidHom.mem_ker, hk]

section Components
open GroupTheory
variable {Q C : Type*} [CommGroup Q] [CommGroup C] (π : R.center →* Q) (c : Q →* C)
    (σ : Q ≃* Q) (s : C ≃* C)

/-- Frobenius class of the component of an adelic point. -/
def componentClass : R.center →* GroupTheory.TwistCoinvariants s :=
  (GroupTheory.twistClass s).comp (c.comp π)

include P in
theorem componentClass_ker (K : ∀ i, Subgroup (J i))
    (hl : ∀ i, ∀ a ∈ K i, ∃ b, a * P.F i b = b)
    (hπ : Function.Surjective π) (hc : Function.Surjective c)
    (hk : π.ker = A.principal ⊔ R.productLevel K)
    (he : ∀ a, π (A.frob a) = σ (π a)) (hs : ∀ x, c (σ x) = s (c x))
    (hn : ∀ x, c x = 1 → ∃ b, b * (σ b)⁻¹ = x) :
    (componentClass π c s).ker = A.principal ⊔ A.boundary.range := by
  have hb (a : R.center) : π (A.boundary a) = π a * (σ (π a))⁻¹ := by
    change π (a / A.frob a) = _
    rw [map_div, he, div_eq_mul_inv]
  have hm (a : R.center) : c (π (A.boundary a)) = twistChange s (c (π a)) := by
    rw [hb, map_mul, map_inv, hs]
    rfl
  have hmem (a : R.center) : a ∈ (componentClass π c s).ker ↔
      c (π a) ∈ (twistChange s).range :=
    QuotientGroup.eq_one_iff (N := (twistChange s).range) _
  apply le_antisymm
  · intro a ha
    obtain ⟨x, hx⟩ := (hmem a).mp ha
    obtain ⟨y, rfl⟩ := hc x
    obtain ⟨t, rfl⟩ := hπ y
    have h : c (π (a / A.boundary t)) = 1 := by
      rw [map_div, map_div, hm, hx, div_eq_mul_inv, mul_inv_cancel]
    obtain ⟨b, hb'⟩ := hn _ h
    obtain ⟨u, rfl⟩ := hπ b
    have hu : a / A.boundary t / A.boundary u ∈ π.ker := by
      rw [MonoidHom.div_mem_ker_iff, hb, hb']
    have hle : π.ker ≤ A.principal ⊔ A.boundary.range := by
      rw [hk]
      exact sup_le_sup_left (P.productLevel_le K hl) _
    have hprod := (A.principal ⊔ A.boundary.range).mul_mem
      ((A.principal ⊔ A.boundary.range).mul_mem (hle hu) (Subgroup.mem_sup_right ⟨u, rfl⟩))
      (Subgroup.mem_sup_right ⟨t, rfl⟩)
    rwa [div_mul_cancel, div_mul_cancel] at hprod
  · refine sup_le ?_ ?_
    · intro a ha
      have h : a ∈ π.ker := hk.symm ▸ Subgroup.mem_sup_left ha
      rw [hmem, MonoidHom.mem_ker.mp h, map_one]
      exact Subgroup.one_mem _
    · rintro _ ⟨a, rfl⟩
      exact (hmem _).mpr ⟨_, (hm a).symm⟩

end Components
end LocalAction
end Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily
