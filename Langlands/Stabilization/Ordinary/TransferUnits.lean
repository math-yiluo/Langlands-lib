import Langlands.Endoscopy.Global.TransferSetup
import Langlands.TraceFormula.Ordinary.Global

/-! # Central units for finite enlargement of ordinary transfer tests -/

noncomputable section

open Langlands.Endoscopy.Global Langlands.Global Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric
open scoped Pointwise Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.TransferUnits

/-- The outside unit on a finite product is the product of the local units. -/
theorem awayUnit_pi {α : Type*} [Fintype α] {G : α → Type*} [∀ i, Group (G i)]
    {K Z : ∀ i, Subgroup (G i)} {ζ : ∀ i, Z i →* Circle}
    (hζ : ∀ i, ∀ z : Z i, z.val ∈ K i → ζ i z = 1) (x : ∀ i, G i) :
    awayUnit (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ Z) (piCharacter ζ) x =
      ∏ i, awayUnit (K i) (Z i) (ζ i) (x i) := by
  have hπ : ∀ z : Subgroup.pi Set.univ Z, z.val ∈ Subgroup.pi Set.univ K →
      piCharacter ζ z = 1 := by
    intro z hz
    rw [piCharacter_apply]
    exact Finset.prod_eq_one fun i _ => hζ i _ (hz i (Set.mem_univ i))
  by_cases h : ∀ i, x i ∈ (K i : Set (G i)) * Z i
  · have ex (i : α) : ∃ k : G i, ∃ z : Z i, k ∈ K i ∧ k * z.val = x i := by
      obtain ⟨k, hk, z, hz, e⟩ := Set.mem_mul.mp (h i)
      exact ⟨k, ⟨z, hz⟩, hk, e⟩
    choose k z hk e using ex
    let u : Subgroup.pi Set.univ Z := ⟨fun i => (z i).val, fun i _ => (z i).property⟩
    have hx : x = k * u.val := funext fun i => (e i).symm
    rw [hx, awayUnit_mul hπ (show k ∈ Subgroup.pi Set.univ K from fun i _ => hk i) u,
      piCharacter_apply]
    have hv (i : α) : awayUnit (K i) (Z i) (ζ i) ((k * u.val) i) =
        (ζ i (z i) : ℂ)⁻¹ := awayUnit_mul (hζ i) (hk i) (z i)
    rw [Finset.prod_congr rfl fun i _ => hv i, Finset.prod_inv_distrib]
    exact congrArg Inv.inv (map_prod Circle.coeHom (fun i => ζ i (z i)) Finset.univ)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have he : (∏ a, awayUnit (K a) (Z a) (ζ a) (x a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by exact awayUnit_eq_zero hi)
    rw [he]
    apply awayUnit_eq_zero
    intro hx
    obtain ⟨k, hk, z, hz, e⟩ := Set.mem_mul.mp hx
    exact hi (Set.mem_mul.mpr ⟨k i, hk i (Set.mem_univ i), z i, hz i (Set.mem_univ i),
      congrFun e i⟩)

variable {F : Type} [Field F] [NumberField F] {v : Place F}
  {A : LocalTestData v} (h : A.Unramified) (hu : ∀ z, ‖(A.χ z : ℂ)‖ = 1) (i : A.I)

include h in
theorem character_eq {z w : A.Z} (e : A.embed i z = A.embed i w) : A.χ z = A.χ w := by
  have he : A.embed i (z * w⁻¹) ∈ A.K i := by
    rw [map_mul, map_inv, e, mul_inv_cancel]
    exact (A.K i).one_mem
  have a := h i _ he
  rw [map_mul, map_inv, mul_inv_eq_one] at a
  exact a

/-- A unitary unramified character on the abstract central group descends
to its image in each component, even without an injectivity hypothesis. -/
def imageCharacter (h : A.Unramified) (hu : ∀ z, ‖(A.χ z : ℂ)‖ = 1)
    (i : A.I) : (A.embed i).range →* Circle where
  toFun y := ⟨(A.χ y.property.choose : ℂ), by
    change (A.χ y.property.choose : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right]
    exact hu _⟩
  map_one' := by
    apply Subtype.ext
    have e := character_eq h i ((show A.embed i
        (1 : (A.embed i).range).property.choose = 1 from
          (1 : (A.embed i).range).property.choose_spec).trans (map_one _).symm)
    rw [map_one] at e
    exact congrArg Units.val e
  map_mul' y w := by
    apply Subtype.ext
    have e : A.χ (y * w).property.choose = A.χ (y.property.choose * w.property.choose) := by
      apply character_eq h i
      rw [map_mul, y.property.choose_spec, w.property.choose_spec]
      exact (y * w).property.choose_spec
    rw [map_mul] at e
    exact congrArg Units.val e

theorem imageCharacter_apply (z : A.Z) :
    (imageCharacter h hu i ((A.embed i).rangeRestrict z) : ℂ) = (A.χ z : ℂ) :=
  congrArg Units.val (character_eq h i ((A.embed i).rangeRestrict z).property.choose_spec)

theorem imageCharacter_unramified (z : (A.embed i).range) (hz : z.val ∈ A.K i) :
    imageCharacter h hu i z = 1 := by
  obtain ⟨_, ⟨a, rfl⟩⟩ := z
  apply Subtype.ext
  exact (imageCharacter_apply h hu i a).trans (congrArg Units.val (h i a hz))

theorem eval_eq_awayUnit {f : A.Test} (hf : A.IsUnitTest f) (x : (A.C i).points) :
    A.eval i x f = awayUnit (A.K i) (A.embed i).range (imageCharacter h hu i) x := by
  by_cases hx : x ∈ (A.K i : Set (A.C i).points) * (A.embed i).range
  · obtain ⟨k, hk, _, ⟨z, rfl⟩, rfl⟩ := Set.mem_mul.mp hx
    rw [A.unit_value hf i z hk, show awayUnit (A.K i) (A.embed i).range
        (imageCharacter h hu i) (k * A.embed i z) =
          (imageCharacter h hu i ((A.embed i).rangeRestrict z) : ℂ)⁻¹ from
      awayUnit_mul (imageCharacter_unramified h hu i) hk ((A.embed i).rangeRestrict z),
      imageCharacter_apply, Units.val_inv_eq_inv_val]
  · rw [awayUnit_eq_zero hx]
    by_contra hne
    obtain ⟨z, hz⟩ := (hf i).2 x hne
    apply hx
    refine Set.mem_mul.mpr ⟨_, hz, _, ⟨z⁻¹, rfl⟩, ?_⟩
    rw [map_inv, (A.central i z x).eq, mul_inv_cancel_right]

theorem local_unitary {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} (hζ : ζ.IsUnitary) (v : Place F) (z : Z.LocalPoints v) :
    ‖(ζ.localCharacter v z : ℂ)‖ = 1 := by
  let _ : AlgebraicGeometry.IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  exact hζ (AdelicGroupPoints.ofPlaceContinuous F Z.Z.toGrp v (Z.toPlacePoints v z))

variable {α : Type*} [Fintype α] (B : PlaceTests F) (p : α → FinitePlace F)
  (hp : ∀ a, B.Good (p a)) (hχ : ∀ a z, ‖((B (.inr (p a))).χ z : ℂ)‖ = 1)
  (j : ∀ a, (B (.inr (p a))).I)

/-- Simultaneous evaluation of the factors inserted by a finite enlargement. -/
theorem eval_units (x : ∀ a, ((B (.inr (p a))).C (j a)).points) :
    (∏ a, (B (.inr (p a))).eval (j a) (x a) (B.unit (some (p a)))) =
      awayUnit (Subgroup.pi Set.univ fun a => (B (.inr (p a))).K (j a))
        (Subgroup.pi Set.univ fun a => ((B (.inr (p a))).embed (j a)).range)
        (piCharacter fun a => imageCharacter (hp a).unramified (hχ a) (j a)) x := by
  rw [awayUnit_pi (fun a => imageCharacter_unramified (hp a).unramified (hχ a) (j a))]
  exact Finset.prod_congr rfl fun a _ =>
    eval_eq_awayUnit (hp a).unramified (hχ a) (j a) (B.unit_spec (hp a)) (x a)

end Langlands.Stabilization.Ordinary.TransferUnits
