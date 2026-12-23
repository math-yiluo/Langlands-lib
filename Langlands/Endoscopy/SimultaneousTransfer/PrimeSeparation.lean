import Langlands.Endoscopy.SimultaneousTransfer.OrbitSeparation
import Langlands.Endoscopy.SimultaneousTransfer.TorusPowers
import Langlands.Endoscopy.SimultaneousTransfer.TorusNorm

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme LocalDuality StableRepresentatives
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {p : Regular Z.X.α}

local notation "K" => AlgebraicClosure F
local notation "m" => Z.X.D.model p
local notation "H" => TorusH1 F K (RegularModel.full (m))
local notation "power" => (fun e : Z.X.G ≅ Z.X.G => e ≪≫ Z.X.α)

namespace RowSet
variable (U : Z.RowSet p) (E : (Z.X.D.model p).EnclosingTorus)

/-- Nontrivial torus conjugates to test for the primes dividing `n`. -/
def primePoints (n : ℕ) : Set (Regular Z.X.α) :=
  {q | (¬ ∃ g, (rationalTwist Z.X.α).conj g p.val = q.val) ∧
    ∃ l : ℕ, l.Prime ∧ l ∣ n ∧ q.val ∈ E.powerOrbit l}

/-- On the indicated rational points, an available shift must change the relative factor. -/
def PrimeSeparation (n : ℕ) : Prop :=
  ∀ q ∈ primePoints E n, ∃ ψ : H →* ℂˣ, ∀ b ∈ U.rows, ∃ r ∈ U.rows,
    r.ByCharacter b ψ ∧ r.relativeFactor q ≠ b.relativeFactor q

variable {U E} {n : ℕ}

theorem OrbitSeparation.prime (h : U.OrbitSeparation E) (n : ℕ) : U.PrimeSeparation E n := by
  rintro q ⟨hne, l, _, _, hq⟩
  exact h q (E.powerOrbit_subset l hq) hne

private theorem PrimeSeparation.detects (h : U.PrimeSeparation E n) {l : ℕ} (hl : l.Prime)
    (hd : l ∣ n) (y : H) (hk : torusH1Map F K E.j y = 1) (hne : y ≠ 1) (hy : y ^ l = 1) :
    ∃ ψ, U.Allows ψ ∧ ψ y ≠ 1 := by
  obtain ⟨⟨w, hw⟩, hw', q, hq, ha⟩ := E.exists_mem y hk
  change w = y at hw'
  subst w
  have hr := ha
  obtain ⟨x, _, hx, _⟩ := ha
  obtain ⟨b, hb⟩ := U.nonempty
  have hm := b.geometric_mem ((geometricConjugate_iff Z.X.α p.val q).mpr ⟨x, hx⟩)
  let t : Regular Z.X.α := ⟨q, hm.2.1⟩
  have ht : t ∈ primePoints E n :=
    ⟨mt hr.iff_neutral.mpr hne, l, hl, hd, E.mem_powerOrbit hr hq hy⟩
  obtain ⟨ψ, hψ⟩ := h t ht
  refine ⟨ψ, fun b' hb' => ?_, ?_⟩
  · obtain ⟨r, hr', hshift, _⟩ := hψ b' hb'
    exact ⟨r, hr', hshift⟩
  · obtain ⟨r, _, hshift, hchange⟩ := hψ b hb
    exact (hshift t hm ⟨y, hw⟩ hr).relative_ne_iff.mp hchange

theorem PrimeSeparation.kernel (h : U.PrimeSeparation E n)
    (hn : GeometricallyInner ((power)^[n] (Iso.refl _))) : U.KernelSeparation E := by
  intro a hk ha
  have han := E.kernel_pow_of_innerPower Z.X.D.reductive Z.X.D.finiteOrder hn hk
  have := (m).finite_full
  obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp ha)
  let k := orderOf a / l
  have he : orderOf (a^k) = l :=
    orderOf_pow_orderOf_div (isOfFinOrder_of_finite a).orderOf_pos.ne' hd
  have hne : a^k ≠ 1 := fun h1 => hl.ne_one (he.symm.trans (orderOf_eq_one_iff.mpr h1))
  have hy : (a^k)^l = 1 := by rw [← he, pow_orderOf_eq_one]
  have hk' : torusH1Map F K E.j (a^k) = 1 := by rw [map_pow, hk, one_pow]
  obtain ⟨ψ, hψ, hx⟩ := h.detects hl (hd.trans (orderOf_dvd_of_pow_eq_one han)) (a^k) hk' hne hy
  exact ⟨ψ, hψ, fun h1 => hx (by rw [map_pow, h1, one_pow])⟩

theorem kernelSeparation_iff_prime (U : Z.RowSet p) (E : (Z.X.D.model p).EnclosingTorus)
    (hn : GeometricallyInner ((power)^[n] (Iso.refl _))) :
    U.KernelSeparation E ↔ U.PrimeSeparation E n :=
  ⟨fun h => ((U.kernelSeparation_iff E).mp h).prime n, fun h => h.kernel hn⟩

theorem TorusShifts.inner (h : U.TorusShifts E) (hi : GeometricallyInner Z.X.α) :
    U.Separates := by
  refine h.separates_iff.mpr fun a hk ha => ?_
  exact (ha (E.injective_of_inner Z.X.D.reductive hi (hk.trans (map_one _).symm))).elim

end RowSet

variable {n : ℕ}

theorem fullVariation_iff_prime (E : (Z.X.D.model p).EnclosingTorus)
    (hn : GeometricallyInner ((power)^[n] (Iso.refl _))) :
    Z.FullVariation p ↔ ∃ U : Z.RowSet p, U.TorusShifts E ∧ U.PrimeSeparation E n := by
  rw [fullVariation_iff_orbit E]
  apply exists_congr
  intro U
  rw [← U.kernelSeparation_iff E, U.kernelSeparation_iff_prime E hn]

theorem fullVariation_iff_inner (E : (Z.X.D.model p).EnclosingTorus)
    (hi : GeometricallyInner Z.X.α) : Z.FullVariation p ↔ ∃ U : Z.RowSet p, U.TorusShifts E := by
  rw [fullVariation_iff]
  exact exists_congr fun _ => ⟨fun h => h.torusShifts E, fun h => h.inner hi⟩

theorem characters_of_prime (hn : GeometricallyInner ((power)^[n] (Iso.refl _)))
    (h : ∀ p ∈ Z.essential, ∃ (E : (Z.X.D.model p).EnclosingTorus)
      (U : Z.RowSet p), U.TorusShifts E ∧ U.PrimeSeparation E n) :
    ∀ p ∈ Z.essential, ∃ B : Z.CharacterRows.{u,w,w}, p.val ∈ Z.fiber (B.row 0) := by
  intro p hp
  obtain ⟨E, hE⟩ := h p hp
  exact ((fullVariation_iff_prime E hn).mpr hE).characters

theorem characters_of_inner (hi : GeometricallyInner Z.X.α)
    (h : ∀ p ∈ Z.essential, ∃ (E : (Z.X.D.model p).EnclosingTorus)
      (U : Z.RowSet p), U.TorusShifts E) :
    ∀ p ∈ Z.essential, ∃ B : Z.CharacterRows.{u,w,w}, p.val ∈ Z.fiber (B.row 0) := by
  intro p hp
  obtain ⟨E, hE⟩ := h p hp
  exact ((fullVariation_iff_inner E hi).mpr hE).characters

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
