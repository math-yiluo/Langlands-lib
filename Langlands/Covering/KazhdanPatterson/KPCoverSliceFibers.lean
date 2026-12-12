import Langlands.Covering.KazhdanPatterson.KPCentralizerUnits
import Langlands.HarmonicAnalysis.UnitConjugation.GroupSlicePrincipalDescent

/-! # The fibers of conjugation of a lifted semisimple slice -/

namespace Langlands.KazhdanPatterson

open Function Set Filter _root_.Topology
open BaseChange HarmonicAnalysis.UnitConjugation
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F A R : Type*} [Field F] [Ring R] [Algebra F R] [CommGroup A]
  [TopologicalSpace R] [IsTopologicalRing R]
  (σ : CentralTwoCocycle Rˣ A) (s : σ.Extension)

local notation "g" => projection σ s
local notation "S" => adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s))
local notation "H" => Subgroup.centralizer (Singleton.singleton s)
local notation "i" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (Subalgebra.val S)))

/-- Multiply the lift of the slice at the identity by the chosen lift of its center. -/
def kpTranslatedSlice {E Y : Type*} [Group E] (s : E) (ℓ : Y → E) (x : Y) : E :=
  s * ℓ x

local instance fixed_isTopologicalRing : IsTopologicalRing S :=
  inferInstanceAs (IsTopologicalRing (S).toSubring)

variable {U : Set (adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s)))}
  (ℓ : U → σ.Extension)

local notation "m" => kpTranslatedSlice s ℓ
local notation "C" => groupSliceConjugation (kpTranslatedSlice s ℓ)

variable (hInv : ∀ u : (adjointFixedAlgebra
  (unitConjugationAlgEquiv (F := F) (projection σ s)))ˣ, ∀ x ∈ U,
    conjugationHomeomorph u x ∈ U)

local notation "β" => conjugationHomeomorphOn U hInv

private theorem kp_liftedSlice_transporter
    (hπ : ∀ x, (projection σ (ℓ x) : R) = 1 + x.val.val)
    (hℓ : ∀ (u : Sˣ) (a : σ.Extension), projection σ a = i u →
      ∀ x, ℓ (β u x) = a * ℓ x * a⁻¹)
    (hTransport : ∀ x y : U, ∀ r : R,
      r * ((g : R) * (1 + x.val.val)) = ((g : R) * (1 + y.val.val)) * r → r ∈ S)
    {x y : U} {t : σ.Extension}
    (he : projection σ (t * m y * t⁻¹) = projection σ (m x)) :
    ∃ u : Sˣ, projection σ t = i u ∧ β u y = x := by
  let v := projection σ t
  have he' : v * (g * projection σ (ℓ y)) * v⁻¹ = g * projection σ (ℓ x) := by
    simpa only [kpTranslatedSlice, map_mul, map_inv] using he
  have hv : (v : R) ∈ S := hTransport y x v.val (by
    simpa only [Units.val_mul, hπ] using congrArg Units.val (mul_inv_eq_iff_eq_mul.mp he'))
  have hv' : g * v * g⁻¹ = v := Units.ext (by exact hv)
  have hcomm : Commute g v := mul_inv_eq_iff_eq_mul.mp hv'
  have hvInv : ((v⁻¹ : Rˣ) : R) ∈ S := by
    have hc : g * v⁻¹ * g⁻¹ = v⁻¹ := by rw [hcomm.inv_right.eq, mul_inv_cancel_right]
    exact congrArg Units.val hc
  let u : Sˣ :=
    { val := ⟨v.val, hv⟩
      inv := ⟨(v⁻¹ : Rˣ).val, hvInv⟩
      val_inv := Subtype.ext v.val_inv
      inv_val := Subtype.ext v.inv_val }
  have hu : projection σ t = i u := Units.ext rfl
  refine ⟨u, hu, Subtype.ext (Subtype.ext (add_left_cancel (a := (1 : R)) ?_))⟩
  rw [← hπ, ← hπ, hℓ u t hu, map_mul, map_mul, map_inv]
  apply congrArg Units.val
  change v * projection σ (ℓ y) * v⁻¹ = projection σ (ℓ x)
  apply mul_left_cancel (a := g)
  calc
    _ = (g * v) * projection σ (ℓ y) * v⁻¹ := by simp only [mul_assoc]
    _ = v * (g * projection σ (ℓ y)) * v⁻¹ := by
      rw [hcomm.eq]
      simp only [mul_assoc]
    _ = _ := he'

/-- Two points in the lifted conjugation map have the same value exactly when
they differ by the diagonal action of the centralizer of the chosen lift. -/
theorem kpTranslatedSlice_fibers
    (hπ : ∀ x, (projection σ (ℓ x) : R) = 1 + x.val.val)
    (hℓ : ∀ (u : Sˣ) (a : σ.Extension), projection σ a = i u →
      ∀ x, ℓ (β u x) = a * ℓ x * a⁻¹)
    (hTransport : ∀ x y : U, ∀ r : R,
      r * ((g : R) * (1 + x.val.val)) = ((g : R) * (1 + y.val.val)) * r → r ∈ S)
    (a b : σ.Extension × U) :
    C a = C b ↔
      ∃ h : H, b = (a.1 * h.val, β (kpCentralizerUnits (F := F) σ s h)⁻¹ a.2) := by
  rcases a with ⟨a, x⟩
  rcases b with ⟨b, y⟩
  constructor
  · intro he
    let t := a⁻¹ * b
    have ht : t * m y * t⁻¹ = m x := by
      have he' := congrArg (fun z => a⁻¹ * z * a) he
      change a⁻¹ * (a * m x * a⁻¹) * a = a⁻¹ * (b * m y * b⁻¹) * a at he'
      dsimp only [t]
      group at he' ⊢
      exact he'.symm
    obtain ⟨u, hu, hxy⟩ := kp_liftedSlice_transporter σ s ℓ hInv hπ hℓ hTransport
      (congrArg (projection σ) ht)
    have hcent : t * s * t⁻¹ = s := by
      apply mul_right_cancel (b := ℓ x)
      calc
        _ = t * (s * ℓ y) * t⁻¹ := by
          rw [← hxy, hℓ u t hu]
          group
        _ = _ := ht
    let h : H := ⟨t, Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hcent)⟩
    have hp : kpCentralizerUnits (F := F) σ s h = u :=
      Units.map_injective (f := (S).val.toMonoidHom) Subtype.val_injective
        ((unitsMap_kpCentralizerUnits (F := F) σ s h).trans hu)
    refine ⟨h, Prod.ext ?_ ?_⟩
    · change b = a * (a⁻¹ * b)
      rw [mul_inv_cancel_left]
    · change y = β (kpCentralizerUnits (F := F) σ s h)⁻¹ x
      rw [hp]
      change y = (β u).symm x
      simpa only [Homeomorph.symm_apply_apply] using congrArg (β u).symm hxy
  · rintro ⟨h, he⟩
    have ha := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    let u := kpCentralizerUnits (F := F) σ s h
    have hu : projection σ h.val⁻¹ = i u⁻¹ := by
      rw [map_inv, map_inv, unitsMap_kpCentralizerUnits]
    have hc := Subgroup.mem_centralizer_singleton_iff.mp h.property
    change b = a * h.val at ha
    change y = β u⁻¹ x at hy
    change a * (s * ℓ x) * a⁻¹ = b * (s * ℓ y) * b⁻¹
    rw [ha, hy, hℓ u⁻¹ h.val⁻¹ hu]
    calc
      _ = a * (s * h.val) * h.val⁻¹ * ℓ x * a⁻¹ := by group
      _ = a * (h.val * s) * h.val⁻¹ * ℓ x * a⁻¹ := by rw [hc]
      _ = _ := by group

/-- A central kernel translate of the saturation that meets the saturation equals it. -/
theorem kpTranslatedSlice_range_mul_eq_of_meets
    (hπ : ∀ x, (projection σ (ℓ x) : R) = 1 + x.val.val)
    (hℓ : ∀ (u : Sˣ) (a : σ.Extension), projection σ a = i u →
      ∀ x, ℓ (β u x) = a * ℓ x * a⁻¹)
    (hTransport : ∀ x y : U, ∀ r : R,
      r * ((g : R) * (1 + x.val.val)) = ((g : R) * (1 + y.val.val)) * r → r ∈ S)
    (d : σ.Extension) (hd : ∀ a : σ.Extension, Commute d a)
    (hdπ : projection σ d = 1) (hmeets : ∃ a b, d * C b = C a) :
    (fun z => d * z) '' range C = range C := by
  obtain ⟨⟨a, x⟩, ⟨b, y⟩, he⟩ := hmeets
  let t := a⁻¹ * b
  have ht : d * (t * m y * t⁻¹) = m x := by
    have he' := congrArg (fun z => a⁻¹ * z * a) he
    change a⁻¹ * (d * (b * m y * b⁻¹)) * a = a⁻¹ * (a * m x * a⁻¹) * a at he'
    rw [← mul_assoc a⁻¹ d, ← (hd a⁻¹).eq] at he'
    dsimp only [t]
    group at he' ⊢
    exact he'
  have htπ : projection σ (t * m y * t⁻¹) = projection σ (m x) := by
    simpa only [map_mul, hdπ, one_mul] using congrArg (projection σ) ht
  obtain ⟨u, hu, hxy⟩ := kp_liftedSlice_transporter σ s ℓ hInv hπ hℓ hTransport htπ
  have hs : d * (t * s * t⁻¹) = s := by
    apply mul_right_cancel (b := ℓ x)
    calc
      _ = d * (t * (s * ℓ y) * t⁻¹) := by
        rw [← hxy, hℓ u t hu]
        group
      _ = _ := ht
  have htrans (z : U) : m (β u z) = d * (t * m z * t⁻¹) := by
    change s * ℓ (β u z) = d * (t * (s * ℓ z) * t⁻¹)
    rw [hℓ u t hu]
    calc
      _ = (d * (t * s * t⁻¹)) * (t * ℓ z * t⁻¹) :=
        congrArg (· * (t * ℓ z * t⁻¹)) hs.symm
      _ = _ := by group
  have htd : t⁻¹ * d * t = d := by rw [← (hd t⁻¹).eq, mul_assoc, inv_mul_cancel, mul_one]
  have hparam (a₀ : σ.Extension) (z : U) :
      d * C (a₀, z) = C (a₀ * t⁻¹, β u z) := by
    change d * (a₀ * m z * a₀⁻¹) = (a₀ * t⁻¹) * m (β u z) * (a₀ * t⁻¹)⁻¹
    rw [htrans]
    calc
      _ = a₀ * (d * m z) * a₀⁻¹ := by simp only [← mul_assoc, (hd a₀).eq]
      _ = a₀ * (t⁻¹ * d * t) * m z * a₀⁻¹ := by
        rw [htd]
        simp only [mul_assoc]
      _ = _ := by group
  ext z
  constructor
  · rintro ⟨_, ⟨⟨a₀, w⟩, rfl⟩, rfl⟩
    exact ⟨_, (hparam a₀ w).symm⟩
  · rintro ⟨⟨a₀, w⟩, rfl⟩
    refine ⟨C (a₀ * t, (β u).symm w), mem_range_self _, ?_⟩
    change d * C (a₀ * t, (β u).symm w) = C (a₀, w)
    rw [hparam, mul_inv_cancel_right, Homeomorph.apply_symm_apply]

end Langlands.KazhdanPatterson
