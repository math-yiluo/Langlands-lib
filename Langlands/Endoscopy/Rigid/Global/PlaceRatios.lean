import Langlands.Endoscopy.Rigid.Global.Admissible
import Langlands.Endoscopy.Rigid.Global.KummerCup

/-! # Geometric coefficients for the finite Tate class

Kaletha, *Global rigid inner forms*, §§3.1–3.2. After inflation to the
absolute group we work with geometric units. Ratios of values give
coordinates on the functions modulo the constant functions.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open Galois GaloisCohomology Filter Topology

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F

/-- The quotient to the finite Galois group of the level. -/
def quotient : Γ →* i.level.Quot := QuotientGroup.mk' _

omit [NumberField F] in
theorem locallyConstant_quotient : IsLocallyConstant i.quotient := by
  have : DiscreteTopology i.level.Quot := QuotientGroup.discreteTopology
    i.level.subgroup.toOpenSubgroup.isOpen
  exact (IsLocallyConstant.iff_continuous _).mpr QuotientGroup.continuous_mk

/-- The places in `S_E`, in coset coordinates. -/
abbrev PlacesAbove := Σ v : ↥i.places, i.Above ι v.val

/-- Left translation on the places over `S`. -/
def shift (q : i.level.Quot) (w : i.PlacesAbove ι) : i.PlacesAbove ι := ⟨w.1, q • w.2⟩

/-- The translate of the chosen lift of a place. -/
def placeAt (q : i.level.Quot) (v : ↥i.places) : i.PlacesAbove ι :=
  ⟨v, q • i.liftPlace ι v.val⟩

variable {ι i}

theorem shift_one (w : i.PlacesAbove ι) : i.shift ι 1 w = w := by simp [shift]

theorem shift_mul (q r : i.level.Quot) (w : i.PlacesAbove ι) :
    i.shift ι (q * r) w = i.shift ι q (i.shift ι r w) := by
  simp only [shift, mul_smul]
  rfl

theorem shift_placeAt (q r : i.level.Quot) (v : ↥i.places) :
    i.shift ι q (i.placeAt ι r v) = i.placeAt ι (q * r) v := by
  simp only [shift, placeAt, mul_smul]
  rfl

variable (ι i)

/-- The matrix of quotients of a function's values. -/
def ratios : (i.PlacesAbove ι → Kˣ) →* (i.PlacesAbove ι → i.PlacesAbove ι → Kˣ) where
  toFun f x y := f x / f y
  map_one' := funext fun _ => funext fun _ => div_eq_one.mpr rfl
  map_mul' f g := funext fun x => funext fun y => (div_mul_div_comm (f x) (f y) (g x) (g y)).symm

/-- Functions on the places above `S`, modulo constants, realized by their ratios. -/
abbrev PlaceRatios := ↥(i.ratios ι).range

namespace PlaceRatios

variable {ι i}

/-- The class of a function. -/
def ofFunction (f : i.PlacesAbove ι → Kˣ) : i.PlaceRatios ι := ⟨i.ratios ι f, f, rfl⟩

theorem ratio (x : i.PlaceRatios ι) (a b c : i.PlacesAbove ι) :
    x.val a b * x.val b c = x.val a c := by
  obtain ⟨x, f, rfl⟩ := x
  exact div_mul_div_cancel _ _ _

theorem pow_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun x : i.PlaceRatios ι => x ^ n) := by
  rintro ⟨x, f, rfl⟩
  have h (a : Kˣ) : ∃ b : Kˣ, b ^ n = a := by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) hn
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact a.ne_zero (by rw [← hb, zero_pow hn.ne'])
    exact ⟨Units.mk0 b hb0, Units.ext (by simpa using hb)⟩
  choose g hg using fun w => h (f w)
  refine ⟨ofFunction g, Subtype.ext ?_⟩
  change (i.ratios ι g) ^ n = i.ratios ι f
  rw [← map_pow, show g ^ n = f from funext hg]

instance (priority := high) action : MulDistribMulAction Γ (i.PlaceRatios ι) where
  smul σ x := ⟨fun a b => σ • x.val (i.shift ι (i.quotient σ)⁻¹ a) (i.shift ι (i.quotient σ)⁻¹ b), by
    obtain ⟨x, f, rfl⟩ := x
    refine ⟨fun w => σ • f (i.shift ι (i.quotient σ)⁻¹ w), funext fun a => funext fun b => ?_⟩
    exact (smul_div' σ (f _) (f _)).symm⟩
  one_smul x := by
    refine Subtype.ext (funext fun a => funext fun b => ?_)
    change (1 : Γ) • x.val (i.shift ι (i.quotient 1)⁻¹ a) (i.shift ι (i.quotient 1)⁻¹ b) = _
    rw [map_one, inv_one, shift_one, shift_one, one_smul]
  mul_smul σ τ x := by
    refine Subtype.ext (funext fun a => funext fun b => ?_)
    change (σ * τ) • x.val (i.shift ι (i.quotient (σ * τ))⁻¹ a)
      (i.shift ι (i.quotient (σ * τ))⁻¹ b) = _
    rw [map_mul, mul_inv_rev, shift_mul, shift_mul, mul_smul]
    rfl
  smul_one σ := Subtype.ext (funext fun a => funext fun b => smul_one σ)
  smul_mul σ x y := Subtype.ext (funext fun a => funext fun b =>
    smul_mul' σ (x.val (i.shift ι (i.quotient σ)⁻¹ a) (i.shift ι (i.quotient σ)⁻¹ b))
      (y.val (i.shift ι (i.quotient σ)⁻¹ a) (i.shift ι (i.quotient σ)⁻¹ b)))

instance (priority := high) : SMul Γ (i.PlaceRatios ι) := action.toMulAction.toSMul

theorem smul_val (σ : Γ) (x : i.PlaceRatios ι) (a b : i.PlacesAbove ι) :
    (σ • x).val a b = σ • x.val (i.shift ι (i.quotient σ)⁻¹ a) (i.shift ι (i.quotient σ)⁻¹ b) := rfl

theorem locallyConstant_smul (x : i.PlaceRatios ι) : IsLocallyConstant fun σ : Γ => (σ • x : i.PlaceRatios ι) := by
  have hu (z : Kˣ) : IsLocallyConstant fun σ : Γ => σ • z :=
    (isLocallyConstant_apply (unitsModule F K) (Additive.ofMul z)).comp Additive.toMul
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have hh : ∀ᶠ τ in 𝓝 σ, ∀ a b, τ • x.val a b = σ • x.val a b :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => (hu _).eventually_eq σ
  filter_upwards [i.locallyConstant_quotient.eventually_eq σ, hh] with τ h₁ h₂
  refine Subtype.ext (funext fun a => funext fun b => ?_)
  rw [smul_val, smul_val, h₁, h₂]

end PlaceRatios

end Langlands.Endoscopy.Rigid.Global.Index
