import Langlands.Covering.GenuineBorelIntertwiningTorusLaw
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction

/-! # The rational power-center inducing character -/

noncomputable section

universe u w

open Filter NumberField Topology
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)
open Langlands.GroupScheme.GeneralLinear
open Langlands.NormalizedTwoCocycle.Extension (projection)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "H" => kpRationalPowerCenterSubgroup D c σ
local notation "γ" => σ.comp (diagonalMatrixUnits K)

private theorem mem_kpRationalPowerCenterSubgroup_of_diagonal (t : Fin r → Kˣ) :
    γ t ∈ H :=
  Subgroup.mem_sup_left ⟨t, rfl⟩

private theorem mem_kpRationalPowerCenterSubgroup_of_powerCenter (m : M) : (m : E) ∈ H :=
  Subgroup.mem_sup_right m.property

private theorem kpRationalPowerCenter_commute
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    {x y : E} (hx : x ∈ H) (hy : y ∈ H) : Commute x y := by
  have hx' : x ∈ kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) := by rwa [hmax]
  exact (Subgroup.mem_centralizer_iff.mp hx'.2 y hy).symm

private theorem kpRationalPowerCenter_factor
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    (x : H) : ∃ (t : Fin r → Kˣ) (m : M), (x : E) = γ t * m := by
  have hx := x.property
  change (x : E) ∈ (γ).range ⊔ M at hx
  rw [Subgroup.sup_eq_closure] at hx
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨t, rfl⟩ | hm
    · exact ⟨t, 1, by simp⟩
    · exact ⟨1, ⟨y, hm⟩, by simp⟩
  · exact ⟨1, 1, by simp⟩
  · rintro _ _ _ _ ⟨t, m, rfl⟩ ⟨u, z, rfl⟩
    refine ⟨t * u, m * z, ?_⟩
    have h := kpRationalPowerCenter_commute D c σ hmax
      (mem_kpRationalPowerCenterSubgroup_of_powerCenter D c σ m)
      (mem_kpRationalPowerCenterSubgroup_of_diagonal D c σ u)
    rw [map_mul, Subgroup.coe_mul]
    calc
      (γ t * m) * (γ u * z) = γ t * ((m : E) * γ u) * z := by group
      _ = (γ t * γ u) * ((m : E) * z) := by rw [h.eq]; group
  · rintro _ _ ⟨t, m, rfl⟩
    refine ⟨t⁻¹, m⁻¹, ?_⟩
    rw [mul_inv_rev, ← map_inv, ← Subgroup.coe_inv]
    exact (kpRationalPowerCenter_commute D c σ hmax
      (mem_kpRationalPowerCenterSubgroup_of_powerCenter D c σ m⁻¹)
      (mem_kpRationalPowerCenterSubgroup_of_diagonal D c σ t⁻¹)).eq

/-- In the maximal abelian rational power-center subgroup, a character of the
power-center preimage trivial on the rational diagonal intersection extends by the
trivial character on the rational diagonal factor. -/
theorem exists_kpRationalExtension_of_selfCentralizing
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    (ω : M →* ℂˣ)
    (hω : ∀ (t : Fin r → Kˣ) (m : M), (m : E) = γ t → ω m = 1) :
    ∃ χ : H →* ℂˣ, IsKPRationalExtension D c σ ω χ := by
  classical
  choose t m hm using kpRationalPowerCenter_factor D c σ hmax
  have hval (x : H) (u : Fin r → Kˣ) (z : M) (hx : (x : E) = γ u * z) :
      ω (m x) = ω z := by
    have hz : ((m x * z⁻¹ : M) : E) = γ ((t x)⁻¹ * u) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      calc
        (m x : E) * (z : E)⁻¹ = (γ (t x))⁻¹ * (γ (t x) * m x) * (z : E)⁻¹ := by group
        _ = (γ (t x))⁻¹ * γ u := by rw [← hm x, hx]; group
    exact eq_of_mul_inv_eq_one (by simpa only [map_mul, map_inv] using hω _ _ hz)
  let χ : H →* ℂˣ :=
    { toFun := fun x => ω (m x)
      map_one' := by simpa only [map_one] using hval 1 1 1 (by simp)
      map_mul' := fun x y => by
        rw [← map_mul ω]
        apply hval (x * y) (t x * t y) (m x * m y)
        have h := kpRationalPowerCenter_commute D c σ hmax
          (mem_kpRationalPowerCenterSubgroup_of_powerCenter D c σ (m x))
          (mem_kpRationalPowerCenterSubgroup_of_diagonal D c σ (t y))
        rw [Subgroup.coe_mul, hm x, hm y, map_mul, Subgroup.coe_mul]
        calc
          (γ (t x) * m x) * (γ (t y) * m y) =
              γ (t x) * ((m x : E) * γ (t y)) * m y := by group
          _ = (γ (t x) * γ (t y)) * ((m x : E) * m y) := by rw [h.eq]; group }
  refine ⟨χ, fun z => hval _ 1 z (by simp), fun u z hz => ?_⟩
  have heq : (z : E) = γ u * (1 : M) := by
    simpa only [MonoidHom.comp_apply, Subgroup.coe_one, mul_one] using hz
  exact (hval z u 1 heq).trans (map_one ω)

private theorem kpRationalPowerCenterSubgroup_le_borelPreimage
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) :
    H ≤ borelPreimage p :=
  (kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ).trans
    (kpAdelicTorusPreimage_le_borelPreimage D)

/-- The Borel half modulus restricted to the rational power-center subgroup. -/
def kpRationalPowerCenterHalfModulus (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) :
    H →* ℂˣ :=
  (borelHalfModulus p).comp (Subgroup.inclusion (kpRationalPowerCenterSubgroup_le_borelPreimage D c σ hσ))

private theorem kpRationalPowerCenterHalfModulus_diagonal
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) (t : Fin r → Kˣ) :
    kpRationalPowerCenterHalfModulus D c σ hσ
      ⟨γ t, mem_kpRationalPowerCenterSubgroup_of_diagonal D c σ t⟩ = 1 := by
  let q : borelPreimage p :=
    Subgroup.inclusion (kpRationalPowerCenterSubgroup_le_borelPreimage D c σ hσ)
      ⟨γ t, mem_kpRationalPowerCenterSubgroup_of_diagonal D c σ t⟩
  have hq : p q = diagonalMatrixUnits (Adeles K) (fun i => diagonalUnits K (t i)) := by
    change p (σ (diagonalMatrixUnits K t)) = _
    rw [hσ]
    exact adelicGL_rational_diagonalMatrixUnits K r t
  apply Units.ext
  change (borelHalfModulus p q : ℂ) = 1
  rw [borelHalfModulus_of_map_eq_diagonal q.property hq]
  simp [IdeleAbsoluteValue.full_diagonalUnits]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : A, a ^ n = 1)

include hOpen hπ in
private theorem continuous_kpRationalPowerCenterHalfModulus
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) :
    letI := D.adelicTopology
    Continuous (kpRationalPowerCenterHalfModulus D c σ hσ) := by
  let := D.adelicTopology
  exact (parabolicHalfCharacter K (BlockShape.singletons r)).continuous.comp
    (((kpNumberFieldAdelicProjection_continuous D hOpen hπ).comp continuous_subtype_val).subtype_mk _)

set_option maxHeartbeats 1300000 in
/-- The torus covariance of a KP section for a character extended to the rational
power-center subgroup. -/
theorem kpRationalPowerCenter_covariance
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    {ω : M →* ℂˣ} {χ : H →* ℂˣ} (hχ : IsKPRationalExtension D c σ ω χ)
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (x : H) (g : E) :
    f (x * g) = (χ x : ℂ) * (kpRationalPowerCenterHalfModulus D c σ hσ x : ℂ) * f g := by
  let := D.adelicTopology
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ
  have hM := (mem_borelInducedFunctions p U _ _ ω f).mp (Submodule.mem_inf.mp hf).1
  have hrat := (mem_rationalTorusInvariantFunctions σ f).mp (Submodule.mem_inf.mp hf).2
  obtain ⟨t, m, hm⟩ := kpRationalPowerCenter_factor D c σ hmax x
  let a : H := ⟨γ t, mem_kpRationalPowerCenterSubgroup_of_diagonal D c σ t⟩
  let b : H := ⟨m, mem_kpRationalPowerCenterSubgroup_of_powerCenter D c σ m⟩
  have hx : x = a * b := Subtype.ext hm
  have hχa : χ a = 1 := hχ.2 t a rfl
  have hχb : χ b = ω m := hχ.1 m
  have hδa : kpRationalPowerCenterHalfModulus D c σ hσ a = 1 :=
    kpRationalPowerCenterHalfModulus_diagonal D c σ hσ t
  rw [hx, map_mul, map_mul, hχa, hχb, hδa, one_mul, one_mul]
  change f ((σ (diagonalMatrixUnits K t) * (m : E)) * g) = _
  rw [mul_assoc, hrat t]
  exact hM.2.2.2.1 m g

set_option maxHeartbeats 1400000 in
/-- The extended character is continuous if its section space has a nonzero section. -/
theorem continuous_kpRationalExtension_of_section
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    {ω : M →* ℂˣ} {χ : H →* ℂˣ} (hχ : IsKPRationalExtension D c σ ω χ)
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    {g : E} (hg : f g ≠ 0) :
    letI := D.adelicTopology
    Continuous χ := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let δ := kpRationalPowerCenterHalfModulus D c σ hσ
  have hc : Continuous f := hf.1.1
  have hden (x : H) : (δ x : ℂ) * f g ≠ 0 := mul_ne_zero (Units.ne_zero (δ x)) hg
  have hval (x : H) : (χ x : ℂ) = f (x * g) / ((δ x : ℂ) * f g) := by
    apply (eq_div_iff (hden x)).mpr
    rw [kpRationalPowerCenter_covariance D c σ hOpen hπ hpowers hσ hmax hχ hf, mul_assoc]
  apply Continuous.of_coeHom_comp
  change Continuous (fun x : H => (χ x : ℂ))
  simp_rw [hval]
  exact (hc.comp (continuous_subtype_val.mul continuous_const)).div
    ((Units.continuous_val.comp (continuous_kpRationalPowerCenterHalfModulus D c σ hOpen hπ hσ)).mul
      continuous_const) hden

end Langlands.KazhdanPatterson
