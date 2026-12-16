import Langlands.Shimura.PEL.HarrisKottwitzChangeRelative
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFormCentralizer
import Langlands.Shimura.Unitary.ExchangeInvolution

/-! # Detecting Gram relations from two frame equations -/

noncomputable section

open NumberField Langlands.CentralSimple Langlands.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzGlobal
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private regularExtendedUnits_commute from
  Langlands.Shimura.PEL.HarrisKottwitzRegularStableFibre

namespace VirtualForms

open private lift_commuting_unit from Langlands.Shimura.PEL.HarrisKottwitzVirtualFormCentralizer

variable {A R F : Type} [Ring A] [Algebra ℚ A] [CommRing R] [Algebra ℚ R]
    [CommRing F] [Algebra ℚ F]
local notation "V" => R ⊗[ℚ] A
local notation "extR" => extendUnit (F := ℚ) R

/-- Right multiplication by `u` conjugates the two actions and identifies
forms after applying `f` to their coefficients and rescaling by `s`. -/
def FrameEquation (B H : LinearMap.BilinForm R V) (δ : V) (g : Aˣ) (f : R →ₐ[ℚ] F)
    (u : (V)ˣ) (s : Rˣ) (b : Aˣ) : Prop :=
  δ * u.val = u.val * (extR g).val ∧
  ∀ x y, f (s.val * B (x * u.val) (y * u.val * (extR b).val)) = f (H x y)

private theorem detect [FiniteDimensional ℚ A] (B : LinearMap.BilinForm R V) [B.IsPerfPair]
    (f : R →ₐ[ℚ] F) {y z : V} (h : ∀ x, f (B x y) = f (B x z)) :
    changeCoefficients f y = changeCoefficients f z := by
  let b := Module.finBasis ℚ A
  have hr (u : V) (i : Fin (Module.finrank ℚ A)) :
      (b.baseChange F).repr (changeCoefficients f u) i = f ((b.baseChange R).repr u i) := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    | tmul r a =>
      simp only [changeCoefficients_tmul, Module.Basis.baseChange_repr_tmul]
      exact ((f.toLinearMap).map_smul _ r).symm
  apply (b.baseChange F).repr.injective
  ext i
  rw [hr, hr]
  obtain ⟨x, hx⟩ := (LinearMap.IsPerfPair.bijective_left B).2 ((b.baseChange R).coord i)
  have hh := h x
  rw [hx] at hh
  exact hh

private theorem transfer {τ : AlgebraInvolution ℚ A} {γ : τ.similitudes} (f : R →ₐ[ℚ] F)
    {b c : Aˣ} {z : (V)ˣ} {s : Rˣ} (hz : Commute z (extR (τ.underlyingUnit γ)))
    (he : changeCoefficients f (extR c).val = changeCoefficients f
      (scalarUnits s * (extR b * (τ.baseChange R).leftGram z)).val) :
    GramRelatedAt τ γ F b c := by
  let j := Units.map (changeCoefficients (A := A) f).toMonoidHom
  have hj (a : Aˣ) : j (extR a) = extendUnit (F := ℚ) F a := by
    apply Units.ext
    change changeCoefficients f ((1 : R) ⊗ₜ[ℚ] a.val) = _
    rw [changeCoefficients_tmul, _root_.map_one]
    rfl
  have hs : j (scalarUnits s) = scalarUnits (Units.map f.toMonoidHom s) :=
    Units.ext (changeCoefficients_scalar f s.val)
  have hu : j ((τ.baseChange R).units z) = (τ.baseChange F).units (j z) :=
    Units.ext (changeCoefficients_involution τ f z.val)
  refine ⟨Units.map f.toMonoidHom s, j z, ?_, ?_⟩
  · change Commute (j z) (extendUnit (F := ℚ) F (τ.underlyingUnit γ))
    rw [← hj]
    exact hz.map j
  · have he' : j (extR c) = j (scalarUnits s * (extR b * (τ.baseChange R).leftGram z)) := Units.ext he
    rw [leftGram, _root_.map_mul, _root_.map_mul, _root_.map_mul, hs, hu, hj, hj] at he'
    exact he'

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {γ : D.rationalInvolution.similitudes}

local notation "σ" => D.rationalInvolution
local notation "g" => (σ).underlyingUnit γ
local notation "S" => D.similitudeSubfield γ

omit [IsScalarTower E K A] in
/-- A local Gram relation to a fixed unit forces the original rational unit to be fixed. -/
theorem fixed_of_gram [Nontrivial F] (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    {b c : Aˣ} (hc : Commute c g) (hs : (σ).units c = c)
    (hr : GramRelatedAt (σ) γ F b c) : (σ).units b = b := by
  let τ := (σ).baseChange F
  let i := Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] F ⊗[ℚ] A).toMonoidHom
  have hi : Function.Injective i := Units.map_injective
    (Algebra.TensorProduct.includeRight_injective (algebraMap ℚ F).injective)
  have hu (a : Aˣ) : τ.units (i a) = i ((σ).units a) :=
    Units.ext (baseChange_tmul (σ) F 1 a.val)
  have hcomm := regularExtendedUnits_commute D hD hreg F
  obtain ⟨q, z, hz, he⟩ := GramRelated.symm hcomm hr
  have hcz : Commute (i c) (τ.leftGram z) := hcomm _ _ (hc.map i)
    (hz.mul_left (GramRelated.adjoint_commute hz))
  apply hi
  change i b = scalarUnits q * (i c * τ.leftGram z) at he
  rw [← hu, he, units_mul, units_mul, units_leftGram, units_scalarUnits, hu, hs,
    ← hcz.eq, (scalarUnits_commute _ _).eq]

variable [IsScalarTower ℚ K A]

omit [IsScalarTower E K A] in
private theorem right_adjoint (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (B : LinearMap.BilinForm R V) (hr : ∀ a : S, ∀ x y,
      B (x * (1 ⊗ₜ[ℚ] (a : A))) y = B x (y * (1 ⊗ₜ[ℚ] (σ) (a : A))))
    {z : (V)ˣ} (hz : Commute z (extR g)) (x y : V) :
    B (x * z.val) y = B x (y * ((σ).baseChange R z.val)) := by
  obtain ⟨_, w, hw⟩ := lift_commuting_unit D γ hD R hreg z (congrArg Units.val hz.eq)
  rw [← hw]
  generalize w.val = u
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, mul_add, LinearMap.add_apply, ha, hb]
  | tmul r a =>
    rw [show r ⊗ₜ[ℚ] a = r • ((1 : R) ⊗ₜ[ℚ] a) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, inclusion_tmul, baseChange_tmul, hr]

omit [IsScalarTower E K A] in
/-- Two frames for the same entry determine the same class of the form
coefficient modulo scalars and norms at the chosen evaluation. -/
theorem FrameEquation.gramRelatedAt [FiniteDimensional ℚ A]
    (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    {B H : LinearMap.BilinForm R V} [B.IsPerfPair] {δ : V} {f : R →ₐ[ℚ] F}
    {u v : (V)ˣ} {s t : Rˣ} {b c : Aˣ}
    (hu : FrameEquation B H δ g f u s b) (hv : FrameEquation B H δ g f v t c)
    (hb : Commute b g) (hr : ∀ a : S, ∀ x y,
      B (x * (1 ⊗ₜ[ℚ] (a : A))) y = B x (y * (1 ⊗ₜ[ℚ] (σ) (a : A)))) :
    GramRelatedAt (σ) γ F b c := by
  let z := v⁻¹ * u
  let τ := (σ).baseChange R
  have hz : Commute z (extR g) := by
    apply Units.ext
    apply v.isUnit.mul_left_cancel
    have vz : v.val * z.val = u.val := congrArg Units.val (mul_inv_cancel_left v u)
    simp only [Units.val_mul, ← mul_assoc, vz, ← hv.1, mul_assoc δ, ← hu.1]
  have hzb : Commute z (extR b) := regularExtendedUnits_commute D hD hreg R _ _ hz
    (hb.map (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] V).toMonoidHom))
  have hform (x : V) :
      f (s.val * B (x * z.val) (z.val * (extR b).val)) = f (t.val * B x (extR c).val) := by
    have he := (hu.2 (x * (↑v⁻¹ : V)) (↑v⁻¹)).trans (hv.2 _ _).symm
    rw [mul_assoc x, mul_assoc x, show (↑v⁻¹ : V) * v.val = 1 from v.inv_val, mul_one, one_mul] at he
    exact he
  apply transfer (z := z) (s := t⁻¹ * s) f hz
  apply detect B f
  intro x
  have h := hform x
  rw [right_adjoint hD hreg B hr hz, show z.val * (extR b).val = (extR b).val * z.val from
    congrArg Units.val hzb.eq, mul_assoc] at h
  change _ = f (B x (algebraMap R (R ⊗[ℚ] A) (↑(t⁻¹ * s) : R) *
    ((extR b).val * (z.val * τ z.val))))
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, Units.val_mul, mul_assoc, _root_.map_mul, h,
    ← _root_.map_mul, ← mul_assoc, show (↑t⁻¹ : R) * t.val = 1 from t.inv_val, one_mul]

end VirtualForms
end Langlands.Shimura.PEL.KottwitzPointCount
