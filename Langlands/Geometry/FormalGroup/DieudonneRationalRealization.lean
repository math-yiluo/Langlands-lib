import Langlands.Geometry.FormalGroup.DieudonneIsocrystal
import Langlands.Geometry.FormalGroup.DieudonneStatement
import Langlands.Geometry.FormalGroup.PDivisibleRationalHom

/-! # Rational morphisms for a contravariant Dieudonné realization -/

noncomputable section

universe u

open CategoryTheory
open scoped Isocrystal Padic TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.DieudonneModule

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]

local notation "W" => WittVector p k
local notation "WFrac" => FractionRing (WittVector p k)

/-- The integral p-adic scalars included in the fraction field of the Witt vectors. -/
def padicIntToWittFraction : ℤ_[p] →+* WFrac :=
  (algebraMap W WFrac).comp (padicToWitt p k)

private theorem padicIntToWittFraction_injective :
    Function.Injective (padicIntToWittFraction p k) := by
  have h : Function.LeftInverse (WittVector.toPadicInt p) (WittVector.fromPadicInt p) :=
    WittVector.toPadicInt_comp_fromPadicInt_ext p
  exact (IsFractionRing.injective W WFrac).comp
    ((WittVector.map_injective _ (ZMod.castHom_injective (R := k))).comp
      h.injective)

/-- The canonical embedding of p-adic scalars into the fraction field of the Witt vectors. -/
def padicToWittFraction : ℚ_[p] →+* WFrac :=
  IsFractionRing.lift (padicIntToWittFraction_injective p k)

@[simp]
theorem padicToWittFraction_algebraMap (a : ℤ_[p]) :
    padicToWittFraction p k (algebraMap ℤ_[p] ℚ_[p] a) = padicIntToWittFraction p k a :=
  IsFractionRing.lift_algebraMap (padicIntToWittFraction_injective p k) a

variable [PerfectRing k p]

/-- Witt Frobenius fixes the rational p-adic scalars. -/
@[simp]
theorem frobenius_padicToWittFraction (a : ℚ_[p]) :
    WittVector.FractionRing.frobenius p k (padicToWittFraction p k a) =
      padicToWittFraction p k a := by
  have h : (WittVector.FractionRing.frobenius p k).toRingHom.comp (padicToWittFraction p k) =
      padicToWittFraction p k := by
    apply IsFractionRing.ringHom_ext (A := ℤ_[p])
    intro b
    simp only [RingHom.comp_apply, padicToWittFraction_algebraMap, padicIntToWittFraction]
    change (IsFractionRing.ringEquivOfRingEquiv (WittVector.frobeniusEquiv p k))
        (algebraMap W WFrac (padicToWitt p k b)) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    congr 1
    apply WittVector.ext
    intro i
    change (WittVector.frobenius (padicToWitt p k b)).coeff i = _
    rw [WittVector.coeff_frobenius_charP]
    simp only [padicToWitt, RingHom.comp_apply, WittVector.map_coeff, ← map_pow, ZMod.pow_card]
  exact DFunLike.congr_fun h a

end Langlands.DieudonneModule

namespace Langlands.DieudonneRealization

open DieudonneModule

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  (D : DieudonneRealization p k)

local notation "W" => WittVector p k
local notation "WFrac" => FractionRing (WittVector p k)
local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p
local notation "HomL" G:max H:max => (D.obj H).RationalSpace →ₗ[WFrac] (D.obj G).RationalSpace

private local instance (G H : Tower) : Module ℤ_[p] (HomL G H) :=
  Module.compHom _ (padicIntToWittFraction p k)

private def integralMapLinear (G H : Tower) : (G ⟶ H) →ₗ[ℤ_[p]] HomL G H where
  toFun f := (isocrystalMap (D.mapHom G H f)).toLinearMap
  map_add' f g := by
    have h := congrArg Subtype.val ((D.mapHom G H).map_add f g)
    change (D.mapHom G H (f + g)).val =
      (D.mapHom G H f).val + (D.mapHom G H g).val at h
    change (D.mapHom G H (f + g)).val.baseChange WFrac = _
    rw [h, LinearMap.baseChange_add]
    rfl
  map_smul' a f := by
    have h := congrArg Subtype.val ((D.mapHom G H).map_smul a f)
    change (D.mapHom G H (a • f)).val = padicToWitt p k a • (D.mapHom G H f).val at h
    change (D.mapHom G H (a • f)).val.baseChange WFrac =
      padicIntToWittFraction p k a • (D.mapHom G H f).val.baseChange WFrac
    rw [h, LinearMap.baseChange_smul, ← algebraMap_smul WFrac (padicToWitt p k a)]
    rfl

/-- Rational tower morphisms induce Witt-linear maps with reversed arrows. -/
def rationalMap {G H : Tower} : PDivisibleGroup.RationalHom G H →+ HomL G H :=
  (TensorProduct.lift (LinearMap.mk₂ ℤ_[p]
    (fun a f => padicToWittFraction p k a • D.integralMapLinear G H f)
    (fun a b f => by rw [map_add, add_smul])
    (fun a b f => by
      change padicToWittFraction p k (algebraMap ℤ_[p] ℚ_[p] a * b) •
        D.integralMapLinear G H f =
          padicIntToWittFraction p k a •
            (padicToWittFraction p k b • D.integralMapLinear G H f)
      rw [map_mul, padicToWittFraction_algebraMap, mul_smul])
    (fun a f g => by rw [map_add, smul_add])
    (fun b a f => by
      rw [(D.integralMapLinear G H).map_smul]
      change padicToWittFraction p k a •
        (padicIntToWittFraction p k b • D.integralMapLinear G H f) =
          padicIntToWittFraction p k b •
            (padicToWittFraction p k a • D.integralMapLinear G H f)
      rw [smul_comm]))).toAddMonoidHom

@[simp]
theorem rationalMap_tmul {G H : Tower} (a : ℚ_[p]) (f : G ⟶ H) :
    D.rationalMap (a ⊗ₜ[ℤ_[p]] f) =
      padicToWittFraction p k a • (isocrystalMap (D.mapHom G H f)).toLinearMap :=
  rfl

@[simp]
theorem rationalMap_ofHom {G H : Tower} (f : G ⟶ H) :
    D.rationalMap (PDivisibleGroup.RationalHom.ofHom f) =
      (isocrystalMap (D.mapHom G H f)).toLinearMap := by
  simp

@[simp]
theorem rationalMap_id (G : Tower) :
    D.rationalMap (PDivisibleGroup.RationalHom.id G) = LinearMap.id := by
  rw [PDivisibleGroup.RationalHom.id, rationalMap_ofHom]
  change (D.mapHom G G (𝟙 G)).val.baseChange WFrac = LinearMap.id
  rw [D.map_id, LinearMap.baseChange_id]

theorem rationalMap_comp {G H J : Tower} (f : PDivisibleGroup.RationalHom G H)
    (g : PDivisibleGroup.RationalHom H J) :
    D.rationalMap (PDivisibleGroup.RationalHom.comp f g) =
      (D.rationalMap f).comp (D.rationalMap g) := by
  induction f using TensorProduct.inductionOn with
  | add f f' hf hf' =>
    simp only [PDivisibleGroup.RationalHom.add_comp, map_add, hf, hf', LinearMap.add_comp]
  | tmul a f =>
    induction g using TensorProduct.inductionOn with
    | add g g' hg hg' =>
      simp only [PDivisibleGroup.RationalHom.comp_add, map_add, hg, hg', LinearMap.comp_add]
    | tmul b g =>
      simp only [PDivisibleGroup.RationalHom.comp_tmul, rationalMap_tmul, map_mul,
        LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
      change (padicToWittFraction p k a * padicToWittFraction p k b) •
          (D.mapHom G J (f ≫ g)).val.baseChange WFrac =
        _ • ((D.mapHom G H f).val.baseChange WFrac).comp ((D.mapHom H J g).val.baseChange WFrac)
      rw [D.map_comp, LinearMap.baseChange_comp, mul_comm (padicToWittFraction p k a)]

theorem rationalMap_intertwines {G H : Tower} (f : PDivisibleGroup.RationalHom G H)
    (x : (D.obj H).RationalSpace) :
    (D.obj G).rationalFrobenius (D.rationalMap f x) =
      D.rationalMap f ((D.obj H).rationalFrobenius x) := by
  induction f using TensorProduct.inductionOn with
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | tmul a f =>
    simp only [rationalMap_tmul, LinearMap.smul_apply, LinearMap.map_smulₛₗ]
    change WittVector.FractionRing.frobenius p k (padicToWittFraction p k a) • _ = _
    rw [frobenius_padicToWittFraction]
    exact congrArg (fun y : (D.obj G).RationalSpace => padicToWittFraction p k a • y)
      ((isocrystalMap (D.mapHom G H f)).frob_equivariant x)

/-- A quasi-isogeny of towers induces an isomorphism of their isocrystals. -/
def rationalIso {G H : Tower} (e : PDivisibleGroup.QuasiIsogeny G H) :
    (D.obj H).RationalSpace ≃ᶠⁱ[p, k] (D.obj G).RationalSpace where
  toLinearEquiv := LinearEquiv.ofLinearMap (D.rationalMap e.hom) (D.rationalMap e.inv)
    (by
      have h : PDivisibleGroup.RationalHom.comp e.hom e.inv =
          PDivisibleGroup.RationalHom.id G := e.hom_inv_id
      rw [← D.rationalMap_comp, h, D.rationalMap_id])
    (by
      have h : PDivisibleGroup.RationalHom.comp e.inv e.hom =
          PDivisibleGroup.RationalHom.id H := e.inv_hom_id
      rw [← D.rationalMap_comp, h, D.rationalMap_id])
  frob_equivariant := D.rationalMap_intertwines e.hom

@[simp]
theorem rationalIso_toLinearMap {G H : Tower} (e : PDivisibleGroup.QuasiIsogeny G H) :
    (D.rationalIso e).toLinearEquiv.toLinearMap = D.rationalMap e.hom :=
  rfl

end Langlands.DieudonneRealization
