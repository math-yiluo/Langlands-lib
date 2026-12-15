import Langlands.Shimura.PEL.HarrisKottwitzVirtualComponentIndex
import Langlands.Shimura.PEL.HarrisKottwitzTangentLie
import Langlands.AbelianScheme.CMType.LiePolynomial

/-! # An integral order action and its component determinant -/
noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
open Langlands.GroupScheme Langlands.AbelianScheme Langlands.Scheme.Modules
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open HarrisTaylorCMWeilLevel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (D : DieudonneRealization p k) (B : AbelianScheme (Spec (.of k)))
    {R : Type} [CommRing R] (α : R →+* CategoryTheory.End B)
local notation "W" => WittVector p k
local notation "ρ" => (WittVector.constantCoeff : W →+* k)
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "ι" => algebraMap W (FractionRing W)
local notation "G" => B.pDivisibleGroup p
local notation "M" => D.obj (G)
local notation "F" => pDivisibleGroupFunctor (CommRingCat.of k) p
private local instance : RingHomSurjective (σ).toRingHom := ⟨(σ).surjective⟩
local notation "q" => (LinearMap.range (M).F).mkQ

/-- Action of a commutative order by pullback on the integral crystal. -/
def crystalOrder : R →+* Module.End W (M).X where
  toFun x := (D.mapHom (G) (G) ((F).map (α x).asHom)).val
  map_zero' := by erw [map_zero, CategoryTheory.End.zero_asHom, (F).map_zero, map_zero]; rfl
  map_one' := by erw [map_one, CategoryTheory.End.one_asHom, (F).map_id, D.map_id]; rfl
  map_add' x y := by erw [map_add, CategoryTheory.End.add_asHom, (F).map_add, map_add]; rfl
  map_mul' x y := by
    erw [mul_comm, map_mul, CategoryTheory.End.mul_asHom, (F).map_comp, D.map_comp]; rfl

theorem crystalOrder_commutes (x : R) (v : (M).X) :
    crystalOrder D B α x ((M).F v) = (M).F (crystalOrder D B α x v) :=
  (D.mapHom (G) (G) ((F).map (α x).asHom)).property.1 v

private def lieEquiv (h : D.CompatibleWithCotangent) :
    (moduleSpecΓFunctor.obj B.Lie) ≃ₗ[k] Module.Dual k (M).FrobeniusQuotient :=
  tangentLie B D h

private theorem lieEquiv_apply (h : D.CompatibleWithCotangent) (x : R)
    (l : moduleSpecΓFunctor.obj B.Lie) (v : (M).X) :
    lieEquiv D B h (CM.localAction B α x l) ((q) v) =
      lieEquiv D B h l ((q) (crystalOrder D B α x v)) := by
  unfold lieEquiv tangentLie
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.dualMap_apply]
  unfold crystalOrder
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [h.choose_spec]
  apply towerLie_map p B (AbelianScheme.lieMap (α x).asHom)
  exact (GroupScheme.lieMap_comp _ _).symm.trans
    ((congrArg GroupScheme.lieMap (torsionMap_ι (AbelianScheme.groupHom (α x).asHom)
      ((p ^ 1 : ℕ) : ℤ))).trans (GroupScheme.lieMap_comp _ _))

variable {a b c : WittVector p k} {x : R} {t d : ℤ}

theorem crystalOrder_quadratic (hx : x ^ 2 - t * x + d = 0) (hu : IsUnit (a-b))
    (hs : a+b = t) (hp : a*b = d) : QuadraticOperator (crystalOrder D B α x) a b := by
  refine ⟨hu, fun v => ?_⟩
  have e := congrArg (crystalOrder D B α) hx
  rw [map_add, map_sub, map_mul, map_pow, map_intCast, map_intCast, map_zero, pow_two] at e
  rw [hs, hp, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  simpa only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.intCast_apply, LinearMap.zero_apply] using DFunLike.congr_fun e v

theorem crystalOrder_determinant (h : D.CompatibleWithCotangent)
    (H : QuadraticOperator (crystalOrder D B α x) a b) (hs : (σ) c = a)
    {m n : ℕ} (hc : (CM.localAction B α x).charpoly = (X - C (ρ a)) ^ m * (X - C (ρ b)) ^ n)
    {I : Type} [Fintype I] [DecidableEq I]
    (u : Module.Basis I W ((crystalOrder D B α x).eigenspace c))
    (v : Module.Basis I W ((crystalOrder D B α x).eigenspace a)) :
    let φ := componentF (crystalOrder D B α x) (crystalOrder_commutes D B α x) hs
    (frobeniusMatrix u v φ).det ≠ 0 ∧ wittOrder p k (ι (frobeniusMatrix u v φ).det) = m := by
  let : Algebra W k := (ρ).toAlgebra
  let : IsScalarTower W k (M).FrobeniusQuotient := by
    constructor
    intro r s w
    change (ρ r * s) • w = r • s • w
    rw [mul_smul, quotient_smul]
  let : Module.Finite k (M).FrobeniusQuotient := Module.Finite.of_restrictScalars_finite W k _
  let e := lieEquiv D B h
  have hc' := (e.charpoly_conj (CM.localAction B α x)).trans hc
  refine componentF_order _ _ _ hs ?_ H hc' u v
  intro l w
  change e (CM.localAction B α x (e.symm l)) ((q) w) = _
  exact (lieEquiv_apply D B α h x (e.symm l) w).trans (by rw [show lieEquiv D B h = e from rfl, e.apply_symm_apply])

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
