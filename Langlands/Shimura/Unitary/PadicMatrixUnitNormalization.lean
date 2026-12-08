import Langlands.Algebra.Star.ProductUnitNormalization
import Langlands.Shimura.Unitary.FixedPlaceIntegralAdjoint
import Langlands.Shimura.Unitary.PadicMatrixInvolution
import Mathlib.Algebra.Group.Pi.Units

/-!
# Normalization of integral units of an unramified matrix product
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

open Langlands.Global.AdelicFunctoriality

variable {p : ℕ} [Fact p.Prime] {E K A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (σ : SecondKindInvolution E K A)
  (φ : PlaceCharts K A (rationalPrimePlace p) n)

local notation "v" => rationalPrimePlace p
local notation "M" => MatrixProduct K v n
local notation "S" => integralMatrixOrder p K n
local notation "Lw" w => adicCompletion K (Subtype.val w)
local notation "Ow" w => adicCompletionIntegers K (Subtype.val w)
local notation "Mw" w => Matrix (Fin n) (Fin n) (Lw w)
local notation "Nw" w => Matrix (Fin n) (Fin n) (Ow w)
set_option quotPrecheck false in
local notation "ιw" w => (Ow w).toSubring.subtype.mapMatrix
local notation "bar" => placeConj (E := E) v
local notation "ρ" => padicMatrixInvolution σ φ

set_option quotPrecheck false in
local notation "N" => (∀ w : FinitePlacesAbove K v, Nw w)
set_option quotPrecheck false in
local notation "U" => (∀ w : FinitePlacesAbove K v, (Nw w)ˣ)

private def unitInclusion : U →* Mˣ :=
  (Units.map (integralMatrixInclusion p K n).toMonoidHom).comp
    (MulEquiv.piUnits : Nˣ ≃* U).symm.toMonoidHom

omit [IsTotallyComplex K] in
private theorem componentInclusion_injective (w : FinitePlacesAbove K v) :
    Function.Injective ((ιw w) : (Nw w) →+* (Mw w)) :=
  fun _ _ h => Matrix.ext fun i j => Subtype.ext (congrArg (fun Z : Mw w => Z i j) h)

omit [IsTotallyComplex K] in
private theorem unitInclusion_injective :
    Function.Injective (unitInclusion (p := p) (K := K) (n := n)) := by
  have hι : Function.Injective (integralMatrixInclusion p K n) := by
    intro X Y h
    funext w
    exact componentInclusion_injective w (congrFun h w)
  exact (Units.map_injective hι).comp MulEquiv.piUnits.symm.injective

omit [IsTotallyComplex K] in
private theorem unitInclusion_integral (g : U) : (unitInclusion g : M) ∈ S :=
  ⟨(MulEquiv.piUnits.symm g : Nˣ).val, rfl⟩

omit [IsTotallyComplex K] in
private theorem exists_unitInclusion_eq (s : Mˣ)
    (hs : (s : M) ∈ S) (hsi : (↑s⁻¹ : M) ∈ S) :
    ∃ g : U, unitInclusion g = s := by
  obtain ⟨X, hX⟩ := hs
  obtain ⟨Y, hY⟩ := hsi
  let ι := integralMatrixInclusion p K n
  change ι X = (s : M) at hX
  change ι Y = (↑s⁻¹ : M) at hY
  have hι : Function.Injective ι := fun X Y h => funext fun w =>
    componentInclusion_injective w (congrFun h w)
  have hXY : X * Y = 1 := hι (by rw [map_mul, hX, hY, s.mul_inv, map_one])
  have hYX : Y * X = 1 := hι (by rw [map_mul, hX, hY, s.inv_mul, map_one])
  let b : Nˣ := ⟨X, Y, hXY, hYX⟩
  refine ⟨MulEquiv.piUnits b, Units.ext ?_⟩
  change ι (MulEquiv.piUnits.symm (MulEquiv.piUnits b)).val = (s : M)
  rw [MulEquiv.symm_apply_apply]
  exact hX

set_option maxHeartbeats 850000 in
/-- The product order in an unramified chart has unit normalization for any
transported involution preserving that order. -/
theorem exists_integralMatrixUnitNormalizer (hn : 0 < n) (hunram : IsUnramifiedAt v K)
    (hstable : ∀ X ∈ S, ρ X ∈ S) (s : Mˣ)
    (hs : (s : M) ∈ S) (hsi : (↑s⁻¹ : M) ∈ S) (hself : ρ (s : M) = (s : M)) :
    ∃ g : Mˣ, (g : M) ∈ S ∧ (↑g⁻¹ : M) ∈ S ∧ (g : M) * (s : M) * ρ (g : M) = 1 := by
  classical
  let inc : U →* Mˣ := unitInclusion
  have hinj : Function.Injective inc := unitInclusion_injective
  have hval (g : U) (w : FinitePlacesAbove K v) :
      (inc g : M) w = (ιw w) (g w : Nw w) := rfl
  have hstar (g : U) : ∃ t : U, inc t = (ρ).units (inc g) :=
    exists_unitInclusion_eq _ (hstable _ (unitInclusion_integral g)) (by
      rw [← AlgebraInvolution.units_inv, AlgebraInvolution.units_val, ← map_inv inc]
      exact hstable _ (unitInclusion_integral g⁻¹))
  let t (g : U) : U := (hstar g).choose
  have ht (g : U) : inc (t g) = (ρ).units (inc g) := (hstar g).choose_spec
  let : StarMul U :=
    { star := t
      star_involutive := fun g => hinj (by rw [ht, ht, AlgebraInvolution.units_units])
      star_mul := fun g f => hinj (by rw [ht, map_mul, AlgebraInvolution.units_mul, map_mul, ht, ht]) }
  have hstar_val (g : U) : (inc (star g) : M) = ρ (inc g : M) :=
    congrArg (fun u : Mˣ => (u : M)) (ht g)
  obtain ⟨b, hb⟩ := exists_unitInclusion_eq s hs hsi
  have hb' : inc b = s := hb
  have hbstar : star b = b := by
    apply hinj
    rw [show inc (star b) = (ρ).units (inc b) from ht b, hb']
    exact Units.ext hself
  let : Fintype (FinitePlacesAbove K v) := Fintype.ofFinite _
  let : LinearOrder (FinitePlacesAbove K v) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hcoord (w : FinitePlacesAbove K v) (g f : U) (h : g (bar w) = f (bar w)) :
      star g w = star f w := by
    apply Units.ext
    apply componentInclusion_injective w
    rw [← hval, ← hval, hstar_val, hstar_val]
    exact padicMatrixInvolution_coord σ φ _ _ w (by rw [hval, hval, h])
  have hfixed (w : FinitePlacesAbove K v) (hw : bar w = w) :
      ∃ g : U, (g * b * star g) w = 1 := by
    let ρw := fixedMatrixInvolution σ φ w hw
    have horderw (X : Mw w) (hX : ∀ i j, X i j ∈ Ow w) (i j : Fin n) : ρw X i j ∈ Ow w := by
      let Y : M := Pi.single w X
      have hY : Y ∈ S := (mem_integralMatrixOrder Y).mpr fun q r s => by
        by_cases h : q = w
        · subst q
          simpa only [Y, Pi.single_eq_same] using hX r s
        · dsimp only [Y]
          rw [Pi.single_eq_of_ne h]
          exact (Ow q).zero_mem
      have hy : ρ Y w = ρw X :=
        (padicMatrixInvolution_apply_fixed σ φ Y w hw).trans
          (congrArg ρw (Pi.single_eq_same _ _))
      rw [← hy]
      exact (mem_integralMatrixOrder (ρ Y)).mp (hstable Y hY) w i j
    let hr := ramificationIdx_under_eq_one (E := E) w (hunram w)
    let H := fixedPlaceIntegralGram w hw hn hr ρw
      (fixedMatrixInvolution_center σ φ w hw) horderw
    have hsb : ρw ((ιw w) (b w : Nw w)) = (ιw w) (b w : Nw w) := by
      rw [← hval, ← padicMatrixInvolution_apply_fixed σ φ _ w hw, hb', hself]
    obtain ⟨g, hg⟩ := FixedPlaceIntegralGram.exists_normalizingUnit w hw hr H (b w) hsb
    let G : U := Function.update (1 : U) w g
    have hG : G w = g := Function.update_self _ _ _
    refine ⟨G, ?_⟩
    apply Units.ext
    apply componentInclusion_injective w
    rw [← hval, map_mul, map_mul, Units.val_mul, Units.val_mul, Pi.mul_apply, Pi.mul_apply,
      hstar_val, padicMatrixInvolution_apply_fixed σ φ _ w hw, hval, hval, hG]
    simpa only [Units.val_one, map_one] using hg
  obtain ⟨g, hg⟩ := exists_productUnitNormalization bar (placeConj_placeConj _) hcoord b hbstar hfixed
  have hng : inc g * inc b * inc (star g) = 1 := by
    simpa only [map_mul, map_one] using congrArg inc hg
  have hgmem : (inc g : M) ∈ S := unitInclusion_integral g
  have hgimem : (↑((inc g)⁻¹) : M) ∈ S := by
    rw [← map_inv inc]
    exact unitInclusion_integral g⁻¹
  refine ⟨inc g, hgmem, hgimem, ?_⟩
  have h := congrArg (fun z : Mˣ => (z : M)) hng
  simpa only [Units.val_mul, Units.val_one, hstar_val, hb'] using h

/-- Choose an integral normalizing unit for the transported second-kind
involution on the matrix charts. Both values and inverses are integral. -/
def integralMatrixUnitNormalizer (hn : 0 < n) (hunram : IsUnramifiedAt v K)
    (hstable : ∀ X ∈ S, ρ X ∈ S) (s : Mˣ)
    (hs : (s : M) ∈ S) (hsi : (↑s⁻¹ : M) ∈ S) (hself : ρ (s : M) = (s : M)) :
    {g : Mˣ // (g : M) ∈ S ∧ (↑g⁻¹ : M) ∈ S ∧ (g : M) * (s : M) * ρ (g : M) = 1} :=
  Classical.indefiniteDescription _
    (exists_integralMatrixUnitNormalizer σ φ hn hunram hstable s hs hsi hself)

end Langlands.Shimura.KottwitzUnramified.PadicCharts
