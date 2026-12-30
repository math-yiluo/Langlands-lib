import Langlands.Endoscopy.Weighted.FacetMoveMatrix
import Langlands.Endoscopy.Weighted.FacetMoveAdjustment
import Langlands.Endoscopy.Weighted.FacetValuationShift

/-! # Integral realization of a move at rational positions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Move

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable OriginMove
open Langlands.GroupScheme.EquivariantCharacterValueDescent
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v w : ToralPoint D ℚ} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

attribute [local instance] originAffineExtension originFiniteExtension

/-- A shift with the prescribed valuations on the whole weight lattice. -/
def FullShift (C : Chart R P) (v : ToralPoint D ℚ)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) : Prop :=
  ∀ χ, ν (Lie.characterValue (C.L.weight χ) h : K) = ((v χ : ℝ) : WithTop ℝ)

/-- The basis construction for valuation shifts also prescribes central values. -/
theorem exists_full (C : Chart R P) (v : ToralPoint D ℚ) : ∃ h, FullShift C v h := by
  classical
  let b := Module.finBasis ℤ D.X
  choose c hc using fun j => OriginCoords.exists_value B (v (b j))
  let f : D.X →ₗ[ℤ] Additive Kˣ := b.constr ℤ (fun j => Additive.ofMul (c j))
  have hf (χ : D.X) : ν ((f χ).toMul : K) = ((v χ : ℝ) : WithTop ℝ) := by
    have hmem : χ ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem χ hχ =>
      obtain ⟨j, rfl⟩ := hχ
      rw [show f (b j) = Additive.ofMul (c j) from b.constr_basis ℤ _ j]
      exact hc j
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, toMul_add, Units.val_mul, AddValuation.map_mul, hx, hy,
        map_add, Rat.cast_add, WithTop.coe_add]
    | smul n x _ hx =>
      rw [map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val, addValuation_zpow hx,
        map_zsmul, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast]
  obtain ⟨h, hh⟩ := exists_characterValue_eq C.p.isSplitTorus
    (f.toAddMonoidHom.comp C.L.weight.symm.toLinearMap.toAddMonoidHom)
  refine ⟨h, fun a => ?_⟩
  rw [hh]
  change ν ((f (C.L.weight.symm (C.L.weight a))).toMul : K) = _
  rw [C.L.weight.symm_apply_apply, hf]

theorem FullShift.val {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : FullShift C v h) (χ : rationalCharacters (extG C.G)) :
    ν (rationalCharacterEval χ (sectionsEquiv C.G (C.point h)) : K) =
      ((v (C.L.weight.symm (torusCharacterRestrict C.p.toSplitPinning.inclusion χ)) : ℝ) :
        WithTop ℝ) := by
  have he := hh (C.L.weight.symm (torusCharacterRestrict C.p.toSplitPinning.inclusion χ))
  rwa [LinearEquiv.apply_symm_apply, ← eval_chart] at he

private theorem clear (v : ToralPoint D ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : D.X, OnGrid m (v x) := by
  classical
  let b := Module.finBasis ℤ D.X
  let m := ∏ i, (v (b i)).den
  refine ⟨m, Finset.prod_pos (fun i _ => Rat.den_pos _), fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact (show OnGrid (v (b i)).den (v (b i)) from ⟨_, Rat.mul_den_eq_num _⟩).mono
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul n x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨n * a, by rw [map_zsmul, zsmul_eq_mul, mul_assoc, ha, Int.cast_mul]⟩

/-- Change the central component of the target so that all geometric character
valuations of the shifted element vanish. -/
private theorem correct (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (v w : ToralPoint D ℚ)
    {q : GeometricLie.Points K C.G} (hq : ∀ σ ∈ B.tameField.fixingSubgroup, σ • q = q) :
    ∃ z : ToralPoint D ℚ, (∀ a : R, z (D.datum.root a) = w (D.datum.root a)) ∧
      ∀ {h j}, FullShift C v h → FullShift C z j → ∀ χ : rationalCharacters (extG C.G),
        ν (rationalCharacterEval χ (sectionsEquiv C.G (C.point j * q * (C.point h)⁻¹)) : K) = 0 := by
  let := Ngo.finite_weylGroup D.datum
  have hn : ¬ ringChar k ∣ Nat.card D.datum.weylGroup :=
    not_dvd_card_of_lattice hp.1 ((Nat.add_le_add_right hr 2).trans hp.2.1)
      ((RootPairing.Equiv.weightHom D.datum).comp D.datum.weylGroup.subtype)
      ((RootPairing.Equiv.weightHom_injective D.datum).comp Subtype.val_injective)
  have hn' : ¬ ringChar k ∣ Nat.card C.p.toSplitPinning.rootDatum.weylGroup :=
    fun e => hn (dvd_trans e C.L.weyl_dvd)
  obtain ⟨f, hf, he⟩ := tame_val ht hq
  obtain ⟨m, hm, hd⟩ := clear (v - w)
  let r := C.L.weight.symm.toLinearMap.toAddMonoidHom.comp
    (torusCharacterRestrict C.p.toSplitPinning.inclusion)
  let b := (m : ℚ) • ((v - w).toAddMonoidHom.comp r - f)
  have hb (χ) : ¬ ringChar k ∣ (b χ).den := by
    obtain ⟨n, hn⟩ := hd (r χ)
    change ¬ ringChar k ∣ ((m : ℚ) * ((v - w) (r χ) - f χ)).den
    rw [mul_sub, mul_comm (m : ℚ) ((v - w) (r χ)), hn]
    exact primeDen_sub hp.1 (by simpa using hp.1.not_dvd_one)
      (primeDen_mul hp.1 (by simpa using hp.1.not_dvd_one) (hf χ))
  obtain ⟨u, -, hroot, hchar⟩ := central_extension C.p.toSplitPinning hp.1 hn' b hb
  let z := w + (m : ℚ)⁻¹ • (u.comp C.L.weight.toLinearMap)
  refine ⟨z, ?_, ?_⟩
  · intro a
    obtain ⟨i, rfl⟩ := C.L.index.surjective a
    change w _ + (m : ℚ)⁻¹ * u (C.L.weight _) = _
    rw [C.L.root, hroot, mul_zero, add_zero]
  · intro h j hh hj χ
    have hc : z (r χ) = v (r χ) - f χ := by
      change w (r χ) + (m : ℚ)⁻¹ * u (C.L.weight (C.L.weight.symm
        (torusCharacterRestrict C.p.toSplitPinning.inclusion χ))) = _
      rw [LinearEquiv.apply_symm_apply, hchar]
      change w (r χ) + (m : ℚ)⁻¹ * ((m : ℚ) * (v (r χ) - w (r χ) - f χ)) = _
      rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]
      abel
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      AddValuation.map_mul, AddValuation.map_inv, hj.val χ, hh.val χ, he]
    change ((z (r χ) : ℝ) : WithTop ℝ) + ↑(f χ : ℝ) + -↑(v (r χ) : ℝ) = 0
    rw [hc, Rat.cast_sub, ← WithTop.coe_add, sub_add_cancel]
    change ((v (r χ) : ℝ) : WithTop ℝ) + ↑(-(v (r χ) : ℝ)) = 0
    rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]

/-- A move between rational positions, fixed over the tame field, is represented
at the origin by an integral section after root valuation shifts. -/
theorem integral (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) {S : SplitChart R k} (M : C.OriginModel S)
    {q : GeometricLie.Points K C.G} (hq : ∀ σ ∈ B.tameField.fixingSubgroup, σ • q = q)
    (hf : Sends C q v w) (hb : Sends C q⁻¹ w v) :
    ∃ h j, C.ValuationShift v h ∧ C.ValuationShift w j ∧
      ∃ s : M.model.integralSections, M.model.integralPointMap s =
        sectionsEquiv C.G (C.point j * q * (C.point h)⁻¹) := by
  obtain ⟨z, hz, hc⟩ := correct hp hr ht v w hq
  obtain ⟨h, hh⟩ := exists_full C v
  obtain ⟨j, hj⟩ := exists_full C z
  have h₁ : C.ValuationShift v h := fun a => hh _
  have h₂ : C.ValuationShift w j := fun a => by rw [← hz]; exact hj _
  refine ⟨h, j, h₁, h₂, ?_⟩
  apply (M.mem_integralPoints _).mpr
  constructor
  · intro χ
    apply (mem_sepClosureIntegers_iff_addValuation _).mpr
    rw [hc hh hj]
  · intro X
    rw [MulEquiv.symm_apply_apply, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply,
      h₂.splitBound_iff]
    let Y := adjoint C.G K (C.point h)⁻¹ X
    have e : C.splitBound v 0 Y ↔ C.splitBound 0 0 X := by
      unfold Y
      rw [← h₁.splitBound_iff, ← Module.End.mul_apply, ← map_mul,
        mul_inv_cancel, map_one, Module.End.one_apply]
    refine Iff.trans ⟨fun hX => ?_, hf 0 Y⟩ e
    have hy := hb 0 _ hX
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hy

end Langlands.Endoscopy.Weighted.Facet.Move
