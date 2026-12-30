import Langlands.Endoscopy.Weighted.FacetShiftedMotion
import Langlands.Endoscopy.Weighted.FacetOriginFibre
import Langlands.Endoscopy.Weighted.FacetCharacter
import Langlands.Endoscopy.Weighted.FacetSpecialTameProof
import Langlands.Endoscopy.Weighted.FacetShiftProof
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.GroupScheme.Rational.AffineCharacterFiniteGaloisDescent
import Langlands.Representation.Plancherel.TorusNormKernel.NormCharacter
import Langlands.LocalField.FiniteGaloisExtensionValuation
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings

/-! # Integrality after shifting the source and target of a motion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme GaloisPointComparison LocalGalois.Separable
open Langlands.Plancherel.TorusNormKernel (normCharacter normCharacter_eval)
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

namespace ShiftedIntegral

/-- The norm of a character over a finite field of definition tests its order
on a rational point. -/
private theorem geometric_order_zero {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] (g : rationalPoints G)
    (h : ∀ χ : rationalCharacters G,
      ν (rationalCharacterEval (rationalCharacters.baseChange (baseMap F K) χ)
        (rationalExtend F K G g) : K) = 0)
    (ψ : rationalCharacters (extG G)) :
    ν (rationalCharacterEval ψ (rationalExtend F K G g) : K) = 0 := by
  obtain ⟨L, ψL, hψL⟩ := AffineCharacterFiniteGalois.exists_finiteGalois_character G ψ
  let y : Lˣ := rationalCharacterEval ψL (rationalExtend F L G g)
  have he : rationalCharacterEval (normCharacter ψL) g = Units.map (Algebra.norm F) y :=
    Units.ext (normCharacter_eval ψL g)
  have ho := h (normCharacter ψL)
  rw [rationalCharacterEval_extend, he] at ho
  change ν (algebraMap F K ((Units.map (Algebra.norm F) y : Fˣ) : F)) = 0 at ho
  rw [LocalField.algebraicExtensionAddValuation_base_unit, ← WithTop.coe_zero,
    WithTop.coe_inj] at ho
  rw [← hψL g]
  change ν (L.toIntermediateField.val (y : L)) = 0
  rw [LocalField.algebraicExtensionAddValuation_algHom F L K,
    LocalField.algebraicExtensionAddValuation_unit_eq]
  have hz : ((LocalField.normOrderUnits F L y).toAdd : ℝ) = 0 := ho
  rw [hz, zero_div, WithTop.coe_zero]

/-- Character values at a geometric point whose positive power agrees on
characters with a rational point have order zero if this holds over `F`. -/
private theorem order_zero_of_power {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] (s : rationalPoints (extG G)) (g : rationalPoints G)
    {n : ℕ} (hn : 0 < n)
    (he : ∀ ψ : rationalCharacters (extG G),
      rationalCharacterEval ψ (rationalExtend F K G g) = rationalCharacterEval ψ s ^ n)
    (h : ∀ χ : rationalCharacters G,
      ν (rationalCharacterEval (rationalCharacters.baseChange (baseMap F K) χ) s : K) = 0)
    (ψ : rationalCharacters (extG G)) : ν (rationalCharacterEval ψ s : K) = 0 := by
  have hz := geometric_order_zero g (fun χ => by
    rw [he, Units.val_pow_eq_pow_val, AddValuation.map_pow, h, smul_zero]) ψ
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
    ((ν).ne_top_iff.mpr (rationalCharacterEval ψ s).ne_zero)
  rw [he, Units.val_pow_eq_pow_val, AddValuation.map_pow, ← hr,
    ← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_inj, nsmul_eq_mul] at hz
  rw [← hr, (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne'), WithTop.coe_zero]

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {t : Transport R k} {C : Chart R P} {v w : ToralPoint D ℚ}
  {a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {g : rationalPoints C.G}

/-- Clearing a denominator makes the corresponding power Galois invariant. -/
private theorem fixed_power (B : TameFrame A) {q : ℚ} (hq : ¬ ringChar k ∣ q.den)
    {n : ℕ} (hn : q.den ∣ n) (σ : Gal(K/F)) : σ (B.power q hq ^ n) = B.power q hq ^ n := by
  obtain ⟨m, rfl⟩ := hn
  have e : B.power q hq ^ q.den = (algebraMap F K A.uniformizer) ^ q.num := by
    unfold TameFrame.power
    rw [← zpow_natCast, ← zpow_mul, mul_comm q.num, zpow_mul, zpow_natCast]
    exact congrArg (· ^ q.num) (B.root_pow (tameDen q hq))
  rw [pow_mul, e, map_pow, map_zpow₀, AlgEquiv.commutes]

private theorem power_congr (B : TameFrame A) {p q : ℚ} (hp : ¬ ringChar k ∣ p.den)
    (hq : ¬ ringChar k ∣ q.den) (h : p = q) : B.power p hp = B.power q hq := by
  subst q
  rfl

private theorem difference_value
    (hv : TamePoint (ringChar k) v) (hw : TamePoint (ringChar k) w)
    (ha : ∀ χ, (Lie.characterValue (C.L.weight χ) a : K) = B.power _ (hv χ))
    (hb : ∀ χ, (Lie.characterValue (C.L.weight χ) b : K) = B.power _ (hw χ))
    (χ : D.X) (hχ : ¬ ringChar k ∣ ((w - v) χ).den) :
    (Lie.characterValue (C.L.weight χ) (b * a⁻¹) : K) = B.power _ hχ := by
  have e : (w - v) χ + v χ = w χ := sub_add_cancel _ _
  have he := B.power_add hχ (hv χ)
  rw [power_congr B (not_dvd_den_add hχ (hv χ)) (hw χ) e] at he
  rw [Lie.characterValue, MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_inv,
    Units.val_mul, Units.val_inv_eq_inv_val]
  change (Lie.characterValue (C.L.weight χ) b : K) *
    (Lie.characterValue (C.L.weight χ) a : K)⁻¹ = _
  rw [ha, hb, he, mul_inv_cancel_right₀ (B.power_ne_zero _ _)]

/-- A suitable positive power of the quotient of the two prescribed shifts
is itself rational. The individual shifts need not be rational. -/
theorem exists_rational_power (ht : C.Realizes t)
    (hv : TamePoint (ringChar k) v) (hw : TamePoint (ringChar k) w)
    (ha : ∀ χ, (Lie.characterValue (C.L.weight χ) a : K) = B.power _ (hv χ))
    (hb : ∀ χ, (Lie.characterValue (C.L.weight χ) b : K) = B.power _ (hw χ))
    (hd : ∀ τ χ, (w - v) (t.weight τ χ) = (w - v) χ) :
    ∃ n : ℕ, 0 < n ∧ ∃ r : rationalPoints C.G,
      geometricPoint C.G r = (C.point b * (C.point a)⁻¹) ^ n := by
  obtain ⟨n, hn, f, hf⟩ := SpecialTame.exists_int_multiple (w - v)
  have hden (χ : D.X) : ((w - v) χ).den ∣ n :=
    OnGrid.den_dvd ⟨f χ, (mul_comm _ _).trans (hf χ).symm⟩
  have hd' (χ : D.X) : ¬ ringChar k ∣ ((w - v) χ).den :=
    primeDen_sub (CharP.char_is_prime k (ringChar k)) (hw χ) (hv χ)
  let c := (b * a⁻¹) ^ n
  have hc (χ : D.X) : (Lie.characterValue (C.L.weight χ) c : K) =
      B.power _ (hd' χ) ^ n := by
    rw [show c = (b * a⁻¹) ^ n from rfl, Lie.characterValue, MonObj.pow_comp, map_pow,
      Units.val_pow_eq_pow_val]
    exact congrArg (· ^ n) (difference_value hv hw ha hb χ (hd' χ))
  have he : C.point c = (C.point b * (C.point a)⁻¹) ^ n := by
    rw [show c = (b * a⁻¹) ^ n from rfl, C.point_eq, MonObj.pow_comp, MonObj.mul_comp,
      GrpObj.inv_comp, map_pow, map_mul, map_inv, C.point_eq, C.point_eq]
  refine ⟨n, hn, ?_⟩
  rw [← he]
  apply OriginFibre.exists_geometric
  intro σ
  obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
  obtain ⟨c', hc', hval⟩ := ht.torus τ σ hτ c
  rw [hc']
  apply congrArg C.point
  apply SplitCharacterPoint.ext_of_isSplitTorus (T := C.p.toSplitPinning.torus) C.p.isSplitTorus
  intro ψ
  obtain ⟨ξ, rfl⟩ := C.L.weight.surjective ψ
  obtain ⟨χ, rfl⟩ := (t.weight τ).surjective ξ
  change Lie.characterValue (C.L.weight (t.weight τ χ)) c' =
    Lie.characterValue (C.L.weight (t.weight τ χ)) c
  apply Units.ext
  rw [← hval, hc, hc, fixed_power B (hd' χ) (hden χ)]
  exact congrArg (· ^ n) (power_congr B (hd' χ) (hd' (t.weight τ χ)) (hd τ χ).symm)

/-- Evaluation of an extended rational character at a chart torus point. -/
private theorem char_point (χ : rationalCharacters C.G)
    (x : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    rationalCharacterEval (rationalCharacters.baseChange (baseMap F K) χ)
      (sectionsEquiv C.G (C.point x)) =
      Lie.characterValue (C.L.weight (LeviHeight.restrict C.p C.L χ)) x := by
  have es (z : rationalPoints (extG C.G)) :
      (sectionsEquiv C.G).symm z = baseChangeCoeffEquiv F K C.G z := by
    apply Over.OverMorphism.ext
    change (Lie.affineBaseChangeEquiv F K C.G K
      (AffineWeil.sectionsCoeffEquiv K (extG C.G) z)).left =
      (baseChangeCoeffEquiv F K C.G z).left
    rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left,
      baseChangeCoeffEquiv_left]
  rw [rationalCharacterEval_baseChange, ← es, MulEquiv.symm_apply_apply, C.character_point]
  unfold Lie.characterValue
  have hid : (CommGroupScheme.groupHom (𝟙 (Gm (Spec (CommRingCat.of F))))).hom.hom =
      𝟙 _ := rfl
  rw [hid, Category.comp_id]
  rfl

/-- The sign in the height condition cancels the valuation contributed by
the difference of the two shifts. -/
private theorem order_eq_zero_iff
    (hv : TamePoint (ringChar k) v) (hw : TamePoint (ringChar k) w)
    (ha : ∀ χ, (Lie.characterValue (C.L.weight χ) a : K) = B.power _ (hv χ))
    (hb : ∀ χ, (Lie.characterValue (C.L.weight χ) b : K) = B.power _ (hw χ))
    (g : rationalPoints C.G) (χ : rationalCharacters C.G) :
    ν (rationalCharacterEval (rationalCharacters.baseChange (baseMap F K) χ)
      (sectionsEquiv C.G (C.point b * geometricPoint C.G g * (C.point a)⁻¹)) : K) = 0 ↔
    valuationHeight C.G g χ = ((w - v) (LeviHeight.restrict C.p C.L χ) : ℚ) := by
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, char_point, char_point,
    sectionsEquiv_geometricPoint, rationalCharacterEval_extend,
    Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, ha, hb]
  let y := rationalCharacterEval χ g
  let ξ := LeviHeight.restrict C.p C.L χ
  change ν (B.power _ (hw ξ) * algebraMap F K (y : F) * (B.power _ (hv ξ))⁻¹) = 0 ↔
    -((Plancherel.fieldOrderUnits F y).toAdd : ℝ) = ((w ξ - v ξ : ℚ) : ℝ)
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_inv,
    B.addValuation_power, B.addValuation_power, LocalField.algebraicExtensionAddValuation_base_unit,
    ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, ← WithTop.coe_add,
    ← WithTop.coe_zero, WithTop.coe_inj, Rat.cast_sub]
  constructor <;> intro h <;> linarith

private theorem power_eval {n : ℕ} {r : rationalPoints C.G}
    (hr : geometricPoint C.G r = (C.point b * (C.point a)⁻¹) ^ n)
    (g : rationalPoints C.G) (ψ : rationalCharacters (extG C.G)) :
    rationalCharacterEval ψ (rationalExtend F K C.G (r * g ^ n)) =
      rationalCharacterEval ψ
        (sectionsEquiv C.G (C.point b * geometricPoint C.G g * (C.point a)⁻¹)) ^ n := by
  rw [← sectionsEquiv_geometricPoint, map_mul, map_pow, hr]
  simp only [map_mul, map_inv, map_pow, mul_pow]
  exact mul_right_comm _ _ _

private theorem integral_order {S : SplitChart R k} (M : C.OriginModel S)
    {s : rationalPoints (extG C.G)} (hs : s ∈ M.model.integralPoints)
    (ψ : rationalCharacters (extG C.G)) : ν (rationalCharacterEval ψ s : K) = 0 := by
  have h := ((M.mem_integralPoints s).mp hs).1 ψ
  have h' := ((M.mem_integralPoints s⁻¹).mp (M.model.integralPoints.inv_mem hs)).1 ψ
  rw [mem_sepClosureIntegers_iff_addValuation] at h h'
  rw [map_inv, Units.val_inv_eq_inv_val, AddValuation.map_inv] at h'
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
    ((ν).ne_top_iff.mpr (rationalCharacterEval ψ s).ne_zero)
  rw [← hr, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_zero,
    WithTop.coe_le_coe, neg_nonneg] at h'
  rw [← hr, ← WithTop.coe_zero, WithTop.coe_le_coe] at h
  rw [← hr, le_antisymm h' h, WithTop.coe_zero]

end ShiftedIntegral

namespace OriginModel

open ShiftedIntegral

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {t : Transport R k} {C : Chart R P} {S : SplitChart R k} (M : C.OriginModel S)
  {v w : ToralPoint D ℚ}
  {a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {g : rationalPoints C.G}

/-- An apartment motion becomes integral at the origin after shifting both
positions by their full character values, provided the displacement is invariant. -/
theorem shifted_integral (ht : C.Realizes t)
    (hv : TamePoint (ringChar k) v) (hw : TamePoint (ringChar k) w)
    (ha : ∀ χ, (Lie.characterValue (C.L.weight χ) a : K) = B.power _ (hv χ))
    (hb : ∀ χ, (Lie.characterValue (C.L.weight χ) b : K) = B.power _ (hw χ))
    (hd : ∀ τ χ, (w - v) (t.weight τ χ) = (w - v) χ) (hg : C.Carries v w g) :
    sectionsEquiv C.G (C.point b * geometricPoint C.G g * (C.point a)⁻¹) ∈
      M.model.integralPoints := by
  rw [M.mem_integralPoints, MulEquiv.symm_apply_apply]
  constructor
  · obtain ⟨n, hn, r, hr⟩ := exists_rational_power ht hv hw ha hb hd
    intro ψ
    rw [mem_sepClosureIntegers_iff_addValuation]
    exact le_of_eq (order_zero_of_power _ (r * g ^ n) hn (power_eval hr g)
      (fun χ => (order_eq_zero_iff hv hw ha hb g χ).mpr (hg.height χ)) ψ).symm
  · have ha' : C.Shift v a := fun i => ⟨hv _, ha _⟩
    have hb' : C.Shift w b := fun i => ⟨hw _, hb _⟩
    have h₀ : ∀ Y, C.splitBound w 0
        (GroupScheme.adjoint C.G K (geometricPoint C.G g) Y) ↔ C.splitBound v 0 Y :=
      hg.bounds 0
    intro X
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      hb'.splitBound_iff, h₀, ← ha'.splitBound_iff 0 (GroupScheme.adjoint C.G K (C.point a)⁻¹ X),
      ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- For full character shifts, integrality already implies the height and all
filtration identities. This direction does not require invariant displacement. -/
theorem carries_of_shifted_integral
    (hv : TamePoint (ringChar k) v) (hw : TamePoint (ringChar k) w)
    (ha : ∀ χ, (Lie.characterValue (C.L.weight χ) a : K) = B.power _ (hv χ))
    (hb : ∀ χ, (Lie.characterValue (C.L.weight χ) b : K) = B.power _ (hw χ))
    (hs : sectionsEquiv C.G (C.point b * geometricPoint C.G g * (C.point a)⁻¹) ∈
      M.model.integralPoints) : C.Carries v w g := by
  have hz := integral_order M hs
  obtain ⟨s, he⟩ := hs
  have h : C.ReducesMotion S v w g (M.reduce s) :=
    ⟨M, a, b, s, fun i => ⟨hv _, ha _⟩, fun i => ⟨hw _, hb _⟩,
      (MulEquiv.symm_apply_eq _).mpr he, rfl⟩
  exact h.carries fun χ => (order_eq_zero_iff hv hw ha hb g χ).mp
    (hz _)

end OriginModel
end Langlands.Endoscopy.Weighted.Facet.Chart
