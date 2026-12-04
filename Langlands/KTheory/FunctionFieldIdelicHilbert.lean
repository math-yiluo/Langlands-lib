import Langlands.KTheory.FunctionFieldHilbertSteinberg
import Langlands.GaloisCohomology.Field.KummerSequence
import Mathlib.Topology.Algebra.RestrictedProduct.Units

/-! # The Hilbert pairing of function-field idèles

Let `F` be a function field over a finite field `k`. Its idèle group `CurveIdeleGroup k F` is the
unit group of the ring of adèles `CurvePlaceAdeleRing k F`, the restricted product of the
completions `F_v` at all places of `F` with respect to their valuation rings. When `F` contains a
primitive `n`-th root of unity, the product of the arithmetic Hilbert symbols of degree `n` at all
places gives a pairing on the idèle group with values in `μ_n(F)`. The pairing descends to idèles
modulo `n`-th powers and is trivial on pairs of principal classes by Hilbert reciprocity. This is
the function-field counterpart of `Langlands.KTheory.NumberFieldIdelicHilbert`.
-/

noncomputable section

namespace Langlands.KTheory

open Langlands.Global Filter
open Langlands.GaloisCohomology (UnitsModPow unitsPow)
open scoped RestrictedProduct

universe u

section Ideles

variable (k F : Type u) [Field k] [Field F] [Algebra k F]

/-- The idèle group of `F`: the units of the ring of adèles over the places of `F`. -/
abbrev CurveIdeleGroup : Type u :=
  (CurvePlaceAdeleRing k F)ˣ

variable {k F}

/-- The component of an idèle at a place. -/
def curveIdeleComponent (v : AlgebraicCurve.Place k F) :
    CurveIdeleGroup k F →* (curvePlaceCompletion v)ˣ :=
  (Pi.evalMonoidHom (fun w : AlgebraicCurve.Place k F => (curvePlaceCompletion w)ˣ) v).comp
    RestrictedProduct.coeUnits

@[simp] theorem val_curveIdeleComponent (v : AlgebraicCurve.Place k F) (a : CurveIdeleGroup k F) :
    (curveIdeleComponent v a : curvePlaceCompletion v) = (a : CurvePlaceAdeleRing k F) v :=
  rfl

open Classical in
/-- Insert an element of `F_vˣ` at the place `v` and use one at every other place. -/
def curveSinglePlaceIdele (v : AlgebraicCurve.Place k F) :
    (curvePlaceCompletion v)ˣ →* CurveIdeleGroup k F :=
  (RestrictedProduct.unitsEquiv (fun w : AlgebraicCurve.Place k F => curvePlaceCompletion w)
      (B := fun w => curvePlaceCompletionIntegers w)).symm.toMonoidHom.comp
    (RestrictedProduct.mulSingleMonoidHom
      (fun w : AlgebraicCurve.Place k F =>
        (Submonoid.ofClass (curvePlaceCompletionIntegers w)).units) v)

@[simp] theorem curveIdeleComponent_curveSinglePlaceIdele_same (v : AlgebraicCurve.Place k F)
    (x : (curvePlaceCompletion v)ˣ) :
    curveIdeleComponent v (curveSinglePlaceIdele v x) = x := by
  classical
  apply Units.ext
  change (Pi.mulSingle (M := fun w : AlgebraicCurve.Place k F => (curvePlaceCompletion w)ˣ)
    v x v : curvePlaceCompletion v) = x
  rw [Pi.mulSingle_eq_same]

theorem curveIdeleComponent_curveSinglePlaceIdele_of_ne {v w : AlgebraicCurve.Place k F}
    (h : w ≠ v) (x : (curvePlaceCompletion v)ˣ) :
    curveIdeleComponent w (curveSinglePlaceIdele v x) = 1 := by
  classical
  apply Units.ext
  change (Pi.mulSingle (M := fun w : AlgebraicCurve.Place k F => (curvePlaceCompletion w)ˣ)
    v x w : curvePlaceCompletion w) = 1
  rw [Pi.mulSingle_eq_of_ne h, Units.val_one]

variable (k F) in
/-- The principal idèles: the diagonal image of `Fˣ`. -/
def curvePrincipalIdele [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FunctionField k F] : Fˣ →* CurveIdeleGroup k F :=
  Units.map (curvePlaceAdeleDiagonal k F).toMonoidHom

variable [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- The components of a principal idèle are the images of its defining unit. -/
@[simp] theorem curveIdeleComponent_curvePrincipalIdele (v : AlgebraicCurve.Place k F) (a : Fˣ) :
    curveIdeleComponent v (curvePrincipalIdele k F a) =
      Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom a :=
  Units.ext rfl

private theorem mem_curvePlaceUnits_of_mem_integers {v : AlgebraicCurve.Place k F}
    (x : (curvePlaceCompletion v)ˣ)
    (h₁ : (x : curvePlaceCompletion v) ∈ curvePlaceCompletionIntegers v)
    (h₂ : ((x⁻¹ : (curvePlaceCompletion v)ˣ) : curvePlaceCompletion v) ∈
      curvePlaceCompletionIntegers v) :
    x ∈ curvePlaceUnits v := by
  let d : Valuation (curvePlaceCompletion v) (WithZero (Multiplicative ℤ)) := Valued.v
  have h₁' : d (x : curvePlaceCompletion v) ≤ 1 := h₁
  have h₂' : d ((x⁻¹ : (curvePlaceCompletion v)ˣ) : curvePlaceCompletion v) ≤ 1 := h₂
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h₂'
  have hp : 0 < d (x : curvePlaceCompletion v) :=
    pos_iff_ne_zero.mpr ((map_ne_zero d).mpr x.ne_zero)
  exact (mem_curvePlaceUnits_iff x).mpr (le_antisymm h₁' ((inv_le_one₀ hp).mp h₂'))

/-- At almost all places the component of an idèle is a local unit. -/
theorem eventually_curveIdeleComponent_mem_curvePlaceUnits (a : CurveIdeleGroup k F) :
    ∀ᶠ v : AlgebraicCurve.Place k F in cofinite, curveIdeleComponent v a ∈ curvePlaceUnits v := by
  filter_upwards [a.val.2, a.inv.2] with v h₁ h₂
  exact mem_curvePlaceUnits_of_mem_integers _ h₁ h₂

end Ideles

section PowerClasses

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

variable (k F n) in
/-- The quotient `𝔸ˣ/𝔸ˣⁿ` of the idèle group of a function field. -/
abbrev CurveIdelesModPow : Type u :=
  CurveIdeleGroup k F ⧸ (powMonoidHom (α := CurveIdeleGroup k F) n).range

private theorem powRange_le_comap {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H) :
    (powMonoidHom (α := G) n).range ≤ ((powMonoidHom (α := H) n).range).comap f := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, (map_pow f x n).symm⟩

/-- The single-place inclusion on classes modulo `n`-th powers. -/
def curveSinglePlaceIdeleModPow (v : AlgebraicCurve.Place k F) :
    UnitsModPow (curvePlaceCompletion v) n →* CurveIdelesModPow k F n :=
  QuotientGroup.map (unitsPow (curvePlaceCompletion v) n) _ (curveSinglePlaceIdele v)
    (powRange_le_comap (curveSinglePlaceIdele v))

@[simp] theorem curveSinglePlaceIdeleModPow_mk (v : AlgebraicCurve.Place k F)
    (x : (curvePlaceCompletion v)ˣ) :
    curveSinglePlaceIdeleModPow v (x : UnitsModPow (curvePlaceCompletion v) n) =
      (curveSinglePlaceIdele v x : CurveIdelesModPow k F n) :=
  rfl

/-- One component of an idèle class modulo `n`-th powers. -/
def curveIdeleComponentModPow (v : AlgebraicCurve.Place k F) :
    CurveIdelesModPow k F n →* UnitsModPow (curvePlaceCompletion v) n :=
  QuotientGroup.map _ (unitsPow (curvePlaceCompletion v) n) (curveIdeleComponent v)
    (powRange_le_comap (curveIdeleComponent v))

@[simp] theorem curveIdeleComponentModPow_mk (v : AlgebraicCurve.Place k F)
    (a : CurveIdeleGroup k F) :
    curveIdeleComponentModPow v (a : CurveIdelesModPow k F n) =
      (curveIdeleComponent v a : UnitsModPow (curvePlaceCompletion v) n) :=
  rfl

/-- The component at `v` of a class inserted at `v` is the class itself. -/
@[simp] theorem curveIdeleComponentModPow_singlePlace (v : AlgebraicCurve.Place k F)
    (x : UnitsModPow (curvePlaceCompletion v) n) :
    curveIdeleComponentModPow v (curveSinglePlaceIdeleModPow v x) = x := by
  induction x using QuotientGroup.induction_on with | _ x
  exact congrArg (QuotientGroup.mk' _) (curveIdeleComponent_curveSinglePlaceIdele_same v x)

variable [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

variable (k F n) in
/-- The principal idèle homomorphism on classes modulo `n`-th powers. -/
def curvePrincipalIdeleModPow : UnitsModPow F n →* CurveIdelesModPow k F n :=
  QuotientGroup.map (unitsPow F n) _ (curvePrincipalIdele k F)
    (powRange_le_comap (curvePrincipalIdele k F))

@[simp] theorem curvePrincipalIdeleModPow_mk (a : Fˣ) :
    curvePrincipalIdeleModPow k F n (a : UnitsModPow F n) =
      (curvePrincipalIdele k F a : CurveIdelesModPow k F n) :=
  rfl

/-- The map from the units of `F` to the units of `F_v` on classes modulo powers. -/
def curvePrincipalPlaceModPow (v : AlgebraicCurve.Place k F) :
    UnitsModPow F n →* UnitsModPow (curvePlaceCompletion v) n :=
  (curveIdeleComponentModPow v).comp (curvePrincipalIdeleModPow k F n)

@[simp] theorem curvePrincipalPlaceModPow_mk (v : AlgebraicCurve.Place k F) (a : Fˣ) :
    curvePrincipalPlaceModPow (n := n) v (a : UnitsModPow F n) =
      (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom a :
        UnitsModPow (curvePlaceCompletion v) n) :=
  congrArg (QuotientGroup.mk' _) (curveIdeleComponent_curvePrincipalIdele v a)

/-- The principal image is normal in the abelian group of idèle power classes. -/
instance curvePrincipalIdeleModPow_range_normal :
    (curvePrincipalIdeleModPow k F n).range.Normal := by
  let _ : IsMulCommutative (CurveIdelesModPow k F n) := ⟨⟨fun a b => mul_comm a b⟩⟩
  infer_instance

variable (k F n) in
/-- The quotient of `𝔸ˣ/𝔸ˣⁿ` by the image of the principal idèles, that is `𝔸ˣ/Fˣ𝔸ˣⁿ`. -/
abbrev CurveIdelesModPrincipalPow : Type u :=
  CurveIdelesModPow k F n ⧸ (curvePrincipalIdeleModPow k F n).range

/-- The principal-image quotient carries the quotient commutative group structure. -/
instance curveIdelesModPrincipalPowCommGroup : CommGroup (CurveIdelesModPrincipalPow k F n) :=
  @QuotientGroup.Quotient.commGroup (CurveIdelesModPow k F n)
    (QuotientGroup.Quotient.commGroup (powMonoidHom (α := CurveIdeleGroup k F) n).range)
    (curvePrincipalIdeleModPow k F n).range

variable (k F) in
/-- The idèle class group `𝔸ˣ/Fˣ` of a function field. -/
abbrev CurveIdeleClassGroup : Type u :=
  CurveIdeleGroup k F ⧸ (curvePrincipalIdele k F).range

/-- The subgroup of `n`-th powers in the idèle class group is normal. -/
instance curveIdeleClassPowRange_normal :
    (powMonoidHom (α := CurveIdeleClassGroup k F) n).range.Normal := by
  let _ : IsMulCommutative (CurveIdeleClassGroup k F) := ⟨⟨fun a b => mul_comm a b⟩⟩
  infer_instance

private theorem curvePrincipalImage_eq_map :
    (curvePrincipalIdeleModPow k F n).range =
      (curvePrincipalIdele k F).range.map
        (QuotientGroup.mk' (powMonoidHom (α := CurveIdeleGroup k F) n).range) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    induction a using QuotientGroup.induction_on with | _ a
    exact ⟨curvePrincipalIdele k F a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨(a : UnitsModPow F n), rfl⟩

private theorem map_powRange {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (hf : Function.Surjective f) :
    (powMonoidHom (α := G) n).range.map f = (powMonoidHom (α := H) n).range := by
  have h : f.comp (powMonoidHom n) = (powMonoidHom n).comp f :=
    MonoidHom.ext fun a => map_pow f a n
  rw [MonoidHom.map_range, h, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hf,
    Subgroup.map_top]

/-- The idèle class group modulo `n`-th powers is isomorphic to `𝔸ˣ/𝔸ˣⁿ` modulo the image of
the principal idèles. -/
def curveIdeleClassModPowEquiv :
    (CurveIdeleClassGroup k F ⧸ (powMonoidHom (α := CurveIdeleClassGroup k F) n).range) ≃*
      CurveIdelesModPrincipalPow k F n := by
  let P := (curvePrincipalIdele k F).range
  let H := (powMonoidHom (α := CurveIdeleGroup k F) n).range
  have hP : (P ⊔ H).map (QuotientGroup.mk' P) =
      (powMonoidHom (α := CurveIdeleClassGroup k F) n).range := by
    have hP' : P.map (QuotientGroup.mk' P) = ⊥ :=
      (Subgroup.map_eq_bot_iff P).mpr (by rw [QuotientGroup.ker_mk'])
    rw [Subgroup.map_sup, hP', bot_sup_eq]
    exact map_powRange (G := CurveIdeleGroup k F) (H := CurveIdeleClassGroup k F)
      (n := n) (QuotientGroup.mk' P) (QuotientGroup.mk'_surjective P)
  have hH : (P ⊔ H).map (QuotientGroup.mk' H) = (curvePrincipalIdeleModPow k F n).range := by
    have hH' : H.map (QuotientGroup.mk' H) = ⊥ :=
      (Subgroup.map_eq_bot_iff H).mpr (by rw [QuotientGroup.ker_mk'])
    rw [Subgroup.map_sup, hH', sup_bot_eq]
    exact curvePrincipalImage_eq_map.symm
  let classSide := (QuotientGroup.quotientMulEquivOfEq (G := CurveIdeleClassGroup k F)
      hP.symm).trans (QuotientGroup.quotientQuotientEquivQuotient P (P ⊔ H) le_sup_left)
  let ideleSide := (QuotientGroup.quotientMulEquivOfEq (G := CurveIdelesModPow k F n)
      hH.symm).trans (QuotientGroup.quotientQuotientEquivQuotient H (P ⊔ H) le_sup_right)
  exact classSide.trans ideleSide.symm

@[simp] theorem curveIdeleClassModPowEquiv_mk (a : CurveIdeleGroup k F) :
    curveIdeleClassModPowEquiv (n := n)
      ((a : CurveIdeleClassGroup k F) :
        CurveIdeleClassGroup k F ⧸ (powMonoidHom (α := CurveIdeleClassGroup k F) n).range) =
      QuotientGroup.mk' (curvePrincipalIdeleModPow k F n).range
        (QuotientGroup.mk' (powMonoidHom (α := CurveIdeleGroup k F) n).range a) :=
  rfl

end PowerClasses

section Pairing

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Finite k] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty)

/-- The local Hilbert pairing at a place, with values transported to the roots of unity of
`F`. -/
def curvePlaceHilbertPairing (v : AlgebraicCurve.Place k F) :
    (curvePlaceCompletion v)ˣ →* (curvePlaceCompletion v)ˣ →* rootsOfUnity n F :=
  let s := curvePlaceSteinbergSymbol hζ v
  MonoidHom.mk' (fun a => MonoidHom.mk' (s a) (s.map_mul_right a))
    (fun a b => MonoidHom.ext fun c => s.map_mul_left a b c)

/-- The local factor at `v` of the Hilbert pairing of two idèles. -/
def curveIdeleHilbertFactor (a b : CurveIdeleGroup k F) (v : AlgebraicCurve.Place k F) :
    rootsOfUnity n F :=
  curvePlaceSteinbergSymbol hζ v (curveIdeleComponent v a) (curveIdeleComponent v b)

/-- The local factors of the pairing are one outside finitely many places. -/
theorem curveIdeleHilbertFactor_hasFiniteMulSupport (a b : CurveIdeleGroup k F) :
    Function.HasFiniteMulSupport (curveIdeleHilbertFactor hζ a b) := by
  apply (eventually_cofinite (p := fun v => curveIdeleHilbertFactor hζ a b v = 1)).mp
  filter_upwards [eventually_curveIdeleComponent_mem_curvePlaceUnits a,
    eventually_curveIdeleComponent_mem_curvePlaceUnits b] with v ha hb
  exact curvePlaceSteinbergSymbol_units hζ v ha hb

/-- The idelic Hilbert pairing, the product over all places of the arithmetic local Hilbert
symbols. -/
def curveIdeleHilbertPairing :
    CurveIdeleGroup k F →* CurveIdeleGroup k F →* rootsOfUnity n F :=
  MonoidHom.mk' (fun a =>
    MonoidHom.mk' (fun b => ∏ᶠ v, curveIdeleHilbertFactor hζ a b v) (fun b c => by
      simpa only [curveIdeleHilbertFactor, map_mul, SteinbergSymbol.map_mul_right] using
        finprod_mul_distrib (curveIdeleHilbertFactor_hasFiniteMulSupport hζ a b)
          (curveIdeleHilbertFactor_hasFiniteMulSupport hζ a c)))
    (fun a b => MonoidHom.ext fun c => by
      change (∏ᶠ v, curveIdeleHilbertFactor hζ (a * b) c v) =
        (∏ᶠ v, curveIdeleHilbertFactor hζ a c v) * ∏ᶠ v, curveIdeleHilbertFactor hζ b c v
      simpa only [curveIdeleHilbertFactor, map_mul, SteinbergSymbol.map_mul_left] using
        finprod_mul_distrib (curveIdeleHilbertFactor_hasFiniteMulSupport hζ a c)
          (curveIdeleHilbertFactor_hasFiniteMulSupport hζ b c))

@[simp] theorem curveIdeleHilbertPairing_apply (a b : CurveIdeleGroup k F) :
    curveIdeleHilbertPairing hζ a b = ∏ᶠ v, curveIdeleHilbertFactor hζ a b v :=
  rfl

/-- The idelic pairing is skew-symmetric, since each factor is a Steinberg symbol. -/
theorem curveIdeleHilbertPairing_swap (a b : CurveIdeleGroup k F) :
    curveIdeleHilbertPairing hζ b a = (curveIdeleHilbertPairing hζ a b)⁻¹ := by
  rw [curveIdeleHilbertPairing_apply, curveIdeleHilbertPairing_apply, ← finprod_inv_distrib]
  exact congrArg finprod (funext fun v => (curvePlaceSteinbergSymbol hζ v).swap _ _)

/-- **Hilbert reciprocity**: the pairing of two principal idèles is trivial. -/
theorem curveIdeleHilbertPairing_curvePrincipalIdele (a b : Fˣ) :
    curveIdeleHilbertPairing hζ (curvePrincipalIdele k F a) (curvePrincipalIdele k F b) = 1 := by
  simpa only [curveIdeleHilbertPairing_apply, curveIdeleHilbertFactor,
    curveIdeleComponent_curvePrincipalIdele] using finprod_curvePlaceSteinbergSymbol hζ a b

/-- With the second idèle supported at one place, only that local factor contributes. -/
theorem curveIdeleHilbertPairing_curveSinglePlaceIdele (v : AlgebraicCurve.Place k F)
    (a : CurveIdeleGroup k F) (x : (curvePlaceCompletion v)ˣ) :
    curveIdeleHilbertPairing hζ a (curveSinglePlaceIdele v x) =
      curvePlaceSteinbergSymbol hζ v (curveIdeleComponent v a) x := by
  rw [curveIdeleHilbertPairing_apply, finprod_eq_single _ v]
  · simp only [curveIdeleHilbertFactor, curveIdeleComponent_curveSinglePlaceIdele_same]
  · intro w hw
    rw [curveIdeleHilbertFactor, curveIdeleComponent_curveSinglePlaceIdele_of_ne hw]
    exact (curvePlaceHilbertPairing hζ w (curveIdeleComponent w a)).map_one

private def quotientFirst {A G : Type*} [CommGroup A] [MulOneClass G]
    (h : A →* G →* rootsOfUnity n F) :
    (A ⧸ (powMonoidHom (α := A) n).range) →* G →* rootsOfUnity n F :=
  QuotientGroup.lift _ h <| by
    rintro _ ⟨a, rfl⟩
    apply MonoidHom.mem_ker.mpr
    change h (a ^ n) = 1
    rw [map_pow]
    ext1 b
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    exact Subtype.ext (h a b).property

/-- The local Hilbert pairing at a place on power classes, with values in `μₙ(F)`. -/
def curvePlaceHilbertPairingModPow (v : AlgebraicCurve.Place k F) :
    UnitsModPow (curvePlaceCompletion v) n →* UnitsModPow (curvePlaceCompletion v) n →*
      rootsOfUnity n F :=
  (quotientFirst (quotientFirst (curvePlaceHilbertPairing hζ v)).flip).flip

@[simp] theorem curvePlaceHilbertPairingModPow_mk (v : AlgebraicCurve.Place k F)
    (a b : (curvePlaceCompletion v)ˣ) :
    curvePlaceHilbertPairingModPow hζ v (a : UnitsModPow (curvePlaceCompletion v) n)
      (b : UnitsModPow (curvePlaceCompletion v) n) = curvePlaceSteinbergSymbol hζ v a b :=
  rfl

/-- The idelic Hilbert pairing on `𝔸ˣ/𝔸ˣⁿ` in both variables. -/
def curveIdeleHilbertPairingModPow :
    CurveIdelesModPow k F n →* CurveIdelesModPow k F n →* rootsOfUnity n F :=
  (quotientFirst (quotientFirst (curveIdeleHilbertPairing hζ)).flip).flip

@[simp] theorem curveIdeleHilbertPairingModPow_mk (a b : CurveIdeleGroup k F) :
    curveIdeleHilbertPairingModPow hζ (a : CurveIdelesModPow k F n)
      (b : CurveIdelesModPow k F n) = curveIdeleHilbertPairing hζ a b :=
  rfl

/-- Swapping two classes modulo powers inverts the value of the pairing. -/
theorem curveIdeleHilbertPairingModPow_swap (a b : CurveIdelesModPow k F n) :
    curveIdeleHilbertPairingModPow hζ b a = (curveIdeleHilbertPairingModPow hζ a b)⁻¹ := by
  induction a using QuotientGroup.induction_on with | _ a
  induction b using QuotientGroup.induction_on with | _ b
  exact curveIdeleHilbertPairing_swap hζ a b

/-- The pairing is trivial on pairs of classes in the principal image. -/
theorem curveIdeleHilbertPairingModPow_trivial
    (a b : (curvePrincipalIdeleModPow k F n).range) :
    curveIdeleHilbertPairingModPow hζ a.1 b.1 = 1 := by
  obtain ⟨a, a₀, rfl⟩ := a
  obtain ⟨b, b₀, rfl⟩ := b
  induction a₀ using QuotientGroup.induction_on with | _ a₀
  induction b₀ using QuotientGroup.induction_on with | _ b₀
  exact curveIdeleHilbertPairing_curvePrincipalIdele hζ a₀ b₀

/-- The pairing against a class supported at `v` is the local pairing at `v` on the component
classes. -/
theorem curveIdeleHilbertPairingModPow_singlePlace (v : AlgebraicCurve.Place k F)
    (a : CurveIdelesModPow k F n) (x : UnitsModPow (curvePlaceCompletion v) n) :
    curveIdeleHilbertPairingModPow hζ a (curveSinglePlaceIdeleModPow v x) =
      curvePlaceHilbertPairingModPow hζ v (curveIdeleComponentModPow v a) x := by
  induction a using QuotientGroup.induction_on with | _ a
  induction x using QuotientGroup.induction_on with | _ x
  exact curveIdeleHilbertPairing_curveSinglePlaceIdele hζ v a x

/-- Two classes inserted at a common place have their local Hilbert pairing. -/
@[simp] theorem curveIdeleHilbertPairingModPow_singlePlace_singlePlace
    (v : AlgebraicCurve.Place k F) (a b : UnitsModPow (curvePlaceCompletion v) n) :
    curveIdeleHilbertPairingModPow hζ (curveSinglePlaceIdeleModPow v a)
        (curveSinglePlaceIdeleModPow v b) =
      curvePlaceHilbertPairingModPow hζ v a b := by
  rw [curveIdeleHilbertPairingModPow_singlePlace, curveIdeleComponentModPow_singlePlace]

/-- A principal class paired against a single-place class gives the local symbol on the image
of the global power class and the given local class. -/
theorem curveIdeleHilbertPairingModPow_principal_singlePlace (v : AlgebraicCurve.Place k F)
    (a : UnitsModPow F n) (b : UnitsModPow (curvePlaceCompletion v) n) :
    curveIdeleHilbertPairingModPow hζ (curvePrincipalIdeleModPow k F n a)
        (curveSinglePlaceIdeleModPow v b) =
      curvePlaceHilbertPairingModPow hζ v (curvePrincipalPlaceModPow v a) b :=
  curveIdeleHilbertPairingModPow_singlePlace hζ v (curvePrincipalIdeleModPow k F n a) b

end Pairing

end Langlands.KTheory
