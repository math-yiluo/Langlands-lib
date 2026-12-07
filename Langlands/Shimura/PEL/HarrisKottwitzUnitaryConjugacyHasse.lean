import Langlands.Algebra.BaseChangeCentralizerUnits
import Langlands.Algebra.CentralSimple.NumberFieldLandherr
import Langlands.GroupScheme.Rational.NumberFieldWeilCocycleTransfer
import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeCentralizerAlgebra
import Langlands.Shimura.Unitary.UnitaryOrdinaryConjugacy

/-! # Local-global unitary conjugacy for rational Harris similitudes -/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Global CentralDivision CentralSimple GroupScheme.Quaternionic TraceFormula

section TensorTransfer

variable {K L R T B : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [Algebra L T]
  [IsScalarTower K L T] [Ring B] [Algebra K B] [Algebra L B] [IsScalarTower K L B]

/-- Change coefficients and impose the additional balancing relations over the larger field. -/
private def tensorTransfer (f : R →ₐ[K] T) : R ⊗[K] B →ₐ[K] T ⊗[L] B :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft : T →ₐ[K] T ⊗[L] B).comp f)
    ((Algebra.TensorProduct.includeRight : B →ₐ[L] T ⊗[L] B).restrictScalars K)
    (fun r b => (Commute.one_right (f r)).tmul (Commute.one_left b))

@[simp] private theorem tensorTransfer_tmul (f : R →ₐ[K] T) (r : R) (b : B) :
    tensorTransfer f (r ⊗ₜ[K] b) = f r ⊗ₜ[L] b := by
  change (f r ⊗ₜ[L] (1 : B)) * ((1 : T) ⊗ₜ[L] b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem tensorTransfer_involution (f : R →ₐ[K] T)
    (τ₀ : FirstKindInvolution K B) (τ : FirstKindInvolution L B)
    (hτ : ∀ b : B, τ₀ b = τ b) (z : R ⊗[K] B) :
    tensorTransfer f (τ₀.baseChange R z) = τ.baseChange T (tensorTransfer f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r b => simp [hτ]
  | add x y hx hy => simp [hx, hy]

end TensorTransfer

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (γ : D.rationalInvolution.similitudes) (hD : D.IsDivision)

local notation "g" => D.rationalInvolution.underlyingUnit γ
local notation "σ" => D.involution
local notation "S" => D.similitudeSubfield γ
local notation "S₀" => D.similitudeSubfieldFixed γ hD
local notation "B" => D.similitudeCentralizerAlgebra γ hD
local notation "τ" => D.similitudeCentralizerInvolution γ hD

private local instance : Algebra E S := D.similitudeSubfieldBaseAlgebra γ
private local instance : IsScalarTower E F S :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
private local instance : Algebra E B := ((B).restrictScalars E).algebra
private local instance : Algebra S₀ B := D.similitudeCentralizerFixedAlgebra γ hD

private theorem centralizer_restrictScalars :
    (B).restrictScalars E = Subalgebra.centralizer E {(g : A)} := by
  ext b
  rw [Subalgebra.mem_restrictScalars, D.mem_similitudeCentralizerAlgebra_iff_commute γ hD]
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  rfl

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A locally split symmetric unit of the similitude centralizer is a Gram value in that
centralizer. The local equations may be given at the places of the original totally real field. -/
private theorem exists_centralizerNorm_of_local
    (y : Bˣ) (hy : τ (y : B) = y)
    (hlocal : ∀ v : Place E,
      ∃ c : (placeCompletion E v ⊗[E] A)ˣ,
        Commute c (extendUnit (placeCompletion E v) g) ∧
        ((σ).baseChange (placeCompletion E v)).leftGram c =
          extendUnit (placeCompletion E v) (Units.map (B).val.toMonoidHom y)) :
    ∃ c : Bˣ, (y : B) = c * τ c := by
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeCentralizerGeneratedAlgebra γ hD
  let := D.finite
  let := D.central
  let := D.divisionRingOfIsDivision hD
  let : Module.Free S₀ S := Module.Free.of_divisionRing S₀ S
  let : Algebra.IsQuadraticExtension S₀ S := ⟨D.similitudeSubfieldFixed_finrank γ hD⟩
  let scalarTower : IsScalarTower S₀ S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower E S₀ B := IsScalarTower.of_algebraMap_eq fun x => by
    apply Subtype.ext
    change (algebraMap E A) x = (algebraMap F A) ((algebraMap E F) x)
    exact IsScalarTower.algebraMap_apply E F A x
  let : FiniteDimensional S B := finiteDimensional_divisionSubfieldCentralizer (S).val
  let : Algebra.IsCentral S B := isCentral_divisionSubfieldCentralizer (S).val
  let : IsSimpleRing B := isSimpleRing_divisionSubfieldCentralizer (S).val
  let : FiniteDimensional E S := Module.Finite.trans F S
  let : NumberField S₀ := NumberField.of_module_finite E S₀
  let τ₀ : FirstKindInvolution E B :=
    { toLinearMap :=
        { toFun := τ
          map_add' := (τ).map_add
          map_smul' := fun x b => Subtype.ext ((σ).linear.map_smul x (b : A)) }
      map_one' := (τ).map_one
      map_mul' := (τ).map_mul
      involutive' := (τ).apply_apply }
  refine @numberFieldLandherr S₀ S B _ _ _ _ _ _ _ _ _ scalarTower _ _ _
    τ (D.similitudeCentralizerInvolution_algebraMap γ hD) y hy ?_
  intro w
  let v := restrictPlace E S₀ w
  let R := placeCompletion E v
  let T := placeCompletion S₀ w
  let : Algebra E T := Algebra.compHom T (algebraMap E S₀)
  let : IsScalarTower E S₀ T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : R →ₐ[E] T :=
    { placeCompletionExtension E S₀ w with
      commutes' := placeCompletionExtension_algebraMap E S₀ w }
  obtain ⟨c, hc, hcy⟩ := hlocal v
  let j : B →ₐ[E] A := ((B).restrictScalars E).val
  let J : R ⊗[E] B →ₐ[R] R ⊗[E] A := Algebra.TensorProduct.lTensor R j
  let e := ((B).restrictScalars E).equivOfEq _ (D.centralizer_restrictScalars γ hD)
  let eR : R ⊗[E] B ≃ₐ[R] R ⊗[E] Subalgebra.centralizer E {(g : A)} :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e
  let u := (Units.mapEquiv eR.toRingEquiv.toMulEquiv).trans
    (baseChangeElementCentralizerUnits R g)
  let b := u.symm ⟨c, Subgroup.mem_centralizer_singleton_iff.mpr hc.eq⟩
  let J₀ : R ⊗[E] Subalgebra.centralizer E {(g : A)} →ₐ[R] R ⊗[E] A :=
    Algebra.TensorProduct.lTensor R (Subalgebra.centralizer E {(g : A)}).val
  have hJe (z : R ⊗[E] B) : J₀ (eR z) = J z := by
    suffices J₀.comp eR.toAlgHom = J from DFunLike.congr_fun this z
    apply Algebra.TensorProduct.ext'
    intro r a
    rfl
  have hb : J (b : R ⊗[E] B) = (c : R ⊗[E] A) := by
    have hu := congrArg Subtype.val (u.apply_symm_apply
      ⟨c, Subgroup.mem_centralizer_singleton_iff.mpr hc.eq⟩)
    change (baseChangeElementCentralizerUnits R g
      (Units.mapEquiv eR.toRingEquiv.toMulEquiv b)).val = c at hu
    rw [baseChangeElementCentralizerUnits_val] at hu
    have hv := congrArg Units.val hu
    change J₀ (eR (b : R ⊗[E] B)) = (c : R ⊗[E] A) at hv
    exact (hJe _).symm.trans hv
  have hJinj : Function.Injective J := by
    intro x z hx
    apply eR.injective
    apply (baseChangeElementCentralizer R (g : A)).injective
    apply Subtype.ext
    change J₀ (eR x) = J₀ (eR z)
    rwa [hJe, hJe]
  have hJτ (z : R ⊗[E] B) :
      J (τ₀.baseChange R z) = (σ).baseChange R (J z) := by
    induction z using TensorProduct.inductionOn with
    | tmul r a => rfl
    | add x z hx hz => simp only [map_add, hx, hz]
  have hn : (1 : R) ⊗ₜ[E] (y : B) = (b : R ⊗[E] B) * τ₀.baseChange R b := by
    apply hJinj
    rw [map_mul, hJτ, hb]
    exact (congrArg Units.val hcy).symm
  let transfer : R ⊗[E] B →ₐ[E] T ⊗[S₀] B := tensorTransfer f
  refine ⟨Units.map transfer.toMonoidHom b, ?_⟩
  have h := congrArg transfer hn
  dsimp only [transfer] at h
  rw [tensorTransfer_tmul, map_one, map_mul, tensorTransfer_involution f τ₀ τ (fun _ => rfl)] at h
  exact h

include hD in
/-- In the division case, conjugacy by unitary elements at every completion descends to
rational unitary conjugacy within the ambient conjugacy class of a rational similitude,
provided the Gram value of the ambient conjugator centralizes the similitude. -/
theorem isUnitaryConj_of_isUnitaryConjAtEveryPlace
    (a : Aˣ) (ha : Commute ((σ).leftGram a) g)
    (hlocal : ∀ v : Place E,
      IsTwistedConjugate ((σ).baseChange (placeCompletion E v)).unitary (MonoidHom.id _)
        (extendUnit (placeCompletion E v) g)
        (extendUnit (placeCompletion E v) (a⁻¹ * g * a))) :
    IsTwistedConjugate (σ).unitary (MonoidHom.id Aˣ) g (a⁻¹ * g * a) := by
  let m := (σ).leftGram a
  have hm {x : Aˣ} (hx : Commute x g) : (x : A) ∈ B :=
    (D.mem_similitudeCentralizerAlgebra_iff_commute γ hD).mpr
      (congrArg Units.val hx.eq.symm)
  let y : Bˣ :=
    { val := ⟨m, hm ha⟩
      inv := ⟨(m⁻¹ : Aˣ), hm ha.inv_left⟩
      val_inv := Subtype.ext m.mul_inv
      inv_val := Subtype.ext m.inv_mul }
  have hy : τ (y : B) = y := Subtype.ext (congrArg Units.val ((σ).units_leftGram a))
  have hloc (v : Place E) :
      ∃ c : (placeCompletion E v ⊗[E] A)ˣ,
        Commute c (extendUnit (placeCompletion E v) g) ∧
        ((σ).baseChange (placeCompletion E v)).leftGram c =
          extendUnit (placeCompletion E v) (Units.map (B).val.toMonoidHom y) := by
    let R := placeCompletion E v
    let gR := extendUnit (F := E) R g
    let aR := extendUnit (F := E) R a
    let σR := (σ).baseChange R
    have hv' : IsTwistedConjugate σR.unitary (MonoidHom.id _)
        (1⁻¹ * gR * 1) (aR⁻¹ * gR * aR) := by
      simpa only [gR, aR, extendUnit, map_mul, map_inv, inv_one, one_mul, mul_one] using hlocal v
    obtain ⟨c, hc, h⟩ := (σR.unitaryConjugate_iff_leftGram_congr gR 1 aR).mp hv'
    have hmR : σR.leftGram aR = extendUnit R m := by
      apply Units.ext
      change ((1 : R) ⊗ₜ[E] (a : A)) * σR ((1 : R) ⊗ₜ[E] (a : A)) =
        (1 : R) ⊗ₜ[E] ((a : A) * σ a)
      simp [σR, Algebra.TensorProduct.tmul_mul_tmul]
    refine ⟨c, hc, ?_⟩
    change σR.leftGram c = extendUnit R m
    rw [← hmR, h]
    simp only [AlgebraInvolution.leftGram, AlgebraInvolution.units_one, mul_one]
  obtain ⟨c, hc⟩ := D.exists_centralizerNorm_of_local γ hD y hy hloc
  let d := Units.map (B).val.toMonoidHom c
  have hdc : Commute d g := by
    apply Units.ext
    exact ((D.mem_similitudeCentralizerAlgebra_iff_commute γ hD).mp c.val.property).eq.symm
  have hnorm : (σ).leftGram a = (σ).leftGram d := by
    apply Units.ext
    exact congrArg Subtype.val hc
  have h := ((σ).unitaryConjugate_iff_leftGram_congr g 1 a).mpr
    ⟨d, hdc, by simpa only [AlgebraInvolution.leftGram, AlgebraInvolution.units_one, mul_one]
      using hnorm⟩
  simpa only [inv_one, one_mul, mul_one] using h

end Langlands.Shimura.CentralSimpleUnitaryData
