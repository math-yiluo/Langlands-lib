import Langlands.Endoscopy.EllipticSL2.RealProductGlobalComparison
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! # Principal product for the modulus of the quadratic norm -/

noncomputable section
open scoped QuadraticAlgebra ContDiff
open Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false

section Local
variable {F L : Type} [Field F] [Field L] (f : F →+* L) {d : F}

def extendUnit (f : F →+* L) (d : F) : (Extension d)ˣ →* (Extension (f d))ˣ :=
  Units.map (mapExtension f d).toMonoidHom

theorem extendUnit_star (x : (Extension d)ˣ) :
    extendUnit f d (star x) = star (extendUnit f d x) := by
  apply Units.ext
  change mapExtension f d (star x.val) = star (mapExtension f d x.val)
  ext <;> simp [mapExtension]

theorem mapTorus_hilbertMap (x : (Extension d)ˣ) :
    mapTorus f d (hilbertMap d x) = hilbertMap (f d) (extendUnit f d x) := by
  apply Subtype.ext
  change extendUnit f d (x / star x) = extendUnit f d x / star (extendUnit f d x)
  rw [map_div, extendUnit_star]

/-- The absolute value of the relative norm, also defined in the split case. -/
def modulus {B : Type} [NormedField B] (e : B) : (Extension e)ˣ →* ℂˣ :=
  Units.map (Complex.ofRealHom.toMonoidHom.comp
    ((normHom : B →*₀ ℝ).toMonoidHom.comp (Algebra.norm B (S := Extension e))))

theorem modulus_apply {B : Type} [NormedField B] {e : B} (x : (Extension e)ˣ) :
    (modulus e x : ℂ) = (‖Algebra.norm B x.val‖ : ℂ) := rfl

theorem modulus_smooth (e : ℝ) [Fact (¬ IsSquare e)] :
    (fun y => (modulus e y : ℂ)) ∈ smoothUnits e := by
  refine ⟨fun p => ((⟨p.1, p.2⟩ : Extension e).norm : ℂ), ?_, ?_⟩
  · have hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : Extension e).norm) := by
      simp only [QuadraticAlgebra.norm_def]
      fun_prop
    exact (Complex.ofRealCLM.contDiff.comp hg).contDiffOn
  · intro y
    have hy : Units.map (Algebra.norm ℝ (S := Extension e)) y ∈
        (Units.map (Algebra.norm ℝ (S := Extension e))).range := ⟨y, rfl⟩
    rw [real_norm_range, Units.mem_posSubgroup] at hy
    change 0 < Algebra.norm ℝ y.val at hy
    change (modulus e y : ℂ) = (y.val.norm : ℂ)
    rw [modulus_apply, Real.norm_eq_abs, abs_of_pos hy, norm_eq]

end Local

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) {d : K}

/-- Local pairs on the canonical section attached to the same global extension unit. -/
def principalPairs (x : (Extension d)ˣ) : Pairs (radicands r d) :=
  fun i => auxiliarySection _ (extendUnit (embedding r i) d x)

def finiteModulus (x : (Extension d)ˣ) (v : FinitePlace K) : ℂˣ :=
  modulus _ (extendUnit (algebraMap K (FiniteCompletion K v)) d x)

theorem finiteModulus_apply (x : (Extension d)ˣ) (v : FinitePlace K) :
    (finiteModulus x v : ℂ) =
      (NumberField.FinitePlace.equivHeightOneSpectrum.symm v (Algebra.norm K x.val) : ℂ) := by
  rw [finiteModulus, modulus_apply, NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply]
  change (‖Algebra.norm _ (mapExtension _ _ x.val)‖ : ℂ) = _
  rw [norm_mapExtension]
  rfl

omit [NumberField K] in
theorem norm_ne_zero (x : (Extension d)ˣ) : Algebra.norm K x.val ≠ 0 :=
  (Units.map (Algebra.norm K (S := Extension d)) x).ne_zero

theorem finiteModulus_support (x : (Extension d)ˣ) : (finiteModulus x).HasFiniteMulSupport := by
  have hf := (NumberField.FinitePlace.hasFiniteMulSupport (norm_ne_zero x)).preimage
    (NumberField.FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  refine hf.subset fun v hv => ?_
  change finiteModulus x v ≠ 1 at hv
  change NumberField.FinitePlace.equivHeightOneSpectrum.symm v (Algebra.norm K x.val) ≠ 1
  exact fun h => hv (Units.ext (by rw [finiteModulus_apply, h, Complex.ofReal_one, Units.val_one]))

variable [Fintype I] [∀ i, Fact (¬ IsSquare (radicands r d i))]

omit [Fintype I] in
theorem principalPairs_project (x : (Extension d)ˣ) :
    project (genuine _) (roots (principalPairs r x)) = atReal r (hilbertMap d x) := by
  funext i
  exact (mapTorus_hilbertMap (embedding r i) x).symm

theorem principalPairs_character (x : (Extension d)ˣ) :
    (character (fun i => modulus (radicands r d i)) (principalPairs r x) : ℂ) =
      ((∏ i, (r i).val (Algebra.norm K x.val)) : ℝ) := by
  change ((∏ i, auxiliaryMu (modulus (radicands r d i))
    (localStatement.2.1 _).1 (principalPairs r x i) : ℂˣ) : ℂ) = _
  rw [Units.coe_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  erw [principalPairs, auxiliaryMu_section (modulus (radicands r d i))
    (localStatement.2.1 _).1, modulus_apply]
  change (‖Algebra.norm ℝ (mapExtension (embedding r i) d x.val)‖ : ℂ) = _
  rw [norm_mapExtension, embedding, NumberField.InfinitePlace.norm_embedding_of_isReal]

variable (hr : Function.Surjective (fun i => (r i).val))

include hr in
/-- If the chosen real places exhaust infinity, the principal comparison factors cancel. -/
theorem principal_product (x : (Extension d)ˣ) :
    (∏ᶠ v, finiteModulus x v) * character (fun i => modulus (radicands r d i))
      (principalPairs r x) = 1 := by
  classical
  let N := Algebra.norm K x.val
  let e : I ≃ NumberField.InfinitePlace K := Equiv.ofBijective (fun i => (r i).val)
    ⟨fun _ _ h => r.injective (Subtype.ext h), hr⟩
  have he : (∏ i, (r i).val N) = ∏ v : NumberField.InfinitePlace K, v N ^ v.mult := by
    rw [← Equiv.prod_comp e (fun v => v N ^ v.mult)]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (r i).val N = (r i).val N ^ (r i).val.mult
    rw [(r i).property.mult_eq_one, pow_one]
  let V := fun v : FinitePlace K => NumberField.FinitePlace.equivHeightOneSpectrum.symm v N
  have hV : V.HasFiniteMulSupport := by
    change (Function.mulSupport ((fun v : NumberField.FinitePlace K => v N) ∘
      NumberField.FinitePlace.equivHeightOneSpectrum.symm)).Finite
    rw [Function.mulSupport_comp_eq_preimage]
    exact (NumberField.FinitePlace.hasFiniteMulSupport (norm_ne_zero x)).preimage
      (Equiv.injective _).injOn
  have hf : ((∏ᶠ v, finiteModulus x v : ℂˣ) : ℂ) = ((∏ᶠ v, V v : ℝ) : ℂ) := by
    exact (map_finprod (Units.coeHom ℂ) (finiteModulus_support x)).trans
      ((finprod_congr (finiteModulus_apply x)).trans (map_finprod Complex.ofRealHom hV).symm)
  have hv : (∏ᶠ v, V v) = ∏ᶠ v : NumberField.FinitePlace K, v N :=
    finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : NumberField.FinitePlace K => v N)
  apply Units.ext
  rw [Units.val_mul, hf, principalPairs_character, hv, ← Complex.ofReal_mul,
    he, mul_comm, NumberField.prod_abs_eq_one (norm_ne_zero x), Complex.ofReal_one, Units.val_one]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
