import Langlands.Endoscopy.Rigid.Global.AdelicComplex
import Langlands.Endoscopy.Rigid.Global.ResolutionEvaluation
import Langlands.Endoscopy.Rigid.Global.ResolutionLift
import Langlands.Endoscopy.Rigid.Global.FiniteLift

/-! # Restricting the adelic comparison to a local Galois group

Specializing the two-term resolution in Kaletha, *Global rigid inner forms*,
§3.5 and correcting by a compatible lift recovers a band-valued comparison.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.AdelicComplex

open Galois Resolution GeometricAdeles LevelPoints
open scoped TensorProduct

universe u

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (v : Place F) (S : Tower F)

local notation "D" => Gal(AlgebraicClosure (Completion v)/Completion v)
local notation "L" => AlgebraicClosure (Completion v)
local notation "K" => AlgebraicClosure F
local notation "Ā" => GeometricAdeles F

/-- Apply the chosen local evaluation to the values of all characters. -/
def evaluateLevel (i : Index F) : LevelPoints ι i Ā →* LevelPoints ι i L where
  toFun p := ofEval (fun φ => evaluateUnit ι v 1 (p.eval φ))
    (by rw [eval_zero, map_one]) (fun φ ψ => by rw [eval_add, map_mul])
  map_one' := LevelPoints.ext fun _ => map_one (evaluateUnit ι v 1)
  map_mul' p q := LevelPoints.ext fun φ => map_mul (evaluateUnit ι v 1) (p.eval φ) (q.eval φ)

/-- Evaluate an adelic band point at the chosen lift of `v`, then transport
back to the global geometric points via the embedding of algebraic closures. -/
def restrictBand : P ι Ā →* P ι K := (extendBand ι v).symm.toMonoidHom.comp
  { toFun := fun p => ⟨fun i => evaluateLevel ι v i (p.val i), fun i j h => by
      change evaluateLevel ι v i (transition ι Ā h (p.val j)) = _
      rw [p.property]⟩
    map_one' := Subtype.ext (funext fun i => map_one (evaluateLevel ι v i))
    map_mul' := fun p q => Subtype.ext (funext fun i => map_mul (evaluateLevel ι v i) (p.val i) (q.val i)) }

variable {ι v S}

theorem restrictBand_eval (p : P ι Ā) (i : Index F) (φ : M ι i) :
    (extendEquiv ι i v (proj ι i K (restrictBand ι v p))).eval φ =
      evaluateUnit ι v 1 ((proj ι i Ā p).eval φ) := by
  change (extendEquiv ι i v ((extendEquiv ι i v).symm (evaluateLevel ι v i (p.val i)))).eval φ = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem restrictBand_adelize (p : P ι K) : restrictBand ι v (adelizeBand ι p) = p := by
  refine Subtype.ext (funext fun i => (extendEquiv ι i v).injective (LevelPoints.ext fun φ => ?_))
  change (extendEquiv ι i v (proj ι i K (restrictBand ι v (adelizeBand ι p)))).eval φ = _
  rw [restrictBand_eval]
  apply Units.ext
  change evaluate ι v 1 (((p.val i).eval φ).val ⊗ₜ[F] (1 : Langlands.Global.Adeles F)) = _
  rw [evaluate_tmul, map_one, map_one, mul_one]
  rfl

variable (ι v S) in
/-- Local geometric realization of the band inside the first torus. -/
def localComponent (n : ℕ) : P ι K →* TPoints ι (S.stage n) L :=
  (embed ι (S.stage n) L).comp ((extendEquiv ι (S.stage n) v).toMonoidHom.comp
    (proj ι (S.stage n) K).toMonoidHom)

theorem localComponent_ext {p q : P ι K}
    (h : ∀ n, localComponent ι v S n p = localComponent ι v S n q) : p = q :=
  S.ext_points fun n => (extendEquiv ι (S.stage n) v).injective
    (embed_injective ι (S.stage n) L (h n))

theorem localComponent_smul (n : ℕ) (σ : D) (p : P ι K) :
    localComponent ι v S n (decomp ι v σ • p) = σ • localComponent ι v S n p :=
  local_embed_smul σ (proj ι (S.stage n) K p)

theorem specialize_component (n : ℕ) (p : P ι Ā) :
    Points.specialize ι v (component S ι n p) = localComponent ι v S n (restrictBand ι v p) := by
  apply Points.ext
  intro y
  exact (restrictBand_eval (v := v) p (S.stage n) (present ι _ y)).symm

namespace Change

variable {c d : AdelicBandCocycle ι} (w : Change (ofBand S c) (ofBand S d)) (v)

private def lift : IsogenyLift (S := S) (ι := ι) (fun n => Points.specialize ι v (w.u n)) :=
  IsogenyLift.ofCompatible _ fun m n h =>
    congrArg (Points.specialize ι v) (w.down_u m n h)

/-- Remove the coboundary of a compatible lift of the degree-zero component. -/
def corrected (n : ℕ) (σ : D) : TPoints ι (S.stage n) L :=
  Points.specialize ι v (w.t n (decomp ι v σ)) * (w.lift v).val n / (σ • (w.lift v).val n)

theorem continuous_corrected (n : ℕ) : Continuous (w.corrected v n) :=
  (((continuous_of_discreteTopology (f := Points.specialize ι v)).comp
    ((w.continuous_t n).comp (decomp ι v).continuous)).mul continuous_const).div'
      (continuous_id.smul continuous_const)

theorem down_corrected {m n : ℕ} (h : m ≤ n) (σ : D) :
    downT ι L (S.mono h) (w.corrected v n σ) = w.corrected v m σ := by
  unfold corrected
  rw [map_div, map_mul, local_downT_smul, (w.lift v).down m n h]
  exact congrArg (fun z => z * (w.lift v).val m / (σ • (w.lift v).val m))
    (congrArg (Points.specialize ι v) (w.down_t m n h (decomp ι v σ)))

theorem isogeny_corrected (n : ℕ) (σ : D) : isogeny ι (S.stage n) L (w.corrected v n σ) = 1 := by
  have e := w.second n (decomp ι v σ)
  change 1 * (decomp ι v σ • w.u n) = isogeny ι _ Ā (w.t n (decomp ι v σ)) * w.u n * 1 at e
  rw [one_mul, mul_one] at e
  rw [corrected, map_div, map_mul, local_isogeny_smul, (w.lift v).image, div_eq_one]
  have h := congrArg (Points.specialize ι v) e.symm
  rw [map_mul, specialize_U_smul] at h
  exact h

private def point (n : ℕ) (σ : D) : LevelPoints ι (S.stage n) L :=
  ((isogeny_eq_one_iff ι _ L _).mp (w.isogeny_corrected v n σ)).choose

private theorem embed_point (n : ℕ) (σ : D) : embed ι _ L (w.point v n σ) = w.corrected v n σ :=
  ((isogeny_eq_one_iff ι _ L _).mp (w.isogeny_corrected v n σ)).choose_spec

private def values (σ : D) : S.points ι L :=
  ⟨fun n => w.point v n σ, fun m n h => by
    apply embed_injective ι _ L
    rw [← downT_embed, embed_point, embed_point, w.down_corrected v h]⟩

/-- A continuous comparison on the local Galois group with values in the
geometric global band. -/
def cochain (σ : D) : P ι K := (extendBand ι v).symm ((S.restrict ι L).symm (w.values v σ))

theorem continuous_cochain : Continuous (w.cochain v) := by
  apply (extendBand ι v).symm.continuous.comp
  apply (S.restrict ι L).symm.continuous.comp
  suffices h : ∀ n, Continuous (w.point v n) from (continuous_pi h).subtype_mk _
  intro n
  rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_eventually_eq]
  intro σ
  have h := (IsLocallyConstant.iff_continuous _).mpr (w.continuous_corrected v n)
  filter_upwards [h.eventually_eq σ] with τ hτ
  apply embed_injective ι _ L
  rw [embed_point, embed_point, hτ]

theorem localComponent_cochain (n : ℕ) (σ : D) :
    localComponent ι v S n (w.cochain v σ) = w.corrected v n σ := by
  let a := (S.restrict ι L).symm (w.values v σ)
  let i := S.stage n
  change embed ι i L (extendEquiv ι i v ((extendEquiv ι i v).symm (a.val i))) = _
  rw [MulEquiv.apply_symm_apply]
  have e : a.val i = w.point v n σ := congrArg (fun p : S.points ι L => p.val n)
    ((S.restrict ι L).apply_symm_apply (w.values v σ))
  rw [e, embed_point]

private theorem correct_identity {A : Type*} [CommGroup A] {a b p q r : A}
    (h : a * r = p * q * b) (l m n : A) :
    a * (r * l / n) = p * l / m * (q * m / n) * b := by
  rw [← mul_div_assoc, ← mul_assoc, h, div_mul_div_comm]
  simp only [div_eq_mul_inv, mul_inv_rev]
  have e : p * l * (q * m) * (n⁻¹ * m⁻¹) * b = p * q * b * l * n⁻¹ * (m * m⁻¹) := by ac_rfl
  rw [e, mul_inv_cancel, mul_one]

theorem cochain_spec (σ τ : D) :
    restrictBand ι v (c.val (decomp ι v σ, decomp ι v τ)) * w.cochain v (σ * τ) =
      w.cochain v σ * (decomp ι v σ • w.cochain v τ) *
        restrictBand ι v (d.val (decomp ι v σ, decomp ι v τ)) := by
  apply localComponent_ext (v := v) (S := S)
  intro n
  simp only [map_mul, localComponent_smul, localComponent_cochain, ← specialize_component]
  have h := congrArg (Points.specialize ι v) (w.first n (decomp ι v σ) (decomp ι v τ))
  rw [map_mul, map_mul, map_mul, specialize_T_smul] at h
  simp only [corrected, map_mul, mul_smul, smul_div', smul_mul']
  exact correct_identity h _ _ _

end Change

end Langlands.Endoscopy.Rigid.Global.AdelicComplex
