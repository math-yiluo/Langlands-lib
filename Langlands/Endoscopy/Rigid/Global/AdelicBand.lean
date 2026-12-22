import Langlands.Endoscopy.Rigid.Global.Band
import Langlands.Global.Adelic
import Mathlib.RingTheory.TensorProduct.Maps

/-! # The geometric adeles and the global rigid band

Kaletha, *Global rigid inner forms*, §3.5. We form the tensor product with
the full adele ring before taking the inverse limit of point groups.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois
open scoped TensorProduct

universe u

/-- The coefficient ring `F̄ ⊗[F] 𝔸_F` of the adelic comparison. -/
abbrev GeometricAdeles (F : Type u) [Field F] [NumberField F] :=
  AlgebraicClosure F ⊗[F] Langlands.Global.Adeles F

variable {F : Type u} [Field F] [NumberField F]

namespace GeometricAdeles

/-- The absolute Galois group acts on the first tensor factor. -/
def act (σ : Gal(AlgebraicClosure F/F)) : GeometricAdeles F →ₐ[F] GeometricAdeles F :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F _)

theorem act_tmul (σ : Gal(AlgebraicClosure F/F)) (a : AlgebraicClosure F)
    (b : Langlands.Global.Adeles F) : act σ (a ⊗ₜ[F] b) = σ a ⊗ₜ[F] b := rfl

theorem act_one (x : GeometricAdeles F) : act (1 : Gal(AlgebraicClosure F/F)) x = x := by
  change Algebra.TensorProduct.map (AlgHom.id F (AlgebraicClosure F)) (AlgHom.id F _) x = x
  rw [Algebra.TensorProduct.map_id]
  rfl

theorem act_mul (σ τ : Gal(AlgebraicClosure F/F)) (x : GeometricAdeles F) :
    act (σ * τ) x = act σ (act τ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Every tensor is fixed by some open subgroup, even though adeles themselves
can have infinitely many nonzero components. -/
theorem exists_fixer (x : GeometricAdeles F) :
    ∃ H : OpenSubgroup Gal(AlgebraicClosure F/F), ∀ σ ∈ H, act σ x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨⟨MulAction.stabilizer _ a, stabilizer_isOpen_of_isIntegral (K := F) a⟩, fun σ hσ => ?_⟩
    rw [act_tmul, show σ a = a from hσ]
  | add x y hx hy =>
    obtain ⟨H, hH⟩ := hx
    obtain ⟨K, hK⟩ := hy
    refine ⟨H ⊓ K, fun σ hσ => ?_⟩
    rw [map_add, hH σ hσ.1, hK σ hσ.2]

/-- The induced action on units. -/
def actUnits (σ : Gal(AlgebraicClosure F/F)) : (GeometricAdeles F)ˣ →* (GeometricAdeles F)ˣ :=
  Units.map (act σ).toMonoidHom

theorem actUnits_one (a : (GeometricAdeles F)ˣ) :
    actUnits (1 : Gal(AlgebraicClosure F/F)) a = a := Units.ext (act_one a.val)

theorem actUnits_mul (σ τ : Gal(AlgebraicClosure F/F)) (a : (GeometricAdeles F)ˣ) :
    actUnits (σ * τ) a = actUnits σ (actUnits τ a) := Units.ext (act_mul σ τ a.val)

/-- The principal embedding on coefficients. -/
def principal : (AlgebraicClosure F)ˣ →* (GeometricAdeles F)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F] GeometricAdeles F).toMonoidHom

theorem principal_smul (σ : Gal(AlgebraicClosure F/F)) (a : (AlgebraicClosure F)ˣ) :
    principal (σ • a) = actUnits σ (principal a) := Units.ext rfl

end GeometricAdeles

open GeometricAdeles

variable (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

namespace LevelPoints

instance : MulDistribMulAction Gal(AlgebraicClosure F/F) (LevelPoints ι i (GeometricAdeles F)) where
  smul σ p := ofEval (fun φ => actUnits σ (p.eval (σ⁻¹ • φ)))
    (by rw [smul_zero, eval_zero, map_one])
    (fun φ ψ => by rw [smul_add, eval_add, map_mul])
  one_smul p := by
    apply LevelPoints.ext
    intro φ
    change actUnits (1 : Gal(AlgebraicClosure F/F)) (p.eval ((1 : Gal(AlgebraicClosure F/F))⁻¹ • φ)) = _
    rw [inv_one, one_smul, actUnits_one]
  mul_smul σ τ p := by
    apply LevelPoints.ext
    intro φ
    change actUnits (σ * τ) (p.eval ((σ * τ)⁻¹ • φ)) = actUnits σ (actUnits τ (p.eval (τ⁻¹ • σ⁻¹ • φ)))
    rw [mul_inv_rev, mul_smul, actUnits_mul]
  smul_mul σ p q := LevelPoints.ext fun φ =>
    map_mul (actUnits σ) (p.eval (σ⁻¹ • φ)) (q.eval (σ⁻¹ • φ))
  smul_one σ := LevelPoints.ext fun _ => map_one (actUnits σ)

/-- Principal points of the finite band over the geometric adeles. -/
def adelize : LevelPoints ι i (AlgebraicClosure F) →* LevelPoints ι i (GeometricAdeles F) where
  toFun p := ofEval (fun φ => principal (p.eval φ))
    (by rw [eval_zero, map_one]) (fun φ ψ => by rw [eval_add, map_mul])
  map_one' := LevelPoints.ext fun _ => map_one principal
  map_mul' p q := LevelPoints.ext fun φ => map_mul principal (p.eval φ) (q.eval φ)

variable {ι i} {j : Index F}

theorem adelic_smul_eval (σ : Gal(AlgebraicClosure F/F)) (p : LevelPoints ι i (GeometricAdeles F))
    (φ : M ι i) : (σ • p).eval φ = actUnits σ (p.eval (σ⁻¹ • φ)) := rfl

theorem adelize_smul (σ : Gal(AlgebraicClosure F/F)) (p : LevelPoints ι i (AlgebraicClosure F)) :
    adelize ι i (σ • p) = σ • adelize ι i p :=
  LevelPoints.ext fun φ => principal_smul σ (p.eval (σ⁻¹ • φ))

theorem adelic_transition_smul (h : i ≤ j) (σ : Gal(AlgebraicClosure F/F))
    (p : LevelPoints ι j (GeometricAdeles F)) :
    transition ι _ h (σ • p) = σ • transition ι _ h p := by
  apply LevelPoints.ext
  intro φ
  rw [transition_eval, adelic_smul_eval, adelic_smul_eval, transition_eval, inflate_smul]

theorem transition_adelize (h : i ≤ j) (p : LevelPoints ι j (AlgebraicClosure F)) :
    transition ι _ h (adelize ι j p) = adelize ι i (transition ι _ h p) := rfl

instance : ContinuousSMul Gal(AlgebraicClosure F/F) (LevelPoints ι i (GeometricAdeles F)) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro p
  choose H hH using fun φ : M ι i => exists_fixer (p.eval φ).val
  let D := i.level.subgroup.toSubgroup ⊓ ⨅ φ, (H φ).toSubgroup
  have hD : IsOpen (D : Set Gal(AlgebraicClosure F/F)) := by
    unfold D
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact i.level.subgroup.toOpenSubgroup.isOpen.inter (isOpen_iInter_of_finite fun φ => (H φ).isOpen)
  refine Subgroup.isOpen_mono (H₁ := D) ?_ hD
  intro σ hσ
  change σ • p = p
  apply LevelPoints.ext
  intro φ
  have he : σ⁻¹ • φ = φ := by
    ext v θ
    rw [M.smul_val, inv_inv]
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective θ
    change φ.val v ((σ : i.level.Quot) * (τ : i.level.Quot)) = _
    rw [(QuotientGroup.eq_one_iff σ).mpr hσ.1, one_mul]
  rw [adelic_smul_eval, he]
  exact Units.ext (hH φ σ (Subgroup.mem_iInf.mp hσ.2 φ))

end LevelPoints

open LevelPoints

instance : MulDistribMulAction Gal(AlgebraicClosure F/F) (P ι (GeometricAdeles F)) where
  smul σ p := ⟨fun i => σ • p.val i, fun i j h => by rw [adelic_transition_smul, p.property]⟩
  one_smul p := Subtype.ext (funext fun i => one_smul _ (p.val i))
  mul_smul σ τ p := Subtype.ext (funext fun i => mul_smul σ τ (p.val i))
  smul_mul σ p q := Subtype.ext (funext fun i => smul_mul' σ (p.val i) (q.val i))
  smul_one σ := Subtype.ext (funext fun _ => smul_one σ)

instance : ContinuousSMul Gal(AlgebraicClosure F/F) (P ι (GeometricAdeles F)) :=
  ⟨(continuous_pi fun i => continuous_fst.smul
    ((proj ι i (GeometricAdeles F)).continuous.comp continuous_snd)).subtype_mk _⟩

/-- The continuous map from global to adelic coefficients of the rigid band. -/
def adelizeBand : P ι (AlgebraicClosure F) →ₜ* P ι (GeometricAdeles F) where
  toFun p := ⟨fun i => adelize ι i (p.val i), fun i j h => by rw [transition_adelize, p.property]⟩
  map_one' := Subtype.ext (funext fun i => map_one (adelize ι i))
  map_mul' p q := Subtype.ext (funext fun i => map_mul (adelize ι i) (p.val i) (q.val i))
  continuous_toFun := (continuous_pi fun i =>
    (continuous_of_discreteTopology (f := adelize ι i)).comp (proj ι i _).continuous).subtype_mk _

variable {ι i}

theorem proj_adelic_smul (σ : Gal(AlgebraicClosure F/F)) (p : P ι (GeometricAdeles F)) :
    proj ι i _ (σ • p) = σ • proj ι i _ p := rfl

theorem proj_adelizeBand (p : P ι (AlgebraicClosure F)) :
    proj ι i _ (adelizeBand ι p) = adelize ι i (proj ι i _ p) := rfl

theorem adelizeBand_smul (σ : Gal(AlgebraicClosure F/F)) (p : P ι (AlgebraicClosure F)) :
    adelizeBand ι (σ • p) = σ • adelizeBand ι p :=
  Subtype.ext (funext fun i => adelize_smul σ (p.val i))

end Langlands.Endoscopy.Rigid.Global
