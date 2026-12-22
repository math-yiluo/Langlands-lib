import Langlands.Endoscopy.Rigid.Global.AdelicBand
import Langlands.Endoscopy.Rigid.Global.ResolutionPoints

/-! # Galois action on the adelic resolution of the rigid band

The two discrete modules of tori used in Kaletha, *Global rigid inner forms*,
§3.5, after (3.17). The action on each point uses both the action on the
lattice and that on the geometric adeles.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Resolution

open Galois GeometricAdeles

universe u

variable {F : Type u} [Field F] [NumberField F]

namespace Points

variable {L : Type u} [AddCommGroup L]
  (ρ : Gal(AlgebraicClosure F/F) →* Module.End ℤ L)

private def translate (σ : Gal(AlgebraicClosure F/F)) (p : Points L (GeometricAdeles F)) :
    Points L (GeometricAdeles F) :=
  (actUnits σ).comp (show Multiplicative L →* (GeometricAdeles F)ˣ from pull _ (ρ σ⁻¹) p)

/-- The diagonal action on the dual of a Galois lattice with adelic coefficients. -/
@[instance_reducible] def adelicAction :
    MulDistribMulAction Gal(AlgebraicClosure F/F) (Points L (GeometricAdeles F)) where
  smul := translate ρ
  one_smul p := by
    apply Points.ext
    intro a
    change actUnits (1 : Gal(AlgebraicClosure F/F)) (p.eval (ρ 1⁻¹ a)) = p.eval a
    rw [inv_one, map_one, Module.End.one_apply, actUnits_one]
  mul_smul σ τ p := by
    apply Points.ext
    intro a
    change actUnits (σ * τ) (p.eval (ρ (σ * τ)⁻¹ a)) =
      actUnits σ (actUnits τ (p.eval (ρ τ⁻¹ (ρ σ⁻¹ a))))
    rw [mul_inv_rev, map_mul, Module.End.mul_apply, actUnits_mul]
  smul_mul σ p q := Points.ext fun a =>
    map_mul (actUnits σ) (p.eval (ρ σ⁻¹ a)) (q.eval (ρ σ⁻¹ a))
  smul_one σ := Points.ext fun _ => map_one (actUnits σ)

private theorem ext_basis {I : Type*} (b : Module.Basis I ℤ L)
    {p q : Points L (GeometricAdeles F)} (h : ∀ a, p.eval (b a) = q.eval (b a)) : p = q := by
  let lin (r : Points L (GeometricAdeles F)) :=
    (MonoidHom.toAdditiveRight (show Multiplicative L →* (GeometricAdeles F)ˣ from r)).toIntLinearMap
  have e : lin p = lin q := b.ext fun a => congrArg Additive.ofMul (h a)
  exact Points.ext fun x => congrArg Additive.toMul (LinearMap.congr_fun e x)

/-- A finite basis suffices to control the stabilizer of a point. -/
theorem continuous_adelicAction [Module.Finite ℤ L] [Module.Free ℤ L]
    (K : OpenSubgroup Gal(AlgebraicClosure F/F)) (hK : ∀ σ ∈ K, ρ σ = 1) :
    letI := adelicAction ρ
    ContinuousSMul Gal(AlgebraicClosure F/F) (Points L (GeometricAdeles F)) := by
  let := adelicAction ρ
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro p
  let b := Module.Free.chooseBasis ℤ L
  choose H hH using fun a => exists_fixer (p.eval (b a)).val
  let D := K.toSubgroup ⊓ ⨅ a, (H a).toSubgroup
  have hD : IsOpen (D : Set Gal(AlgebraicClosure F/F)) := by
    unfold D
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact K.isOpen.inter (isOpen_iInter_of_finite fun a => (H a).isOpen)
  refine Subgroup.isOpen_mono (H₁ := D) ?_ hD
  intro σ hσ
  change σ • p = p
  apply ext_basis b
  intro a
  change actUnits σ (p.eval (ρ σ⁻¹ (b a))) = p.eval (b a)
  rw [hK _ (K.inv_mem hσ.1), Module.End.one_apply]
  exact Units.ext (hH a σ (Subgroup.mem_iInf.mp hσ.2 a))

end Points

variable (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

/-- The first term of the adelic complex at level `i`. -/
abbrev AdelicT := TPoints ι i (GeometricAdeles F)

/-- The second term of the adelic complex at level `i`. -/
abbrev AdelicU := UPoints ι i (GeometricAdeles F)

instance : MulDistribMulAction Gal(AlgebraicClosure F/F) (AdelicT ι i) :=
  Points.adelicAction (actY ι i)

instance : MulDistribMulAction Gal(AlgebraicClosure F/F) (AdelicU ι i) :=
  Points.adelicAction (actX ι i)

instance : ContinuousSMul Gal(AlgebraicClosure F/F) (AdelicT ι i) :=
  Points.continuous_adelicAction (actY ι i) i.level.subgroup.toOpenSubgroup
    (fun _ h => actY_of_mem ι i h)

instance : ContinuousSMul Gal(AlgebraicClosure F/F) (AdelicU ι i) :=
  Points.continuous_adelicAction (actX ι i) i.level.subgroup.toOpenSubgroup
    (fun _ h => actX_of_mem ι i h)

variable {ι i} {j : Index F}

theorem smul_T_eval (σ : Gal(AlgebraicClosure F/F)) (t : AdelicT ι i) (y : Y ι i) :
    (σ • t).eval y = actUnits σ (t.eval (actY ι i σ⁻¹ y)) := rfl

theorem smul_U_eval (σ : Gal(AlgebraicClosure F/F)) (u : AdelicU ι i) (x : X ι i) :
    (σ • u).eval x = actUnits σ (u.eval (actX ι i σ⁻¹ x)) := rfl

theorem embed_smul (σ : Gal(AlgebraicClosure F/F)) (p : LevelPoints ι i (GeometricAdeles F)) :
    embed ι i _ (σ • p) = σ • embed ι i _ p := by
  apply Points.ext
  intro y
  rw [smul_T_eval, embed_eval, embed_eval, LevelPoints.adelic_smul_eval, present_actY]

theorem isogeny_smul (σ : Gal(AlgebraicClosure F/F)) (t : AdelicT ι i) :
    isogeny ι i _ (σ • t) = σ • isogeny ι i _ t := rfl

theorem downT_smul (h : i ≤ j) (σ : Gal(AlgebraicClosure F/F)) (t : AdelicT ι j) :
    downT ι _ h (σ • t) = σ • downT ι _ h t := by
  apply Points.ext
  intro y
  exact congrArg (fun z => actUnits σ (t.eval z)) (incY_actY ι h σ⁻¹ y).symm

theorem downU_smul (h : i ≤ j) (σ : Gal(AlgebraicClosure F/F)) (u : AdelicU ι j) :
    downU ι _ h (σ • u) = σ • downU ι _ h u := by
  apply Points.ext
  intro x
  exact congrArg (fun z => actUnits σ (u.eval z)) (incX_actX ι h σ⁻¹ x).symm

end Langlands.Endoscopy.Rigid.Global.Resolution
