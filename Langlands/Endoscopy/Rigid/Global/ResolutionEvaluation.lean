import Langlands.Endoscopy.Rigid.Global.AdelicResolution
import Langlands.Endoscopy.Rigid.Global.GeometricInterpolation
import Langlands.Endoscopy.Rigid.Global.GeometricLocalization

/-! # Evaluation of the adelic resolution at a chosen lift

The local coefficient maps for the resolution in Kaletha, *Global rigid
inner forms*, §3.5, (3.17).
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Resolution

open Galois ClassFieldTheory.Local GeometricAdeles

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)

local notation "D" => Gal(AlgebraicClosure (Completion v)/Completion v)
local notation "L" => AlgebraicClosure (Completion v)
local notation "Ā" => GeometricAdeles F

namespace Points

variable {B : Type u} [AddCommGroup B] (ρ : Gal(AlgebraicClosure F/F) →* Module.End ℤ B)

/-- Evaluate a point of a split torus at the chosen embedding. -/
def specialize : Points B Ā →* Points B L where
  toFun p := (evaluateUnit ι v 1).comp (show Multiplicative B →* Āˣ from p)
  map_one' := ext fun _ => map_one (evaluateUnit ι v 1)
  map_mul' p q := ext fun a => map_mul (evaluateUnit ι v 1) (p.eval a) (q.eval a)

theorem specialize_eval (p : Points B Ā) (a : B) :
    (specialize ι v p).eval a = evaluateUnit ι v 1 (p.eval a) := rfl

/-- The diagonal local action uses the decomposition homomorphism on the lattice. -/
@[instance_reducible] def localAction : MulDistribMulAction D (Points B L) where
  smul d p := (Units.map (d : L →* L)).comp
    (show Multiplicative B →* Lˣ from pull L (ρ (decomp ι v d)⁻¹) p)
  one_smul p := by
    refine ext fun a => ?_
    change (1 : D) • p.eval (ρ (decomp ι v 1)⁻¹ a) = p.eval a
    rw [map_one, inv_one, map_one, Module.End.one_apply, one_smul]
  mul_smul d e p := by
    refine ext fun a => ?_
    change (d * e) • p.eval (ρ (decomp ι v (d * e))⁻¹ a) =
      d • e • p.eval (ρ (decomp ι v e)⁻¹ (ρ (decomp ι v d)⁻¹ a))
    rw [map_mul, mul_inv_rev, map_mul, Module.End.mul_apply, mul_smul]
  smul_mul d p q := ext fun a => map_mul (Units.map (d : L →* L))
    (p.eval (ρ (decomp ι v d)⁻¹ a)) (q.eval (ρ (decomp ι v d)⁻¹ a))
  smul_one d := ext fun _ => map_one (Units.map (d : L →* L))

theorem continuous_localAction [Module.Finite ℤ B] [Module.Free ℤ B]
    (H : OpenSubgroup D) (hH : ∀ d ∈ H, ρ (decomp ι v d) = 1) :
    letI := localAction ι v ρ
    ContinuousSMul D (Points B L) := by
  let := localAction ι v ρ
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro p
  let b := Module.Free.chooseBasis ℤ B
  let K := fun a => unitOpenStabilizer (Completion v) L (p.eval (b a))
  let J := H.toSubgroup ⊓ ⨅ a, (K a).toSubgroup
  have ho : IsOpen (J : Set D) := by
    unfold J
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact H.isOpen.inter (isOpen_iInter_of_finite fun a => (K a).isOpen)
  refine Subgroup.isOpen_mono (H₁ := J) ?_ ho
  intro d hd
  change d • p = p
  let lin (q : Points B L) :=
    (MonoidHom.toAdditiveRight (show Multiplicative B →* Lˣ from q)).toIntLinearMap
  suffices e : lin (d • p) = lin p from
    ext fun a => congrArg Additive.toMul (LinearMap.congr_fun e a)
  apply b.ext
  intro a
  apply congrArg Additive.ofMul
  change d • p.eval (ρ (decomp ι v d)⁻¹ (b a)) = p.eval (b a)
  rw [← map_inv, hH _ (H.inv_mem hd.1), Module.End.one_apply]
  exact Units.ext (show d (p.eval (b a) : L) = (p.eval (b a) : L) from
    Subgroup.mem_iInf.mp hd.2 a)

theorem specialize_smul (d : D) (p : Points B Ā) :
    letI := adelicAction ρ
    letI := localAction ι v ρ
    specialize ι v (decomp ι v d • p) = d • specialize ι v p := by
  apply ext
  intro a
  let z := p.eval (ρ (decomp ι v d)⁻¹ a)
  change evaluateUnit ι v 1 (actUnits (decomp ι v d) z) = d • evaluateUnit ι v 1 z
  rw [evaluateUnit_actUnits, one_mul]
  apply Units.ext
  have h := evaluate_decomp ι v d 1 z.val
  rw [mul_one] at h
  exact h

end Points

variable (i : Index F)

instance : MulDistribMulAction D (TPoints ι i L) := Points.localAction ι v (actY ι i)
instance : MulDistribMulAction D (UPoints ι i L) := Points.localAction ι v (actX ι i)

instance : ContinuousSMul D (TPoints ι i L) :=
  Points.continuous_localAction ι v (actY ι i) (i.atPlace ι v).subgroup.toOpenSubgroup
    (fun _ h => actY_of_mem ι i h)

instance : ContinuousSMul D (UPoints ι i L) :=
  Points.continuous_localAction ι v (actX ι i) (i.atPlace ι v).subgroup.toOpenSubgroup
    (fun _ h => actX_of_mem ι i h)

variable {ι v i} {j : Index F}

theorem specialize_T_smul (d : D) (p : AdelicT ι i) :
    Points.specialize ι v (decomp ι v d • p) = d • Points.specialize ι v p :=
  Points.specialize_smul ι v (actY ι i) d p

theorem specialize_U_smul (d : D) (p : AdelicU ι i) :
    Points.specialize ι v (decomp ι v d • p) = d • Points.specialize ι v p :=
  Points.specialize_smul ι v (actX ι i) d p

theorem local_isogeny_smul (d : D) (p : TPoints ι i L) :
    isogeny ι i L (d • p) = d • isogeny ι i L p := rfl

theorem local_downT_smul (h : i ≤ j) (d : D) (p : TPoints ι j L) :
    downT ι L h (d • p) = d • downT ι L h p := by
  apply Points.ext
  intro y
  exact congrArg (fun z => d • p.eval z) (incY_actY ι h (decomp ι v d)⁻¹ y).symm

theorem local_embed_smul (d : D) (p : LevelPoints ι i (AlgebraicClosure F)) :
    embed ι i L (LevelPoints.extendEquiv ι i v (decomp ι v d • p)) =
      d • embed ι i L (LevelPoints.extendEquiv ι i v p) := by
  apply Points.ext
  intro y
  apply Units.ext
  change embedding ι v ((decomp ι v d • p).eval (present ι i y) : AlgebraicClosure F) =
    d (embedding ι v (p.eval (present ι i (actY ι i (decomp ι v d)⁻¹ y)) : AlgebraicClosure F))
  rw [LevelPoints.smul_eval, present_actY]
  exact decompositionHom_apply (embedding ι v) d _

end Langlands.Endoscopy.Rigid.Global.Resolution
