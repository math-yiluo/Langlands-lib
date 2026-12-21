import Langlands.Representation.RealReductive.VoganLocalizedAction
import Langlands.Representation.RealReductive.VoganWordCoefficients

/-! # Localization of a pair module along a weight line -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
open VectorLocalization FiniteVectors
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

/-- An ad-nilpotent denominator with the character of its inverse.
The tangent condition records the differential of this character. -/
structure WeightDenominator (P : HarishChandraPair K L) where
  Y : L
  nilpotent : IsNilpotent (LieAlgebra.ad ℂ L Y)
  χ : K →* ℂ
  scale : ∀ k, χ k • P.ad k Y = Y
  continuous : Continuous χ
  tangent : ∀ γ a, P.IsTangent γ a → γ 0 = 1 ∧
    ∃ c : ℂ, ⁅Y,a⁆ = c • Y ∧ HasDerivAt (fun t => χ (γ t)) c 0

namespace WeightDenominator
variable (D : WeightDenominator P) (X : ModuleRep.{u,v,w} P)
local notation "T" => X.lieAction D.Y
local notation "W" => VectorLocalization (T)
local notation "A" => lieAction X.lieAction D.Y D.nilpotent

theorem move (k : K) (x : X.Space) :
    D.χ k • X.groupAction k ((T) x) = (T) (X.groupAction k x) := by
  rw [X.isGKModule.2.2.2,← LinearMap.smul_apply,← map_smul,D.scale]

private def act (k : K) : Module.End ℂ (W) :=
  descend (T) (fun n => D.χ k ^ n • (frac (T) n).comp (X.groupAction k)) (by
    intro n x
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,pow_succ,mul_smul]
    rw [← map_smul,D.move,frac_succ])

private theorem act_frac (k : K) (n : ℕ) (x : X.Space) :
    D.act X k (frac (T) n x) = D.χ k ^ n • frac (T) n (X.groupAction k x) := by
  unfold act
  rw [descend_frac,LinearMap.smul_apply,LinearMap.comp_apply]

def group : Representation ℂ K (W) where
  toFun := D.act X
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨n,x,rfl⟩ := exists_frac (T) z
    rw [act_frac,map_one,map_one,one_pow,one_smul,Module.End.one_apply,Module.End.one_apply]
  map_mul' k l := by
    apply LinearMap.ext
    intro z
    obtain ⟨n,x,rfl⟩ := exists_frac (T) z
    rw [act_frac,map_mul,map_mul,mul_pow,Module.End.mul_apply,Module.End.mul_apply,
      act_frac,map_smul,act_frac,mul_comm,mul_smul]

theorem group_frac (k : K) (n : ℕ) (x : X.Space) :
    D.group X k (frac (T) n x) = D.χ k ^ n • frac (T) n (X.groupAction k x) :=
  D.act_frac X k n x

theorem group_shift (k : K) (z : W) :
    D.group X k (shift (T) z) = D.χ k • shift (T) (D.group X k z) := by
  obtain ⟨n,x,rfl⟩ := exists_frac (T) z
  rw [shift_frac,group_frac,group_frac,map_smul,shift_frac,pow_succ',mul_smul]

theorem op_group (k : K) (z : W) :
    op (T) (D.group X k z) = D.χ k • D.group X k (op (T) z) := by
  have h := D.group_shift X k (op (T) z)
  rw [shift_op] at h
  rw [h,map_smul,op_shift]

private theorem local_finite (z : W) : IsFiniteVector (D.group X) z := by
  obtain ⟨n,x,rfl⟩ := exists_frac (T) z
  have hf : Module.Finite ℂ (orbitSpan X.groupAction x) := X.isGKModule.1 x
  apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan X.groupAction x).map (frac (T) n))
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  change D.group X k (frac (T) n x) ∈ (orbitSpan X.groupAction x).map (frac (T) n)
  rw [D.group_frac]
  exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (action_mem_orbitSpan _ _ _))

private theorem continuity (z : W) (l : Module.Dual ℂ (W)) :
    Continuous fun k => l (D.group X k z) := by
  obtain ⟨n,x,rfl⟩ := exists_frac (T) z
  simp only [group_frac,map_smul]
  exact (D.continuous.pow n).smul (X.isGKModule.2.1 x (l.comp (frac (T) n)))

private theorem derivative (γ : ℝ → K) (a : L) (ha : P.IsTangent γ a)
    (z : W) (l : Module.Dual ℂ (W)) :
    HasDerivAt (fun t => l (D.group X (γ t) z)) (l ((A) a z)) 0 := by
  obtain ⟨h0,c,hc,hd⟩ := D.tangent γ a ha
  have hs (y : W) : (A) a (shift (T) y) = shift (T) ((A) a y) + c • shift (T) y := by
    apply (op_bijective (T)).1
    rw [op_lieAction,op_shift,hc,map_smul,LinearMap.smul_apply,lieAction_self,op_shift,
      map_add,op_shift,map_smul,op_shift]
  obtain ⟨n,x,rfl⟩ := exists_frac (T) z
  induction n generalizing l with
  | zero =>
    simp only [group_frac,pow_zero,one_smul,lieAction_frac_zero]
    exact X.isGKModule.2.2.1 γ a ha x (l.comp (frac (T) 0))
  | succ n ih =>
    rw [← shift_frac,hs]
    have h := hd.mul (ih (l.comp (shift (T))))
    simp only [LinearMap.comp_apply,h0,map_one,Module.End.one_apply,one_mul] at h
    simp only [group_shift,map_smul,smul_eq_mul,map_add]
    rw [add_comm]
    exact h

private theorem equivariance (k : K) (a : L) (z : W) :
    D.group X k ((A) a z) = (A) (P.ad k a) (D.group X k z) := by
  obtain ⟨n,x,rfl⟩ := exists_frac (T) z
  induction n generalizing a with
  | zero => simp only [lieAction_frac_zero,group_frac,pow_zero,one_smul,X.isGKModule.2.2.2]
  | succ n ih =>
    induction a using ad_induction D.Y D.nilpotent with
    | zero => simp
    | step b hb =>
      have he : ⁅D.Y,P.ad k b⁆ = D.χ k • P.ad k ⁅D.Y,b⁆ := by
        rw [P.ad_lie,← smul_lie,D.scale]
      apply (op_bijective (T)).1
      rw [op_group,op_lieAction,op_lieAction,op_group,op_frac,frac_succ,map_add,ih,hb,he,
        map_smul,map_smul,LinearMap.smul_apply,smul_add]

/-- Invert the chosen operator in a module of the pair. -/
def localized : ModuleRep.{u,v,w} P where
  Space := W
  groupAction := D.group X
  lieAction := A
  isGKModule := ⟨D.local_finite X,D.continuity X,D.derivative X,D.equivariance X⟩

theorem intertwines : X.Intertwines (D.localized X) (frac (T) 0) := by
  refine ⟨fun k x => ?_,fun a x => (lieAction_frac_zero X.lieAction D.Y D.nilpotent a x).symm⟩
  change _ = D.group X k (frac (T) 0 x)
  rw [group_frac,pow_zero,one_smul]
  rfl

theorem bijective : Function.Bijective ((D.localized X).lieAction D.Y) := by
  change Function.Bijective ((A) D.Y)
  rw [lieAction_self]
  exact op_bijective _

end WeightDenominator
end Langlands.Archimedean.HarishChandraPair
