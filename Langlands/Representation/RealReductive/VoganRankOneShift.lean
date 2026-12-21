import Langlands.Representation.RealReductive.VoganHyperplaneAxis

/-! # The opposite root operator on coinduced sequences -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.Hyperplane
open FiniteVectors
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L M : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M}
  {i : P.RelativePairHom Q} {D : WeightDenominator Q} {W : ModuleRep.{u,v,w} P}

/-- The brackets and coefficient action needed for a nonsingular lowering operator. -/
structure RootString (i : P.RelativePairHom Q) (D : WeightDenominator Q)
    (W : ModuleRep.{u,v,w} P) where
  x : L
  H : L
  μ : ℂ
  neg : μ.re < 0
  comm : ⁅D.Y,i.lieHom x⁆ = i.lieHom H
  weight : ⁅D.Y,i.lieHom H⁆ = (-2 : ℂ) • D.Y
  kill : W.lieAction x = 0
  scalar : ∀ v, W.lieAction H v = μ • v

/-- Diagonal rescaling preserves finite vectors for the sequence action. -/
def rescale (D : WeightDenominator Q) (W : ModuleRep.{u,v,w} P) (a : ℕ → ℂ) :
    Module.End ℂ (space D W) := by
  let f : Module.End ℂ (ℕ → W.Space) := LinearMap.pi fun n => a n • LinearMap.proj n
  have e (k : K) (v : ℕ → W.Space) : f (seqGroup D W k v) = seqGroup D W k (f v) := by
    funext n
    change a n • D.χ k ^ n • W.groupAction k (v n) = D.χ k ^ n • W.groupAction k (a n • v n)
    rw [map_smul,smul_comm]
  exact (f.comp (space D W).subtype).codRestrict (space D W) fun v =>
    (show IsFiniteVector (seqGroup D W) v.val from v.property).map
      (f.intertwiningMap_of_isIntertwiningMap (seqGroup D W) (seqGroup D W) e)

namespace RootString
variable (r : RootString i D W) (h : Hyperplane i D)

def coeff (n : ℕ) : ℂ := ((n : ℂ)+1)*(r.μ-n)

theorem coeff_ne (n : ℕ) : r.coeff n ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast Nat.succ_ne_zero n
  · apply sub_ne_zero.mpr
    intro e
    have hn := r.neg
    rw [e, Complex.natCast_re] at hn
    exact (not_lt.mpr (Nat.cast_nonneg n)) hn

theorem act_lower (f : ℕ → W.Space) (n : ℕ) :
    h.act W (i.lieHom r.x) f (n+1) = r.coeff n • f n := by
  induction n generalizing f with
  | zero =>
    rw [h.act_succ,h.act_zero,r.kill,LinearMap.zero_apply,zero_add,r.comm,h.act_zero,r.scalar]
    simp [coeff]
  | succ n ih =>
    rw [h.act_succ,ih,r.comm,h.act_weight W r.H r.weight,r.scalar]
    change r.coeff n • f (n+1) + (r.μ • f (n+1) + _ • f (n+1)) = _
    rw [← add_smul,← add_smul]
    congr 1
    unfold coeff
    push_cast
    ring

variable [FiniteDimensional ℂ M]
local notation "A" => (h.coinduced W)

def lower : Module.End ℂ (A).Space := (A).lieAction (i.lieHom r.x)

theorem lower_zero (f : (A).Space) : h.counit W (r.lower h f) = 0 := by
  change h.act W (i.lieHom r.x) f.val 0 = 0
  rw [h.act_zero,r.kill,LinearMap.zero_apply]

theorem lower_succ (f : (A).Space) (n : ℕ) :
    (r.lower h f).val (n+1) = r.coeff n • f.val n := r.act_lower h f.val n

/-- Strip off the zeroth coordinate and divide by the lowering factors. -/
def undo : Module.End ℂ (A).Space :=
  (rescale D W (fun n => (r.coeff n)⁻¹)).comp ((A).lieAction D.Y)

theorem undo_apply (f : (A).Space) (n : ℕ) :
    (r.undo h f).val n = (r.coeff n)⁻¹ • f.val (n+1) := by
  change (r.coeff n)⁻¹ • ((A).lieAction D.Y f).val n = _
  rw [h.apply_Y]; rfl

theorem undo_lower (f : (A).Space) : r.undo h (r.lower h f) = f := by
  apply Subtype.ext
  funext n
  rw [r.undo_apply,r.lower_succ,inv_smul_smul₀ (r.coeff_ne n)]

theorem lower_injective : Function.Injective (r.lower h) := Function.LeftInverse.injective (r.undo_lower h)

variable [FiniteDimensional ℂ W.Space]

theorem undo_axis (x : W.Space) : r.undo h (h.axis W 0 x) = 0 := by
  apply Subtype.ext
  funext n
  rw [r.undo_apply,h.axis_other W (Nat.succ_ne_zero n),smul_zero]
  rfl

theorem lower_undo (f : (A).Space) : r.lower h (r.undo h f) + h.axis W 0 (h.counit W f) = f := by
  apply Subtype.ext
  funext n
  change (r.lower h (r.undo h f)).val n + (h.axis W 0 (h.counit W f)).val n = f.val n
  cases n with
  | zero => rw [h.axis_apply]; exact (congrArg (· + h.counit W f) (r.lower_zero h _)).trans (zero_add _)
  | succ n => rw [r.lower_succ,r.undo_apply,smul_inv_smul₀ (r.coeff_ne n),
      h.axis_other W (Nat.succ_ne_zero n),add_zero]

theorem exact : Function.Exact (r.lower h) (h.counit W) := by
  intro f
  constructor
  · intro e
    have hf := r.lower_undo h f
    rw [e,map_zero,add_zero] at hf
    exact ⟨_,hf⟩
  · rintro ⟨x,rfl⟩
    exact r.lower_zero h x

end RootString
end Langlands.Archimedean.HarishChandraPair.Hyperplane
