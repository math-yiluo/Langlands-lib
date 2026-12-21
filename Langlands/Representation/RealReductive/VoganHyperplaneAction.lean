import Langlands.Representation.RealReductive.VoganLocalizedPair

/-! # Sequence coordinates for coinduction across a Lie hyperplane -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L M : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M}

/-- A pair inclusion with unchanged group and a complementary weight line. -/
structure Hyperplane (i : P.RelativePairHom Q) (D : WeightDenominator Q) : Prop where
  geometric : i.IsGeometric
  group_id : ∀ k, i.groupHom k = k
  tangent : ∀ γ z, Q.IsTangent γ z → ∃ x, P.IsTangent γ x ∧ i.lieHom x = z
  bijective : Function.Bijective (fun p : L × ℂ => i.lieHom p.1 + p.2 • D.Y)

namespace Hyperplane
variable {i : P.RelativePairHom Q} {D : WeightDenominator Q} (h : Hyperplane i D)
  (W : ModuleRep.{u,v,w} P)

/-- Coordinates relative to the chosen complement. -/
def split : M ≃ₗ[ℂ] (L × ℂ) :=
  (LinearEquiv.ofBijective (i.lieHom.toLinearMap.coprod (LinearMap.toSpanSingleton ℂ M D.Y))
    h.bijective).symm

theorem split_eq (x : L) (c : ℂ) : h.split (i.lieHom x + c • D.Y) = (x,c) :=
  LinearEquiv.symm_apply_apply _ (x,c)

theorem decomp (z : M) : i.lieHom (h.split z).1 + (h.split z).2 • D.Y = z :=
  LinearEquiv.symm_apply_apply h.split z

local notation "S" => ℕ → W.Space

def tail : Module.End ℂ (S) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient at index `n` of the Lie action on sequences. -/
def actAt : ℕ → M →ₗ[ℂ] (S) →ₗ[ℂ] W.Space
  | 0 =>
    { toFun z := (W.lieAction (h.split z).1).comp (LinearMap.proj 0) +
        (h.split z).2 • LinearMap.proj 1
      map_add' x y := by
        ext f
        simp only [map_add,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,LinearMap.comp_apply,
          LinearMap.smul_apply,add_smul]
        abel
      map_smul' c x := by
        ext f
        simp only [map_smul,Prod.smul_fst,Prod.smul_snd,LinearMap.add_apply,LinearMap.comp_apply,
          LinearMap.smul_apply,smul_add,smul_eq_mul,mul_smul,RingHom.id_apply] }
  | n+1 =>
    { toFun z := ((actAt n) z).comp (tail W) + (actAt n) ⁅D.Y,z⁆
      map_add' x y := by simp only [lie_add,map_add,LinearMap.add_comp]; abel
      map_smul' c x := by simp only [lie_smul,map_smul,LinearMap.smul_comp,smul_add,RingHom.id_apply] }

def act : M →ₗ[ℂ] Module.End ℂ (S) where
  toFun z := LinearMap.pi fun n => h.actAt W n z
  map_add' x y := by ext f n; exact DFunLike.congr_fun (map_add (h.actAt W n) x y) f
  map_smul' c x := by ext f n; exact DFunLike.congr_fun (map_smul (h.actAt W n) c x) f

theorem act_zero (x : L) (f : S) : h.act W (i.lieHom x) f 0 = W.lieAction x (f 0) := by
  have he : h.split (i.lieHom x) = (x,0) := by simpa using h.split_eq x 0
  change W.lieAction (h.split _).1 (f 0) + (h.split _).2 • f 1 = _
  rw [he,zero_smul,add_zero]

theorem act_succ (n : ℕ) (z : M) (f : S) :
    h.act W z f (n+1) = h.act W z (tail W f) n + h.act W ⁅D.Y,z⁆ f n := rfl

theorem act_Y (f : S) : h.act W D.Y f = tail W f := by
  funext n
  induction n generalizing f with
  | zero =>
    have he : h.split D.Y = (0,1) := by simpa using h.split_eq 0 1
    change W.lieAction (h.split D.Y).1 (f 0) + (h.split D.Y).2 • f 1 = f 1
    rw [he,map_zero,LinearMap.zero_apply,zero_add,one_smul]
  | succ n ih =>
    rw [h.act_succ,ih,lie_self,map_zero,LinearMap.zero_apply,Pi.zero_apply,add_zero]
    rfl

theorem act_tail (z : M) (f : S) : tail W (h.act W z f) =
    h.act W z (tail W f) + h.act W ⁅D.Y,z⁆ f := rfl

private theorem lie_Y (z : M) (f : S) : h.act W ⁅D.Y,z⁆ f =
    h.act W D.Y (h.act W z f) - h.act W z (h.act W D.Y f) := by
  rw [h.act_Y,h.act_Y,h.act_tail,add_sub_cancel_left]

private theorem lie_zero (x y : M) (f : S) : h.act W ⁅x,y⁆ f 0 =
    h.act W x (h.act W y f) 0 - h.act W y (h.act W x f) 0 := by
  have aux (a : L) (z : M) : h.act W ⁅i.lieHom a,z⁆ f 0 =
      h.act W (i.lieHom a) (h.act W z f) 0 - h.act W z (h.act W (i.lieHom a) f) 0 := by
    have e : h.act W ⁅i.lieHom a,D.Y⁆ f 0 =
        h.act W (i.lieHom a) (h.act W D.Y f) 0 - h.act W D.Y (h.act W (i.lieHom a) f) 0 := by
      rw [← lie_skew,map_neg,LinearMap.neg_apply,Pi.neg_apply,h.lie_Y,Pi.sub_apply,neg_sub]
    have base (b : L) : h.act W ⁅i.lieHom a,i.lieHom b⁆ f 0 =
        h.act W (i.lieHom a) (h.act W (i.lieHom b) f) 0 -
        h.act W (i.lieHom b) (h.act W (i.lieHom a) f) 0 := by
      rw [← LieHom.map_lie,h.act_zero,h.act_zero,h.act_zero,h.act_zero,h.act_zero,LieHom.map_lie]
      rfl
    obtain ⟨⟨b,c⟩,rfl⟩ := h.bijective.2 z
    simp only [lie_add,lie_smul,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      Pi.add_apply,Pi.smul_apply,base,e,smul_sub]
    abel
  obtain ⟨⟨a,c⟩,rfl⟩ := h.bijective.2 x
  simp only [add_lie,smul_lie,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    Pi.add_apply,Pi.smul_apply,aux,h.lie_Y,Pi.sub_apply,smul_sub]
  abel

theorem act_lie (x y : M) (f : S) : h.act W ⁅x,y⁆ f =
    h.act W x (h.act W y f) - h.act W y (h.act W x f) := by
  funext n
  simp only [Pi.sub_apply]
  induction n generalizing x y f with
  | zero => exact h.lie_zero W x y f
  | succ n ih =>
    rw [h.act_succ,h.act_succ W n x,h.act_succ W n y,h.act_tail,h.act_tail,
      leibniz_lie D.Y x y,map_add,LinearMap.add_apply,Pi.add_apply,ih,ih ⁅D.Y,x⁆ y,ih x ⁅D.Y,y⁆,
      map_add,map_add,Pi.add_apply,Pi.add_apply]
    abel

/-- Algebraic action before taking finite vectors. -/
def algebraicLie : M →ₗ⁅ℂ⁆ Module.End ℂ (S) where
  toLinearMap := h.act W
  map_lie' {x y} := LinearMap.ext fun f => h.act_lie W x y f

end Hyperplane
end Langlands.Archimedean.HarishChandraPair
