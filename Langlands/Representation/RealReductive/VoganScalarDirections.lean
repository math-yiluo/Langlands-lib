import Langlands.Representation.RealReductive.VoganRelativeHomotopy
import Mathlib.RingTheory.Flat.Basic

/-! # Scalar Lie actions under derived coinduction -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair
open scoped TensorProduct
open ModuleCochainComplex
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v u' v' w z r
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

/-- Lie algebra directions transforming under the adjoint actions and an
invariant linear functional prescribing a scalar for each direction. -/
structure ScalarDirections (F : ModuleRep.{u,v,r} P) where
  dir : F.Space →ₗ[ℂ] L
  weight : Module.Dual ℂ F.Space
  group : ∀ k x, dir (F.groupAction k x) = P.ad k (dir x)
  bracket : ∀ y x, dir (F.lieAction y x) = ⁅y,dir x⁆
  fixed : ∀ k x, weight (F.groupAction k x) = weight x
  killed : ∀ y x, weight (F.lieAction y x) = 0

namespace ScalarDirections
variable {F : ModuleRep.{u,v,r} P} (S : ScalarDirections F)

/-- The specified directions act by the prescribed scalars. -/
def Acts (V : ModuleRep.{u,v,w} P) : Prop :=
  ∀ y x, V.lieAction (S.dir y) x = S.weight y • x

/-- Difference between the Lie action and the scalar action. -/
def difference (V : ModuleRep.{u,v,w} P) : V.Space ⊗[ℂ] F.Space →ₗ[ℂ] V.Space :=
  TensorProduct.lift ((V.lieAction.toLinearMap.comp S.dir -
    S.weight.smulRight (LinearMap.id : Module.End ℂ V.Space)).flip)

theorem difference_tmul (V : ModuleRep.{u,v,w} P) (x : V.Space) (y : F.Space) :
    S.difference V (x ⊗ₜ[ℂ] y) = V.lieAction (S.dir y) x - S.weight y • x := rfl

variable (h₁ : ∀ γ x, P.IsTangent γ x → γ 0 = 1)

theorem difference_intertwines (V : ModuleRep.{u,v,w} P) :
    (V.tensorProduct F h₁).Intertwines V (S.difference V) := by
  constructor
  · intro k a
    induction a using TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add,h,h']
    | tmul x y =>
      change S.difference V (V.groupAction k x ⊗ₜ[ℂ] F.groupAction k y) =
        V.groupAction k (S.difference V (x ⊗ₜ[ℂ] y))
      rw [S.difference_tmul,S.difference_tmul,S.group,S.fixed,map_sub,map_smul,V.isGKModule.2.2.2]
  · intro t a
    induction a using TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add,h,h']
    | tmul x y =>
      change S.difference V (V.lieAction t x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] F.lieAction t y) =
        V.lieAction t (S.difference V (x ⊗ₜ[ℂ] y))
      have he : V.lieAction ⁅t,S.dir y⁆ x =
          V.lieAction t (V.lieAction (S.dir y) x) - V.lieAction (S.dir y) (V.lieAction t x) := by
        rw [LieHom.map_lie]; rfl
      rw [map_add,S.difference_tmul,S.difference_tmul,S.difference_tmul,S.bracket,S.killed,
        zero_smul,he,map_sub,map_smul]
      abel

theorem natural {X Y : ModuleRep.{u,v,w} P} {f : X.Space →ₗ[ℂ] Y.Space}
    (hf : X.Intertwines Y f) :
    (S.difference Y).comp (f.rTensor F.Space) = f.comp (S.difference X) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply,LinearMap.rTensor_tmul,S.difference_tmul,map_sub,map_smul]
  exact congrArg (· - S.weight y • f x) (hf.2 (S.dir y) x).symm

/-- Tensoring a complex with a module in a possibly smaller universe. -/
abbrev source (F : ModuleRep.{u,v,r} P) (h₁ : ∀ γ x, P.IsTangent γ x → γ 0 = 1)
    (I : ModuleCochainComplex.{u,v,w} P) : ModuleCochainComplex.{u,v,max r w} P where
  term n := (I.term n).tensorProduct F h₁
  d n := (I.d n).rTensor F.Space
  d_intertwines n := ModuleRep.tensorProduct_intertwines (I.d_intertwines n)
  d_comp_d n := by rw [← LinearMap.rTensor_comp,I.d_comp_d,LinearMap.rTensor_zero]

def comparison (I : ModuleCochainComplex.{u,v,max r w} P) : Comparison (source F h₁ I) I where
  app n := S.difference (I.term n)
  int n := S.difference_intertwines h₁ (I.term n)
  comm n := S.natural (I.d_intertwines n)

/-- Scalar action on the input makes the difference null homotopic on a resolution. -/
theorem nullAt {X : ModuleRep.{u,v,max r w} P} {I : ModuleCochainComplex.{u,v,max r w} P}
    (h : S.Acts X) (hi : I.IsInjectiveResolution X) (n : ℕ) :
    (S.comparison h₁ I).NullAt n := by
  obtain ⟨hinj,a,ha,_,hr,he⟩ := hi
  refine (S.comparison h₁ I).nullAt ?_ hinj ?_ n
  · intro m
    exact (LinearMap.exact_iff.mp (Module.Flat.rTensor_exact F.Space
      (LinearMap.exact_iff.mpr (he m).symm))).symm
  · have he' : (a.rTensor F.Space).range = ((I.d 0).rTensor F.Space).ker :=
      (LinearMap.exact_iff.mp (Module.Flat.rTensor_exact F.Space (LinearMap.exact_iff.mpr hr.symm))).symm
    have hz : S.difference X = 0 := by
      apply TensorProduct.ext'
      intro x y
      rw [S.difference_tmul,h,sub_self,LinearMap.zero_apply]
    change ((I.d 0).rTensor F.Space).ker ≤ (S.difference (I.term 0)).ker
    rw [← he',LinearMap.range_le_ker_iff,S.natural ha,hz,LinearMap.comp_zero]

theorem acts_of_nullAt {H : ModuleRep.{u,v,z} P} {I : ModuleCochainComplex.{u,v,max r w} P}
    {n : ℕ} (h : (S.comparison h₁ I).NullAt n) (hc : I.IsCohomology n H) : S.Acts H := by
  obtain ⟨p,hs,hk,_,hl⟩ := hc
  intro y x
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨ha,e⟩ := hl (S.dir y) a
  have hb := h.boundary (a.val ⊗ₜ[ℂ] y) (by
    change (I.d n).rTensor F.Space (a.val ⊗ₜ[ℂ] y) = 0
    rw [LinearMap.rTensor_tmul,LinearMap.mem_ker.mp a.prop,TensorProduct.zero_tmul])
  rw [← e,← map_smul,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,hk]
  exact hb

variable {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {i : P.RelativePairHom Q} {hi : i.IsGeometric} {E : ModuleRep.{u',v',r} Q}
  (h₂ : ∀ γ x, Q.IsTangent γ x → γ 0 = 1)

/-- Tensor the counits with the identity on the directions. -/
def testMap (I : ModuleCochainComplex.{u,v,max r w} P) (J : ModuleCochainComplex.{u',v',max r w} Q)
    (c : ∀ n, (J.term n).Space →ₗ[ℂ] (I.term n).Space)
    (hc : ∀ n, ModuleRep.IsRightAdjointValue i (I.term n) (J.term n) (c n))
    (hd : ∀ n, (c (n+1)).comp (J.d n) = (I.d n).comp (c n)) :
    Comparison ((source E h₂ J).restrictAlong i hi) (source (E.restrictAlong i hi) h₁ I) where
  app n := (c n).rTensor E.Space
  int n := by
    have h : ((J.term n).restrictAlong i hi).Intertwines (I.term n) (c n) :=
      ⟨(hc n).2.1,(hc n).2.2.1⟩
    exact ModuleRep.tensorProduct_intertwines (F := E.restrictAlong i hi) (hOne := h₁) h
  comm n := by
    change ((c (n+1)).rTensor E.Space).comp ((J.d n).rTensor E.Space) =
      ((I.d n).rTensor E.Space).comp ((c n).rTensor E.Space)
    rw [← LinearMap.rTensor_comp,← LinearMap.rTensor_comp,hd]

include h₁ h₂ in
/-- Derived coinduction preserves a scalar action in compatible directions. -/
theorem derived (U : ScalarDirections (E.restrictAlong i hi)) (V : ScalarDirections E)
    (hd : ∀ y, i.lieHom (U.dir y) = V.dir y) (hw : ∀ y, U.weight y = V.weight y)
    {X : ModuleRep.{u,v,max r w} P} {H : ModuleRep.{u',v',z} Q} {n : ℕ}
    (hx : U.Acts X) (h : IsDerivedRightAdjointValue i n X H) : V.Acts H := by
  obtain ⟨I,J,hI,⟨c,hc,he⟩,hj⟩ := h
  have hn := U.nullAt h₁ hx hI n
  refine V.acts_of_nullAt h₂ (hn.adjoint (testMap (hi := hi) (E := E) h₁ h₂ I J c hc he)
    c hc he (V.comparison h₂ J) ?_) hj
  intro m
  apply TensorProduct.ext'
  intro x y
  change c m (V.difference (J.term m) (x ⊗ₜ[ℂ] y)) =
    U.difference (I.term m) ((c m).rTensor E.Space (x ⊗ₜ[ℂ] y))
  rw [LinearMap.rTensor_tmul,V.difference_tmul,U.difference_tmul,map_sub,map_smul,← hd,hw,
    (hc m).2.2.1]

end ScalarDirections
end Langlands.Archimedean.HarishChandraPair
