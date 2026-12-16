import Mathlib.RingTheory.Flat.Basic
import Langlands.Representation.RealReductive.Vogan.PairModuleFiniteTensor
import Langlands.Representation.RealReductive.Vogan.CoinductionKernels
import Langlands.Representation.Archimedean.EnvelopingInduction

/-! # Free induction from a section of a split extension of pairs -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive UniversalEnvelopingAlgebra
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L M N : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  [LieRing N] [LieAlgebra ℂ N]

/-- A split extension with unchanged compact group, equipped with a module whose
restriction to the kernel is the left regular enveloping module. The section and
the compact group fix its unit infinitesimally and globally, respectively. -/
structure SplitPairInduction (P : HarishChandraPair K L) (Q : HarishChandraPair K M)
    (N : Type v) [LieRing N] [LieAlgebra ℂ N] where
  proj : Q.RelativePairHom P
  sect : P.RelativePairHom Q
  incl : N →ₗ⁅ℂ⁆ M
  projK : ∀ k, proj.groupHom k = k
  sectK : ∀ k, sect.groupHom k = k
  projGeom : proj.IsGeometric
  sectGeom : sect.IsGeometric
  split : ∀ x, proj.lieHom (sect.lieHom x) = x
  kill : ∀ z, proj.lieHom (incl z) = 0
  exact : ∀ y, proj.lieHom y = 0 → ∃ z, incl z = y
  one : ∀ γ x, Q.IsTangent γ x → γ 0 = 1
  factor : ModuleRep.{u,v,v} Q
  coord : UniversalEnvelopingAlgebra ℂ N ≃ₗ[ℂ] factor.Space
  fixed : ∀ k, factor.groupAction k (coord 1) = coord 1
  trivial : ∀ x, factor.lieAction (sect.lieHom x) (coord 1) = 0
  step : ∀ z a, factor.lieAction (incl z) (coord a) = coord (ι ℂ z * a)

namespace SplitPairInduction
variable {P : HarishChandraPair K L} {Q : HarishChandraPair K M}
  (D : SplitPairInduction P Q N)

abbrev onSection (H : ModuleRep.{u,v,w} Q) := H.restrictAlong D.sect D.sectGeom

/-- Induction in coordinates with the enveloping factor on the right. -/
abbrev free (X : ModuleRep.{u,v,w} P) :=
  (X.restrictAlong D.proj D.projGeom).tensorProduct D.factor D.one

/-- The generating copy of the coefficient module. -/
def unit (X : ModuleRep.{u,v,w} P) : X.Space →ₗ[ℂ] (D.free X).Space :=
  TensorProduct.mk ℂ X.Space D.factor.Space |>.flip (D.coord 1)

theorem unit_intertwines (X : ModuleRep.{u,v,w} P) :
    X.Intertwines (D.onSection (D.free X)) (D.unit X) := by
  constructor
  · intro k x
    change X.groupAction k x ⊗ₜ[ℂ] D.coord 1 =
      X.groupAction (D.proj.groupHom (D.sect.groupHom k)) x ⊗ₜ[ℂ]
        D.factor.groupAction (D.sect.groupHom k) (D.coord 1)
    rw [D.fixed,D.sectK,D.projK]
  · intro y x
    change X.lieAction y x ⊗ₜ[ℂ] D.coord 1 =
      X.lieAction (D.proj.lieHom (D.sect.lieHom y)) x ⊗ₜ[ℂ] D.coord 1 +
        x ⊗ₜ[ℂ] D.factor.lieAction (D.sect.lieHom y) (D.coord 1)
    rw [D.trivial,D.split,TensorProduct.tmul_zero,add_zero]

variable (X : ModuleRep.{u,v,w} P)

theorem step_tmul (x : X.Space) (z : N) (a : UniversalEnvelopingAlgebra ℂ N) :
    (D.free X).lieAction (D.incl z) (x ⊗ₜ[ℂ] D.coord a) = x ⊗ₜ[ℂ] D.coord (ι ℂ z * a) := by
  change X.lieAction (D.proj.lieHom (D.incl z)) x ⊗ₜ[ℂ] D.coord a +
    x ⊗ₜ[ℂ] D.factor.lieAction (D.incl z) (D.coord a) = _
  rw [D.kill,map_zero,LinearMap.zero_apply,TensorProduct.zero_tmul,zero_add,D.step]

/-- The unit generates under the kernel alone. -/
theorem induction {C : (D.free X).Space → Prop} (hu : ∀ x, C (D.unit X x))
    (hz : ∀ z a, C a → C ((D.free X).lieAction (D.incl z) a))
    (ha : ∀ a b, C a → C b → C (a + b)) (hc : ∀ c : ℂ, ∀ a, C a → C (c • a))
    (a : (D.free X).Space) : C a := by
  induction a using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => exact ha _ _ h₁ h₂
  | tmul x y =>
    obtain ⟨b,rfl⟩ := D.coord.surjective y
    suffices aux : ∀ t, C (x ⊗ₜ[ℂ] D.coord t) → C (x ⊗ₜ[ℂ] D.coord (b * t)) by
      simpa only [mul_one] using aux 1 (hu x)
    induction b using envInduction with
    | algebraMap c =>
      intro t ht
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
        TensorProduct.tmul_smul]
      exact hc _ _ ht
    | ι z => intro t ht; rw [← D.step_tmul]; exact hz _ _ ht
    | mul b c hb hc' => intro t ht; rw [mul_assoc]; exact hb _ (hc' _ ht)
    | add b c hb hc' =>
      intro t ht
      rw [add_mul,map_add,TensorProduct.tmul_add]
      exact ha _ _ (hb _ ht) (hc' _ ht)

variable {X} {H : ModuleRep.{u,v,w} Q}

/-- Extend a linear map freely over the kernel. -/
def extend (f : X.Space →ₗ[ℂ] H.Space) : (D.free X).Space →ₗ[ℂ] H.Space :=
  let A := (lift ℂ (H.lieAction.comp D.incl)).toLinearMap.comp D.coord.symm.toLinearMap
  TensorProduct.lift (A.flip.comp f)

theorem extend_unit (f : X.Space →ₗ[ℂ] H.Space) (x : X.Space) :
    D.extend (X := X) (H := H) f (D.unit X x) = f x := by
  change lift ℂ (H.lieAction.comp D.incl) (D.coord.symm (D.coord 1)) (f x) = _
  rw [LinearEquiv.symm_apply_apply,map_one]; rfl

theorem extend_incl (f : X.Space →ₗ[ℂ] H.Space) (z : N) (a : (D.free X).Space) :
    D.extend (X := X) (H := H) f ((D.free X).lieAction (D.incl z) a) =
    H.lieAction (D.incl z) (D.extend (X := X) (H := H) f a) := by
  induction a using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  | tmul x y =>
    obtain ⟨b,rfl⟩ := D.coord.surjective y
    rw [D.step_tmul]
    change lift ℂ (H.lieAction.comp D.incl) (D.coord.symm (D.coord (ι ℂ z * b))) (f x) =
      H.lieAction (D.incl z) (lift ℂ (H.lieAction.comp D.incl) (D.coord.symm (D.coord b)) (f x))
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,map_mul,lift_ι_apply]; rfl

private theorem commute (A : ModuleRep.{u,v,w} Q) (x y : M) (a : A.Space) :
    A.lieAction x (A.lieAction y a) = A.lieAction ⁅x,y⁆ a + A.lieAction y (A.lieAction x a) := by
  rw [LieHom.map_lie]
  exact (sub_add_cancel _ _).symm

/-- It suffices to intertwine on the section at the generators, and on the
kernel at all vectors. -/
theorem intertwines_of_unit {g : (D.free X).Space →ₗ[ℂ] H.Space}
    (hu : X.Intertwines (D.onSection H) (g.comp (D.unit X)))
    (hn : ∀ z a, g ((D.free X).lieAction (D.incl z) a) = H.lieAction (D.incl z) (g a)) :
    (D.free X).Intertwines H g := by
  constructor
  · intro k a
    change g ((D.free X).groupAction k a) = H.groupAction k (g a)
    induction a using D.induction X with
    | hu x =>
      have e : D.unit X (X.groupAction k x) = (D.free X).groupAction (D.sect.groupHom k)
          (D.unit X x) := (D.unit_intertwines X).1 k x
      have e' : g (D.unit X (X.groupAction k x)) = H.groupAction (D.sect.groupHom k)
          (g (D.unit X x)) := hu.1 k x
      rw [e,D.sectK] at e'
      exact e'
    | hz z a ha =>
      obtain ⟨z',he⟩ := D.exact (Q.ad k (D.incl z)) (by rw [D.proj.map_ad,D.kill,map_zero])
      rw [(D.free X).isGKModule.2.2.2,hn,H.isGKModule.2.2.2,← he,hn,ha]
    | ha _ _ h h' => simp only [map_add,h,h']
    | hc _ _ h => simp only [map_smul,h]
  · intro y a
    change g ((D.free X).lieAction y a) = H.lieAction y (g a)
    induction a using D.induction X with
    | hu x =>
      let t := D.proj.lieHom y
      obtain ⟨z,he⟩ := D.exact (y - D.sect.lieHom t) (by rw [map_sub,D.split]; exact sub_self _)
      have e : D.unit X (X.lieAction t x) = (D.free X).lieAction (D.sect.lieHom t)
          (D.unit X x) := (D.unit_intertwines X).2 t x
      have e' : g (D.unit X (X.lieAction t x)) = H.lieAction (D.sect.lieHom t)
          (g (D.unit X x)) := hu.2 t x
      rw [show y = D.incl z + D.sect.lieHom t from (eq_sub_iff_add_eq.mp he).symm,
        map_add,LinearMap.add_apply,map_add,hn,← e,e',map_add,LinearMap.add_apply]
    | hz z a ha =>
      obtain ⟨z',he⟩ := D.exact ⁅y,D.incl z⁆ (by rw [LieHom.map_lie,D.kill,lie_zero])
      rw [commute,hn,commute H,← he,map_add,hn,hn,ha]
    | ha _ _ h h' => simp only [map_add,h,h']
    | hc _ _ h => simp only [map_smul,h]

theorem extend_intertwines {f : X.Space →ₗ[ℂ] H.Space}
    (hf : X.Intertwines (D.onSection H) f) :
    (D.free X).Intertwines H (D.extend (X := X) (H := H) f) := by
  apply D.intertwines_of_unit _ (D.extend_incl (X := X) (H := H) f)
  rwa [show (D.extend (X := X) (H := H) f).comp (D.unit X) = f from
    LinearMap.ext (D.extend_unit (X := X) (H := H) f)]

/-- Equivariant maps are determined by their values on the generators. -/
theorem free_ext {g h : (D.free X).Space →ₗ[ℂ] H.Space}
    (hg : (D.free X).Intertwines H g) (hh : (D.free X).Intertwines H h)
    (he : ∀ x, g (D.unit X x) = h (D.unit X x)) : g = h := by
  apply LinearMap.ext
  intro a
  induction a using D.induction X with
  | hu x => exact he x
  | hz z a ha => rw [hg.2,hh.2,ha]
  | ha _ _ h h' => simp only [map_add,h,h']
  | hc _ _ h => simp only [map_smul,h]

/-- Restriction to the section preserves injectivity, since tensoring over
ℂ with the free factor preserves injections. -/
theorem onSection_injective {I : ModuleRep.{u,v,max v w} Q} (hi : I.IsInjective) :
    (D.onSection I).IsInjective := by
  intro X Y i f h hinj hf
  have hi' : (X.restrictAlong D.proj D.projGeom).Intertwines
      (Y.restrictAlong D.proj D.projGeom) i :=
    ⟨fun k => h.1 (D.proj.groupHom k),fun y => h.2 (D.proj.lieHom y)⟩
  obtain ⟨g,hg,he⟩ := hi (D.free X) (D.free Y) (i.rTensor D.factor.Space)
    (D.extend (X := X) (H := I) f) (ModuleRep.tensorProduct_intertwines hi')
    (Module.Flat.rTensor_preserves_injective_linearMap i hinj) (D.extend_intertwines hf)
  have hg' : (D.onSection (D.free Y)).Intertwines (D.onSection I) g :=
    ⟨fun k => hg.1 (D.sect.groupHom k),fun y => hg.2 (D.sect.lieHom y)⟩
  refine ⟨g.comp (D.unit Y),hg'.comp (D.unit_intertwines Y),LinearMap.ext fun x => ?_⟩
  exact (LinearMap.congr_fun he (D.unit X x)).trans (D.extend_unit (X := X) (H := I) f x)

end SplitPairInduction
end Langlands.Archimedean.HarishChandraPair
