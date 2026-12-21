import Langlands.Representation.RealReductive.VoganLocalizedPair

/-! # Injective pair modules representing linear maps on fractions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.WeightDenominator
open VectorLocalization ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  (D : WeightDenominator P) (E : Type (max u v w)) [AddCommGroup E] [Module ℂ E]
  {X Z : ModuleRep.{u,v,max u v w} P}

/-- A family of maps evaluated at consecutive denominator exponents. -/
def Compatible (X : ModuleRep.{u,v,max u v w} P) (f : X.Space →ₗ[ℂ] (ℕ → E)) : Prop :=
  ∀ n x, f (X.lieAction D.Y x) (n+1) = f x n

/-- The word coefficients of maps from fractions into `E`. -/
def fractionCofree : ModuleRep.{u,v,max u v w} P := wordSpace.rep (D.Compatible E)

local notation "C" => D.fractionCofree E

def eval : (C).Space →ₗ[ℂ] (ℕ → E) := wordSpace.eval (D.Compatible E)

theorem eval_compatible : D.Compatible E (C) (D.eval E) := by
  intro n y
  let a : (C).Space →ₗ[ℂ] E := (LinearMap.proj (n+1)).comp
    ((D.eval E).comp ((C).lieAction D.Y))
  let b : (C).Space →ₗ[ℂ] E := (LinearMap.proj n).comp (D.eval E)
  have he : a = b := wordSpace.ext_gen (D.Compatible E) (fun T f hf x => hf n x)
  exact LinearMap.congr_fun he y

theorem eval_comp {g : X.Space →ₗ[ℂ] (C).Space} (hg : X.Intertwines (C) g) :
    D.Compatible E X ((D.eval E).comp g) := by
  intro n x
  rw [LinearMap.comp_apply,hg.2,LinearMap.comp_apply]
  exact D.eval_compatible E n (g x)

theorem eval_ext {g h : X.Space →ₗ[ℂ] (C).Space} (hg : X.Intertwines (C) g)
    (hh : X.Intertwines (C) h) (he : (D.eval E).comp g = (D.eval E).comp h) : g = h := by
  have hc := D.eval_comp E hh
  exact (wordSpace.unique_lift (D.Compatible E) hc g hg he).trans
    (wordSpace.unique_lift (D.Compatible E) hc h hh rfl).symm

variable {E}

def lift {f : X.Space →ₗ[ℂ] (ℕ → E)} (hf : D.Compatible E X f) : X.Space →ₗ[ℂ] (C).Space :=
  wordSpace.lift (D.Compatible E) hf

theorem lift_intertwines {f : X.Space →ₗ[ℂ] (ℕ → E)} (hf : D.Compatible E X f) :
    X.Intertwines (C) (D.lift hf) := wordSpace.lift_intertwines (D.Compatible E) hf

theorem eval_lift {f : X.Space →ₗ[ℂ] (ℕ → E)} (hf : D.Compatible E X f) :
    (D.eval E).comp (D.lift hf) = f := rfl

namespace Compatible
variable {D} {f : X.Space →ₗ[ℂ] (ℕ → E)} (hf : D.Compatible E X f)

def value : VectorLocalization (X.lieAction D.Y) →ₗ[ℂ] E :=
  descend (X.lieAction D.Y) (fun n => (LinearMap.proj n).comp f) hf

theorem value_frac (n : ℕ) (x : X.Space) :
    hf.value (frac (X.lieAction D.Y) n x) = f x n :=
  descend_frac _ (fun m => (LinearMap.proj m).comp f) hf n x

include hf in
private theorem extend (i : X.Space →ₗ[ℂ] Z.Space) (hi : X.Intertwines Z i)
    (hinj : Function.Injective i) : ∃ g : Z.Space →ₗ[ℂ] (ℕ → E), D.Compatible E Z g ∧ g.comp i = f := by
  let j := VectorLocalization.map (X.lieAction D.Y) (Z.lieAction D.Y) i (hi.2 D.Y)
  have hj : Function.Injective j := map_injective (X.lieAction D.Y) (Z.lieAction D.Y) i (hi.2 D.Y) hinj
  obtain ⟨p,hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let q := hf.value.comp p
  refine ⟨LinearMap.pi fun n => q.comp (frac (Z.lieAction D.Y) n),?_,?_⟩
  · intro n z
    change q (frac _ (n+1) (Z.lieAction D.Y z)) = q (frac _ n z)
    rw [frac_succ]
  · apply LinearMap.ext
    intro x
    funext n
    change hf.value (p (frac _ n (i x))) = f x n
    rw [← map_frac (X.lieAction D.Y) (Z.lieAction D.Y) i (hi.2 D.Y)]
    exact (congrArg hf.value (LinearMap.congr_fun hp (frac _ n x))).trans (hf.value_frac n x)

end Compatible
variable (E)

theorem fractionCofree_injective : (C).IsInjective := by
  intro X Z i f hi hinj hf
  obtain ⟨g,hg,he⟩ := (D.eval_comp E hf).extend i hi hinj
  refine ⟨D.lift hg,D.lift_intertwines hg,D.eval_ext E ?_ hf ?_⟩
  · exact ⟨fun k x => (congrArg (D.lift hg) (hi.1 k x)).trans ((D.lift_intertwines hg).1 k _),
      fun a x => (congrArg (D.lift hg) (hi.2 a x)).trans ((D.lift_intertwines hg).2 a _)⟩
  · exact he

local notation "T" => ModuleRep.lieAction (D.fractionCofree E) D.Y

/-- The identity on the cofree module extends to its localization. -/
theorem fractionCofree_retraction :
    ∃ p : (D.localized (C)).Space →ₗ[ℂ] (C).Space, (D.localized (C)).Intertwines (C) p ∧
      p.comp (frac (T) 0) = LinearMap.id := by
  let q := (D.eval_compatible E).value
  let f : (D.localized (C)).Space →ₗ[ℂ] (ℕ → E) :=
    LinearMap.pi fun n => q.comp (shift (T) ^ n)
  have hf : D.Compatible E (D.localized (C)) f := by
    intro n z
    change q ((shift (T) ^ (n+1)) (lieAction (C).lieAction D.Y D.nilpotent D.Y z)) =
      q ((shift (T) ^ n) z)
    rw [lieAction_self,pow_succ,Module.End.mul_apply]
    exact congrArg (fun y => q ((shift (T) ^ n) y)) (shift_op (T) z)
  refine ⟨D.lift hf,D.lift_intertwines hf,D.eval_ext E ?_ ⟨fun _ _ => rfl,fun _ _ => rfl⟩ ?_⟩
  · have hi := D.intertwines (C)
    exact ⟨fun k x => (congrArg (D.lift hf) (hi.1 k x)).trans ((D.lift_intertwines hf).1 k _),
      fun a x => (congrArg (D.lift hf) (hi.2 a x)).trans ((D.lift_intertwines hf).2 a _)⟩
  · apply LinearMap.ext
    intro x
    funext n
    change q ((shift (T) ^ n) (frac (T) 0 x)) = D.eval E x n
    have h : (shift (T) ^ n) (frac (T) 0 x) = frac (T) n x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,shift_frac]
    rw [h]
    exact (D.eval_compatible E).value_frac n x

theorem fractionCofree_bijective : Function.Bijective (T) := by
  obtain ⟨p,hp,he⟩ := D.fractionCofree_retraction E
  have hl : Function.LeftInverse p (frac (T) 0) := fun x => LinearMap.congr_fun he x
  have h := D.bijective (C)
  refine ⟨fun x y hxy => hl.injective (h.1 ?_),fun x => ?_⟩
  · exact ((D.intertwines (C)).2 D.Y x).symm.trans
      ((congrArg (frac (T) 0) hxy).trans ((D.intertwines (C)).2 D.Y y))
  · obtain ⟨y,hy⟩ := h.2 (frac (T) 0 x)
    exact ⟨p y,((hp.2 D.Y y).symm.trans (congrArg p hy)).trans (hl x)⟩

end Langlands.Archimedean.HarishChandraPair.WeightDenominator
