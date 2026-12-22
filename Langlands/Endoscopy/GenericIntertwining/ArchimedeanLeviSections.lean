import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentConstituents

/-! Smooth induction with the split part still in the coefficient representation. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive

universe u v w d b
variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {c : Component H G}
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}
  {P : ParabolicPair S} (σ : HilbertRepresentation.{v,d} P.leviSubgroup) (ν : P.ComplexDual)
local notation "γ" => S.coverOneParameter (MonoidHom.id H)

/-- Smooth law on the special group with an unsplit Levi representation. -/
def leviSections : Submodule ℂ (H → σ.Space) where
  carrier := {f | IsSmoothAlong γ f ∧
    ∀ (g : H) (m : P.coverM (MonoidHom.id H)) (X : P.splitPart) (n : P.coverN (MonoidHom.id H)),
      f (g * m * P.coverA (MonoidHom.id H) X * n) =
        Complex.exp (-(ν X + (P.rho X : ℂ))) •
        σ.action (P.splitPartExp (-X)) ((onZero σ).action (P.coverMIdHom m⁻¹) (f g))}
  zero_mem' := ⟨isSmoothAlong_zero, by simp⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun h m X n => by
    simp only [Pi.add_apply, hf.2 h m X n, hg.2 h m X n, map_add, smul_add]⟩
  smul_mem' z f hf := ⟨hf.1.const_smul z, fun h m X n => by
    simp only [Pi.smul_apply, hf.2 h m X n, map_smul]; exact smul_comm _ _ _⟩

theorem leviSections_stable : LeftStable (leviSections σ ν) := by
  intro x f
  refine ⟨?_, fun h m X n => ?_⟩
  · obtain ⟨D,h₀,hc,hd⟩ := f.property.1
    refine ⟨fun w h => D w (x⁻¹ * h), by simp only [h₀],
      fun w => (hc w).comp (continuous_const.mul continuous_id), fun i w h => ?_⟩
    simp only [← mul_assoc]
    exact hd i w (x⁻¹ * h)
  · simp only [← mul_assoc]
    exact f.property.2 (x⁻¹ * h) m X n

variable {σ}

theorem SplitAction.sections_eq {ξ : P.ComplexDual} (hξ : SplitAction σ ξ) :
    leviSections σ ν = P.normalizedInductionSmooth (onZero σ) (ν + ξ) := by
  have he (X : P.splitPart) (x : σ.Space) :
      Complex.exp (-(ν X + (P.rho X : ℂ))) • σ.action (P.splitPartExp (-X)) x =
      Complex.exp (-((ν + ξ) X + (P.rho X : ℂ))) • x := by
    rw [hξ, smul_smul, ← Complex.exp_add, map_neg]
    congr 2
    change _ = -(ν X + ξ X + _)
    ring
  apply SetLike.ext
  intro f
  constructor
  · intro hf
    exact ⟨hf.1,fun g m X n => (hf.2 g m X n).trans (he X _)⟩
  · intro hf
    exact ⟨hf.1,fun g m X n => (hf.2 g m X n).trans (he X _).symm⟩

theorem leviSections_map {σ' : HilbertRepresentation.{v,b} P.leviSubgroup}
    (T : σ.Space →L[ℂ] σ'.Space) (hT : ∀ m x, T (σ.action m x) = σ'.action m (T x))
    {f : H → σ.Space} (hf : f ∈ leviSections σ ν) : T ∘ f ∈ leviSections σ' ν := by
  refine ⟨?_, fun g m X n => ?_⟩
  · obtain ⟨D,h₀,hc,hd⟩ := hf.1
    exact ⟨fun w => T ∘ D w, by simp only [h₀],fun w => T.continuous.comp (hc w),
      fun i w h => (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd i w h)⟩
  · simp only [Function.comp_apply, hf.2, map_smul, hT]
    have he (z : P.zeroLeviSubgroup) (x : σ.Space) :
        T ((onZero σ).action z x) = (onZero σ').action z (T x) := hT ⟨z,z.property.1⟩ x
    rw [he]

namespace Realized
variable (r : c.Realized S R) (P : ParabolicPair S)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
  (π : HilbertRepresentation.{w,d} (r.fullLevi P hp)) (ν : P.ComplexDual)
local notation "C" => leviCharts r P hp
local notation "e" => selfOuter r P hp
local notation "D" => HilbertRepresentation.action π (Component.ε (leviCharts r P hp))
local notation "B" => onSubgroup (leviCharts r P hp) π

theorem reflect_involutive : Function.Involutive (D) := by
  intro x
  change (π.action (C).ε * π.action (C).ε) x = x
  rw [← map_mul, (C).square, map_one]; rfl

theorem reflect_action (m : P.leviSubgroup) (x : π.Space) :
    (D) ((B).action ((C).τ m) x) = (B).action m ((D) x) := by
  change (π.action (C).ε * π.action ((C).inc ((C).τ m))) x =
    (π.action ((C).inc m) * π.action (C).ε) x
  rw [← map_mul, ← map_mul, (C).mul_ε]

/-- The reflection preserves the law for an invariant twist even if the original
coefficient has several split characters. -/
theorem leviReflection (hν : (e).parameter ν = ν) :
    c.Reflection (leviSections (B) ν) (D) := by
  refine ⟨r.reflect_involutive P hp π, fun f => ⟨((e).smooth_pull (D) f.property.1).1, ?_⟩⟩
  intro h m X n
  let m' : P.coverM (MonoidHom.id H) := ⟨(e).levi (P.coverMIdHom m), ((e).levi (P.coverMIdHom m)).property⟩
  let n' : P.coverN (MonoidHom.id H) := ⟨_, ((e).radical n).mp n.property⟩
  have hm : c.τ (m : H) = (m' : H) := ((e).conjM (P.coverMIdHom m)).symm
  have hm' : P.coverMIdHom m'⁻¹ = (e).levi (P.coverMIdHom m⁻¹) := by
    rw [map_inv,map_inv,map_inv]; rfl
  have hz (z : P.zeroLeviSubgroup) (x : π.Space) :
      (D) ((onZero (B)).action ((e).levi z) x) = (onZero (B)).action z ((D) x) :=
    r.reflect_action P hp π ⟨z,z.property.1⟩ x
  have hX : ν ((e).split X) = ν X := DFunLike.congr_fun hν X
  have hs : P.splitPartExp (-((e).split X)) = (C).τ (P.splitPartExp (-X)) := by
    rw [r.reflect_split P hp, map_neg]
  dsimp only
  rw [map_mul, map_mul, map_mul, hm, ← (e).conjA, show c.τ (n : H) = (n' : H) from rfl,
    f.property.2, (e).rho, hX, map_smul, hs, r.reflect_action P hp π, hm', hz]

/-- Full smooth sections for an actual coefficient of the enlarged Levi. -/
abbrev fullSections := c.full (leviSections (B) ν) (some (D))

abbrev fullAction := c.action (leviSections (B) ν) (some (D)) (leviSections_stable (B) ν)

/-- An irreducible special restriction uses a single shifted twist. -/
theorem fullSections_eq {ξ : P.ComplexDual} (hξ : SplitAction (B) ξ) :
    r.fullSections P hp π ν = c.induced P (r.zeroCoefficient P hp π) (ν + ξ) (some (D)) := by
  unfold fullSections
  rw [hξ.sections_eq]

end Realized
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
