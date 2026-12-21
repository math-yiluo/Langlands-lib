import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRestriction
import Langlands.Representation.Archimedean.CoverInductionParameter

/-! # Pullback by the orthogonal reflection on smooth induction -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {R : RealReductiveGroup 𝔸 H} {G : Type*} [Group G] [TopologicalSpace G]
  {c : Component H G} {P Q : ParabolicPair R}

/-- Transport by the involution on the special orthogonal group. The pullbacks
are from the target parabolic pair to the source. -/
structure Outer (c : Component H G) (P Q : ParabolicPair R) where
  lie : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra
  exp : ∀ X, c.τ (R.exp X) = R.exp (lie X)
  compact : ∀ k ∈ R.maximalCompact, c.τ k ∈ R.maximalCompact
  levi : Q.zeroLeviSubgroup ≃ₜ* P.zeroLeviSubgroup
  split : Q.splitPart ≃ₗ[ℝ] P.splitPart
  conjM : ∀ m, (levi m : H) = c.τ (m : H)
  conjA : ∀ X, P.coverA (MonoidHom.id H) (split X) = c.τ (Q.coverA (MonoidHom.id H) X)
  radical : ∀ n, n ∈ Q.coverN (MonoidHom.id H) ↔ c.τ n ∈ P.coverN (MonoidHom.id H)
  rho : ∀ X, P.rho (split X) = Q.rho X

namespace Outer
variable (e : c.Outer P Q)

/-- Reverse the action on parabolic pairs. -/
def symm : c.Outer Q P where
  lie := e.lie.symm
  exp X := by rw [← c.twist_twice (R.exp (e.lie.symm X)), e.exp (e.lie.symm X), e.lie.apply_symm_apply]
  compact := e.compact
  levi := e.levi.symm
  split := e.split.symm
  conjM m := by
    have h := congrArg c.τ (e.conjM (e.levi.symm m))
    rw [e.levi.apply_symm_apply, twist_twice] at h
    exact h.symm
  conjA X := by
    have h := congrArg c.τ (e.conjA (e.split.symm X))
    rw [e.split.apply_symm_apply, twist_twice] at h
    exact h.symm
  radical n := by rw [e.radical, twist_twice]
  rho X := by rw [← e.rho, e.split.apply_symm_apply]

variable (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

abbrev act : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup :=
  σ.comap e.levi.toMonoidHom e.levi.continuous

def parameter : Q.ComplexDual :=
  (show P.splitPart →ₗ[ℝ] ℂ from ν).comp e.split.toLinearMap

@[simp] theorem parameter_apply (X : Q.splitPart) : e.parameter ν X = ν (e.split X) := rfl

@[simp] theorem symm_parameter : e.symm.parameter (e.parameter ν) = ν := by
  exact LinearMap.ext fun X => congrArg ν (e.split.apply_symm_apply X)

theorem imaginary_iff : (∀ X, (e.parameter ν X).re = 0) ↔ ∀ X, (ν X).re = 0 := by
  refine ⟨fun h X => ?_, fun h X => h (e.split X)⟩
  simpa only [parameter_apply, e.split.apply_symm_apply] using h (e.split.symm X)

local notation "γ" => R.coverOneParameter (MonoidHom.id H)

include e in
theorem curve (X : R.lieAlgebra) (t : ℝ) :
    c.τ (γ X (.ofAdd t)) = γ (e.lie X) (.ofAdd t) := by
  rw [RealReductiveGroup.coverOneParameter, RealReductiveGroup.coverOneParameter,
    ParabolicPair.oneParameterLift_id_apply, ParabolicPair.oneParameterLift_id_apply,
    e.exp, map_smul]

section Smooth
variable [IsTopologicalGroup G] {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] (A : E →L[ℂ] V)

include e in
theorem smooth_pull {f : H → E} (hf : IsSmoothAlong γ f) :
    IsSmoothAlong γ (fun h => A (f (c.τ h))) ∧ ∀ w h,
      iteratedRightDerivative γ w (fun x => A (f (c.τ x))) h =
        A (iteratedRightDerivative γ (w.map e.lie) f (c.τ h)) := by
  obtain ⟨D, hd, hc, hd'⟩ := hf
  let B (w : List R.lieAlgebra) (h : H) := A (D (w.map e.lie) (c.τ h))
  have hB : B [] = (fun h => A (f (c.τ h))) := by simp only [B, List.map_nil, hd]
  have hB' (i : R.lieAlgebra) (w : List R.lieAlgebra) (h : H) :
      HasDerivAt (fun t : ℝ => B w (h * γ i (.ofAdd t))) (B (i :: w) h) 0 := by
    simp only [B, List.map_cons, map_mul, e.curve]
    exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hd' (e.lie i) (w.map e.lie) (c.τ h))
  refine ⟨⟨B,hB,fun w => A.continuous.comp ((hc _).comp c.continuous_twist), hB'⟩, ?_⟩
  intro w h
  rw [iteratedRightDerivative_eq_witness γ B hB hB', iteratedRightDerivative_eq_witness γ D hd hd']

include e in
theorem family_pull {T : Type*} [TopologicalSpace T] {f : T → H → E}
    (hs : ∀ t, IsSmoothAlong γ (f t)) (hf : SmoothFamily γ f) :
    SmoothFamily γ (fun t h => A (f t (c.τ h))) := by
  intro w
  simp only [(e.smooth_pull A (hs _)).2]
  exact A.continuous.comp ((hf _).comp (continuous_fst.prodMk (c.continuous_twist.comp continuous_snd)))

end Smooth

variable [IsTopologicalGroup G]

/-- A simultaneous transport of the section and its inducing space. -/
def pull {τ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup} (A : σ.Space →L[ℂ] τ.Space)
    (ha : ∀ m v, A (σ.action (e.levi m) v) = τ.action m (A v)) :
    P.normalizedInductionSmooth σ ν →ₗ[ℂ] Q.normalizedInductionSmooth τ (e.parameter ν) where
  toFun f := ⟨fun h => A (f.val (c.τ h)), by
    refine ⟨(e.smooth_pull A f.property.1).1, ?_⟩
    intro h m X n
    let m' : P.coverM (MonoidHom.id H) := ⟨e.levi (Q.coverMIdHom m), (e.levi (Q.coverMIdHom m)).property⟩
    let n' : P.coverN (MonoidHom.id H) := ⟨_, (e.radical n).mp n.property⟩
    have hm : c.τ (m : H) = (m' : H) := (e.conjM (Q.coverMIdHom m)).symm
    have hm' : P.coverMIdHom m'⁻¹ = e.levi (Q.coverMIdHom m⁻¹) := by
      rw [map_inv, map_inv, map_inv]
      rfl
    dsimp only
    rw [map_mul, map_mul, map_mul, hm, ← e.conjA, show c.τ (n : H) = (n' : H) from rfl,
      f.property.2, e.rho, map_smul]
    change _ • A (σ.action (P.coverMIdHom m'⁻¹) _) = _
    rw [hm', ha]
    rfl⟩
  map_add' f g := Subtype.ext (funext fun h => map_add A (f.val (c.τ h)) (g.val (c.τ h)))
  map_smul' z f := Subtype.ext (funext fun h => map_smul A z (f.val (c.τ h)))

/-- Precomposition by the outer automorphism, without changing the target vector. -/
def translateByτ : P.normalizedInductionSmooth σ ν →ₗ[ℂ]
    Q.normalizedInductionSmooth (e.act σ) (e.parameter ν) :=
  e.pull σ ν (τ := e.act σ) (.id ℂ σ.Space) (fun _ _ => rfl)

@[simp] theorem translateByτ_apply (f : P.normalizedInductionSmooth σ ν) (h : H) :
    (e.translateByτ σ ν f).val h = f.val (c.τ h) := rfl

variable (D : Option (σ.Space →L[ℂ] σ.Space))

private theorem left_mem (F : c.induced P σ ν D) :
    (fun g => F.val (g * c.ε)) ∈ c.induced Q (e.act σ) (e.parameter ν) D := by
  constructor
  · intro b
    simp only [Function.comp_def, c.chart_ε]
    exact (e.translateByτ σ ν (c.res _ D (!b) F)).property
  · intro g A ha
    exact F.property.2 (g * c.ε) A ha

/-- The full operator `L(ε)` in inverted coordinates. -/
def left : (c.induction P σ ν D).IntertwiningMap
    (c.induction Q (e.act σ) (e.parameter ν) D) where
  toLinearMap :=
    { toFun F := ⟨_, e.left_mem σ ν D F⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  isIntertwining' g := by
    apply LinearMap.ext
    intro F
    exact Subtype.ext (funext fun h => congrArg F.val (mul_assoc g⁻¹ h c.ε).symm)

theorem left_apply (F : c.induced P σ ν D) (g : G) :
    (e.left σ ν D F).val g = F.val (g * c.ε) := rfl

theorem res_left (F : c.induced P σ ν D) (b : Bool) :
    c.res _ D b (e.left σ ν D F) = e.translateByτ σ ν (c.res _ D (!b) F) := by
  exact Subtype.ext (funext fun h => congrArg F.val (c.chart_ε b h))

/-- For `P` fixed by the reflection, a Levi involution intertwining the zero
Levi actions gives the graph condition at an invariant split exponent. -/
theorem reflection (a : c.Outer P P) (A : σ.Space →L[ℂ] σ.Space) (hi : Function.Involutive A)
    (hA : ∀ m v, A (σ.action (a.levi m) v) = σ.action m (A v)) (hν : a.parameter ν = ν) :
    c.Reflection (P.normalizedInductionSmooth σ ν) A := by
  refine ⟨hi, fun f => ?_⟩
  have h := (a.pull σ ν (τ := σ) A hA f).property
  change (fun h => A (f.val (c.τ h))) ∈ P.normalizedInductionSmooth σ (a.parameter ν) at h
  rwa [hν] at h

end Outer
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
