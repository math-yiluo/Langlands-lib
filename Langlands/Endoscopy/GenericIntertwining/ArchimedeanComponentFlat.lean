import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDiagonal
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPicture

/-! # Flat transport of full orthogonal sections and operators -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive Langlands.Archimedean

universe u v b d
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {R : RealReductiveGroup 𝔸 H} {G : Type*} [Group G] [TopologicalSpace G]
  {c : Component H G} {P Q S : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν x z : P.ComplexDual}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup} {μ y : Q.ComplexDual}
  {D : Option (σ.Space →L[ℂ] σ.Space)} {D' : Option (τ.Space →L[ℂ] τ.Space)}

/-- Admissible parameters for flat sections with fixed reflection data. -/
def FlatAt (c : Component H G) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (D : Option (σ.Space →L[ℂ] σ.Space)) (ν : P.ComplexDual) : Prop :=
  ∀ A ∈ D, (∀ k ∈ R.maximalCompact, c.τ k ∈ R.maximalCompact) ∧
    c.Reflection (P.normalizedInductionSmooth σ ν) A

theorem flatAt_none : c.FlatAt σ none ν := by intro _ h; cases h

theorem Outer.flatAt [IsTopologicalGroup G] (a : c.Outer P P) {A : σ.Space →L[ℂ] σ.Space}
    (hi : Function.Involutive A) (hA : ∀ m v, A (σ.action (a.levi m) v) = σ.action m (A v))
    (hν : a.parameter ν = ν) : c.FlatAt σ (some A) ν := by
  intro B hB
  obtain rfl := Option.mem_some_iff.mp hB
  exact ⟨a.compact, a.reflection σ ν A hi hA hν⟩

theorem ext_compact_charts {F F' : c.induced P σ ν D}
    (h : ∀ b, ∀ k : R.maximalCompact, F.val (c.chart b k) = F'.val (c.chart b k)) : F = F' :=
  c.ext _ D fun b => ext_compact σ ν (h b)

theorem compatible_flat (hν : c.FlatAt σ D ν) (x : P.ComplexDual) :
    c.Compatible D D (flatTransport σ x ν).toLinearMap := by
  intro F b t A hA
  let f := fun i => flatTransport σ x ν (c.res _ D i F)
  obtain ⟨hk, ha⟩ := hν A hA
  let g : P.normalizedInductionSmooth σ ν := ⟨_, ha.preserves (f b)⟩
  have e : f (!b) = g := by
    apply ext_compact
    intro k
    change (flatTransport σ x ν (c.res _ D (!b) F)).val k =
      A ((flatTransport σ x ν (c.res _ D b F)).val (c.τ k))
    rw [flatTransport_compact, flatTransport_compact σ x ν _ ⟨c.τ k, hk _ k.property⟩]
    have hr := (c.restriction _ _ F).property b (c.τ k) A hA
    rw [twist_twice] at hr
    exact hr
  change (f (!b)).val (c.τ t) = A ((f b).val t)
  rw [e]
  change A ((f b).val (c.τ (c.τ t))) = _
  rw [twist_twice]

/-- Flat transport of the two charts, with inverse given by reversing the parameters. -/
def flat (hx : c.FlatAt σ D x) (hν : c.FlatAt σ D ν) :
    c.induced P σ x D ≃ₗ[ℂ] c.induced P σ ν D where
  toLinearMap := c.diagonal D D _ (compatible_flat hν x)
  invFun := c.diagonal D D _ (compatible_flat hx ν)
  left_inv F := by
    apply c.ext
    intro b
    simp only [LinearMap.toFun_eq_coe, res_diagonal, LinearEquiv.coe_coe, flatTransport_trans,
      flatTransport_self]
  right_inv F := by
    apply c.ext
    intro b
    simp only [LinearMap.toFun_eq_coe, res_diagonal, LinearEquiv.coe_coe, flatTransport_trans,
      flatTransport_self]

variable (hx : c.FlatAt σ D x) (hν : c.FlatAt σ D ν) (hz : c.FlatAt σ D z)

@[simp] theorem res_flat (F : c.induced P σ x D) (b : Bool) :
    c.res _ D b (flat hx hν F) = flatTransport σ x ν (c.res _ D b F) :=
  c.res_diagonal D D _ (compatible_flat hν x) F b

@[simp] theorem flat_compact (F : c.induced P σ x D) (b : Bool) (k : R.maximalCompact) :
    (flat hx hν F).val (c.chart b k) = F.val (c.chart b k) := by
  change (c.res _ D b (flat hx hν F)).val k = _
  rw [res_flat, flatTransport_compact, res_apply]

@[simp] theorem flat_self (F : c.induced P σ x D) : flat hx hx F = F :=
  ext_compact_charts (flat_compact hx hx F)

@[simp] theorem flat_trans (F : c.induced P σ x D) :
    flat hν hz (flat hx hν F) = flat hx hz F := by
  apply c.ext
  intro b
  rw [res_flat, res_flat, res_flat, flatTransport_trans]

variable (hy : c.FlatAt τ D' y) (hμ : c.FlatAt τ D' μ)

/-- Read a full-group intertwiner in fixed smooth induction spaces. -/
def picture (T : (c.induction P σ ν D).IntertwiningMap (c.induction Q τ μ D')) :
    c.induced P σ x D →ₗ[ℂ] c.induced Q τ y D' :=
  (flat hμ hy).toLinearMap.comp (T.toLinearMap.comp (flat hx hν).toLinearMap)

@[simp] theorem res_picture_lift (T : (Ind P σ ν).IntertwiningMap (Ind Q τ μ))
    (h : c.Compatible D D' T.toLinearMap) (F : c.induced P σ x D) (b : Bool) :
    c.res _ D' b (picture hx hν hy hμ (lift T h) F) = inPicture x y T (c.res _ D b F) := by
  change c.res _ D' b (flat hμ hy (lift T h (flat hx hν F))) = _
  rw [res_flat, res_lift, res_flat, inPicture_apply]

include hν hy in
theorem compatible_picture (T : (Ind P σ ν).IntertwiningMap (Ind Q τ μ))
    (h : c.Compatible D D' T.toLinearMap) : c.Compatible D D' (inPicture x y T) :=
  (compatible_flat hy μ).comp (h.comp (compatible_flat hν x))

include hx hμ in
theorem compatible_of_picture (T : (Ind P σ ν).IntertwiningMap (Ind Q τ μ))
    (h : c.Compatible D D' (inPicture x y T)) : c.Compatible D D' T.toLinearMap := by
  have he : (flatTransport τ y μ).toLinearMap.comp
      ((inPicture x y T).comp (flatTransport σ ν x).toLinearMap) = T.toLinearMap := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, inPicture_apply, flatTransport_trans,
      flatTransport_self]
    rfl
  rw [← he]
  exact (compatible_flat hμ y).comp (h.comp (compatible_flat hx ν))

variable [IsTopologicalGroup G] (e : c.Outer P S)

theorem Outer.translateByτ_flat (f : P.normalizedInductionSmooth σ x) (ν : P.ComplexDual) :
    e.translateByτ σ ν (flatTransport σ x ν f) =
      flatTransport (e.act σ) (e.parameter x) (e.parameter ν) (e.translateByτ σ x f) := by
  apply ext_compact
  intro k
  rw [flatTransport_compact, Outer.translateByτ_apply, Outer.translateByτ_apply]
  exact flatTransport_compact σ x ν f ⟨_, e.compact _ k.property⟩

theorem res_picture_liftOuter
    (T : (Ind S (e.act σ) (e.parameter ν)).IntertwiningMap (Ind Q τ μ))
    (h : c.Compatible D D' T.toLinearMap) (F : c.induced P σ x D) (b : Bool) :
    c.res _ D' b (picture hx hν hy hμ (liftOuter e T h) F) =
      inPicture (e.parameter x) y T (e.translateByτ σ x (c.res _ D (!b) F)) := by
  change c.res _ D' b (flat hμ hy (liftOuter e T h (flat hx hν F))) = _
  rw [res_flat, res_liftOuter, res_flat, e.translateByτ_flat, inPicture_apply]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
