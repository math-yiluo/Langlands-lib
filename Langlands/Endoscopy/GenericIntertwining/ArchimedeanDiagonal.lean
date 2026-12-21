import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOuter

/-! # Operators on the two restrictions of induced sections -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive

variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  (c : Component H G) {E V U : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup U] [NormedSpace ℂ U]
  {W : Submodule ℂ (H → E)} {Y : Submodule ℂ (H → V)} {Z : Submodule ℂ (H → U)}
  (D : Option (E →L[ℂ] E)) (D' : Option (V →L[ℂ] V)) (D'' : Option (U →L[ℂ] U))

/-- The condition on an operator on the subgroup for acting on both charts. -/
def Compatible (T : W →ₗ[ℂ] Y) : Prop :=
  ∀ F : c.full W D, (fun b => T (c.res W D b F)) ∈ c.image Y D'

theorem compatible_none (T : W →ₗ[ℂ] Y) : c.Compatible D none T := by
  intro _ _ _ _ h
  cases h

/-- Apply a linear map in each chart and glue on the full group. -/
def diagonal (T : W →ₗ[ℂ] Y) (h : c.Compatible D D' T) :
    c.full W D →ₗ[ℂ] c.full Y D' :=
  (c.restriction Y D').symm.toLinearMap.comp
    (show c.full W D →ₗ[ℂ] c.image Y D' from
      { toFun F := ⟨_, h F⟩
        map_add' F F' := Subtype.ext (funext fun b => map_add T (c.res W D b F) (c.res W D b F'))
        map_smul' z F := Subtype.ext (funext fun b => map_smul T z (c.res W D b F)) })

@[simp] theorem res_diagonal (T : W →ₗ[ℂ] Y) (h : c.Compatible D D' T) (F : c.full W D) (b : Bool) :
    c.res Y D' b (c.diagonal D D' T h F) = T (c.res W D b F) :=
  c.res_symm Y D' ⟨_, h F⟩ b

variable {c D D' D''} {T : W →ₗ[ℂ] Y} {S : Y →ₗ[ℂ] Z}

theorem Compatible.comp (hs : c.Compatible D' D'' S) (ht : c.Compatible D D' T) :
    c.Compatible D D'' (S.comp T) := by
  intro F
  simpa only [res_diagonal, LinearMap.comp_apply] using hs (c.diagonal D D' T ht F)

theorem diagonal_comp (hs : c.Compatible D' D'' S) (ht : c.Compatible D D' T) :
    c.diagonal D D'' (S.comp T) (hs.comp ht) =
      (c.diagonal D' D'' S hs).comp (c.diagonal D D' T ht) := by
  apply LinearMap.ext
  intro F
  apply c.ext
  intro b
  simp only [LinearMap.comp_apply, res_diagonal]

theorem Compatible.smul (ht : c.Compatible D D' T) (z : ℂ) : c.Compatible D D' (z • T) := by
  intro F
  exact (c.image Y D').smul_mem z (ht F)

theorem diagonal_smul (ht : c.Compatible D D' T) (z : ℂ) :
    c.diagonal D D' (z • T) (ht.smul z) = z • c.diagonal D D' T ht := by
  apply LinearMap.ext
  intro F
  apply c.ext
  intro b
  simp only [LinearMap.smul_apply, res_diagonal, map_smul]

theorem diagonal_id (h : c.Compatible D D (LinearMap.id : W →ₗ[ℂ] W)) :
    c.diagonal D D LinearMap.id h = LinearMap.id := by
  apply LinearMap.ext
  intro F
  apply c.ext
  intro b
  rw [res_diagonal]
  rfl

/-- Pointwise operator identities pass to the glued maps. -/
theorem diagonal_mul_eq {R : W →ₗ[ℂ] Z} (hs : c.Compatible D' D'' S)
    (ht : c.Compatible D D' T) (hr : c.Compatible D D'' R) (hm : R = S.comp T) :
    c.diagonal D D'' R hr = (c.diagonal D' D'' S hs).comp (c.diagonal D D' T ht) := by
  subst R
  exact diagonal_comp hs ht

/-- Descent as a full-group intertwiner for an intertwiner on the subgroup. -/
def intertwiner (hW : LeftStable W) (hY : LeftStable Y) (ht : c.Compatible D D' T)
    (hT : ∀ (x : H) (f : W) (g : W), (∀ y, g.val y = f.val (x⁻¹ * y)) →
      ∀ y, (T g).val y = (T f).val (x⁻¹ * y)) :
    (c.action W D hW).IntertwiningMap (c.action Y D' hY) where
  toLinearMap := c.diagonal D D' T ht
  isIntertwining' u := by
    let L := c.diagonal D D' T ht
    let r := c.action W D hW
    let r' := c.action Y D' hY
    have hi (x : H) (F : c.full W D) : L (r (c.inc x) F) = r' (c.inc x) (L F) := by
      apply c.ext
      intro b
      apply Subtype.ext
      funext y
      dsimp only [r, r', L]
      rw [res_diagonal, res_action_inc, res_diagonal]
      exact hT _ _ _ (c.res_action_inc W D hW F b x) y
    have he (F : c.full W D) : L (r c.ε F) = r' c.ε (L F) := by
      apply c.ext
      intro b
      dsimp only [r, r', L]
      rw [res_diagonal, res_action_ε, res_action_ε, res_diagonal]
    apply LinearMap.ext
    intro F
    change L (r u F) = r' u (L F)
    rcases c.cover u with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact hi x F
    · rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, he, hi]

section Normalized
universe u v w w'
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {L : Type v} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  {R : RealReductiveGroup 𝔸 L} {c : Component L G} {P Q : ParabolicPair R}
  {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {τ : HilbertRepresentation.{v,w'} Q.zeroLeviSubgroup} {μ : Q.ComplexDual}
  {D : Option (σ.Space →L[ℂ] σ.Space)} {D' : Option (τ.Space →L[ℂ] τ.Space)}

/-- A connected intertwiner preserving the two chart equations gives the
unique full intertwiner acting by it in both charts. -/
def lift (T : (Ind P σ ν).IntertwiningMap (Ind Q τ μ)) (h : c.Compatible D D' T.toLinearMap) :
    (c.induction P σ ν D).IntertwiningMap (c.induction Q τ μ D') :=
  intertwiner (fun y f => ParabolicPair.translate_mem_normalizedInductionSmooth y f.property)
    (fun y f => ParabolicPair.translate_mem_normalizedInductionSmooth y f.property) h (by
      intro x f g hg y
      have eq : g = Ind P σ ν x f := Subtype.ext (funext hg)
      subst g
      exact congrArg (fun t : Q.normalizedInductionSmooth τ μ => t.val y)
        (DFunLike.congr_fun (T.isIntertwining' x) f))

@[simp] theorem res_lift (T : (Ind P σ ν).IntertwiningMap (Ind Q τ μ))
    (h : c.Compatible D D' T.toLinearMap) (F : c.induced P σ ν D) (b : Bool) :
    c.res _ D' b (lift T h F) = T (c.res _ D b F) := c.res_diagonal D D' _ h F b

theorem lift_ext (T : (Ind P σ ν).IntertwiningMap (Ind Q τ μ)) (h : c.Compatible D D' T.toLinearMap)
    (S : (c.induction P σ ν D).IntertwiningMap (c.induction Q τ μ D'))
    (hs : ∀ F, c.res _ D' false (S F) = T (c.res _ D false F)) : S = lift T h := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply c.ext
  rintro (_ | _)
  · exact (hs F).trans (res_lift T h F false).symm
  · have he := hs (c.induction P σ ν D c.ε F)
    rw [S.isIntertwining] at he
    unfold induction at he
    erw [res_action_ε, res_action_ε] at he
    exact he.trans (res_lift T h F true).symm

variable [IsTopologicalGroup G] {S : ParabolicPair R} (e : c.Outer P S)

/-- First translate by the reflection, then apply the connected operator. -/
def liftOuter (T : (Ind S (e.act σ) (e.parameter ν)).IntertwiningMap (Ind Q τ μ))
    (h : c.Compatible D D' T.toLinearMap) :
    (c.induction P σ ν D).IntertwiningMap (c.induction Q τ μ D') :=
  (lift T h).comp (e.left σ ν D)

theorem res_liftOuter (T : (Ind S (e.act σ) (e.parameter ν)).IntertwiningMap (Ind Q τ μ))
    (h : c.Compatible D D' T.toLinearMap) (F : c.induced P σ ν D) (b : Bool) :
    c.res _ D' b (liftOuter e T h F) = T (e.translateByτ σ ν (c.res _ D (!b) F)) := by
  change c.res _ D' b (lift T h (e.left σ ν D F)) = _
  rw [res_lift, e.res_left]

end Normalized
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
