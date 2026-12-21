import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponents

/-! # Restriction, extension and the reflection equation for induced sections -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive

variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  (c : Component H G) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (W : Submodule ℂ (H → E)) (D : Option (E →L[ℂ] E))

/-- The extra right covariance is imposed only when the parabolic contains ε.
`W` carries the covariance under its intersection with `H`. -/
def full : Submodule ℂ (G → E) where
  carrier := {F | (∀ b, F ∘ c.chart b ∈ W) ∧ ∀ g, ∀ A ∈ D, F (g * c.ε) = A (F g)}
  zero_mem' := ⟨fun _ => W.zero_mem, by simp⟩
  add_mem' {F F'} h h' := ⟨fun b => W.add_mem (h.1 b) (h'.1 b), fun g A ha => by
    simp only [Pi.add_apply, h.2 g A ha, h'.2 g A ha, map_add]⟩
  smul_mem' z F h := ⟨fun b => W.smul_mem z (h.1 b), fun g A ha => by
    simp only [Pi.smul_apply, h.2 g A ha, map_smul]⟩

/-- The image of simultaneous restriction. -/
def image : Submodule ℂ (Bool → W) where
  carrier := {f | ∀ b h, ∀ A ∈ D, (f (!b)).val (c.τ h) = A ((f b).val h)}
  zero_mem' := by simp
  add_mem' {f f'} h h' b x A ha := by
    change (f (!b)).val (c.τ x) + (f' (!b)).val (c.τ x) = A ((f b).val x + (f' b).val x)
    rw [h b x A ha, h' b x A ha, map_add]
  smul_mem' z f h b x A ha := by
    change z • (f (!b)).val (c.τ x) = A (z • (f b).val x)
    rw [h b x A ha, map_smul]

def res (b : Bool) : c.full W D →ₗ[ℂ] W where
  toFun F := ⟨F.val ∘ c.chart b, F.property.1 b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem res_apply (b : Bool) (F : c.full W D) (h : H) :
    (c.res W D b F).val h = F.val (c.chart b h) := rfl

/-- Restriction in both charts, with inverse by gluing. -/
def restriction : c.full W D ≃ₗ[ℂ] c.image W D where
  toFun F := ⟨fun b => c.res W D b F, by
    intro b h A ha
    simpa only [res_apply, chart_ε] using F.property.2 (c.chart b h) A ha⟩
  invFun f := ⟨c.glue (fun b => (f.val b).val), by
    constructor
    · intro b
      simp only [Function.comp_def, glue_chart]
      exact (f.val b).property
    · intro g A ha
      obtain ⟨b,h,rfl⟩ := c.exists_chart g
      simp only [chart_ε, glue_chart]
      exact f.property b h A ha⟩
  left_inv F := Subtype.ext (c.glue_restrict F.val)
  right_inv f := Subtype.ext (funext fun b => Subtype.ext (funext fun h =>
    c.glue_chart (fun a => (f.val a).val) b h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem res_symm (f : c.image W D) (b : Bool) :
    c.res W D b ((c.restriction W D).symm f) = f.val b :=
  congrArg (fun u : c.image W D => u.val b) ((c.restriction W D).apply_symm_apply f)

theorem ext {F F' : c.full W D} (h : ∀ b, c.res W D b F = c.res W D b F') : F = F' :=
  (c.restriction W D).injective (Subtype.ext (funext h))

/-- No reflection in the parabolic. -/
def independent : c.full W none ≃ₗ[ℂ] (Bool → W) where
  toFun F b := c.res W none b F
  invFun f := (c.restriction W none).symm ⟨f, by intro _ _ _ h; cases h⟩
  left_inv F := (c.restriction W none).symm_apply_apply F
  right_inv f := funext fun b => c.res_symm W none ⟨f, by intro _ _ _ h; cases h⟩ b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {W} {A : E →L[ℂ] E}

theorem graph (F : c.full W (some A)) (h : H) :
    (c.res W (some A) true F).val h = A ((c.res W (some A) false F).val (c.τ h)) := by
  have e := (c.restriction W (some A) F).property false (c.τ h) A rfl
  rw [twist_twice] at e
  exact e

theorem graph_injective : Function.Injective (c.res W (some A) false) := by
  intro F F' h
  apply c.ext
  rintro (_ | _)
  · exact h
  · exact Subtype.ext (funext fun x => by rw [c.graph, c.graph, h])

/-- Compatibility of the action of the Levi reflection with the restricted
space. This also allows an exchange of two different split exponents. -/
structure Reflection (c : Component H G) (W : Submodule ℂ (H → E)) (A : E →L[ℂ] E) : Prop where
  inv : Function.Involutive A
  preserves : ∀ f : W, (fun h => A (f.val (c.τ h))) ∈ W

/-- The stable parabolic case. Reflection determines the second chart. -/
def stable (a : c.Reflection W A) : c.full W (some A) ≃ₗ[ℂ] W :=
  LinearEquiv.ofBijective (c.res W (some A) false) ⟨c.graph_injective, by
    intro f
    let p : Bool → W := fun b => if b then ⟨_, a.preserves f⟩ else f
    have hp : p ∈ c.image W (some A) := by
      rintro (_ | _) h B hb <;> obtain rfl := Option.mem_some_iff.mp hb
      · change A (f.val (c.τ (c.τ h))) = A (f.val h)
        rw [twist_twice]
      · exact (a.inv (f.val (c.τ h))).symm
    exact ⟨(c.restriction W (some A)).symm ⟨p,hp⟩, c.res_symm W (some A) ⟨p,hp⟩ false⟩⟩

@[simp] theorem stable_apply (a : c.Reflection W A) (F : c.full W (some A)) :
    c.stable a F = c.res W (some A) false F := rfl

@[simp] theorem extension_other (a : c.Reflection W A) (f : W) (h : H) :
    ((c.stable a).symm f).val (c.ε * c.inc h) = A (f.val (c.τ h)) := by
  change (c.res W (some A) true _).val h = _
  rw [c.graph, ← c.stable_apply a, LinearEquiv.apply_symm_apply]

/-- Stability of the restricted section space under left translations. -/
def LeftStable (W : Submodule ℂ (H → E)) : Prop :=
  ∀ (x : H) (f : W), (fun h => f.val (x⁻¹ * h)) ∈ W

variable (W)

theorem translate_mem (hW : LeftStable W) (u : G) (F : c.full W D) :
    (fun g => F.val (u⁻¹ * g)) ∈ c.full W D := by
  constructor
  · intro b
    obtain ⟨a,x,he⟩ := c.exists_chart (u⁻¹ * c.chart b 1)
    have eq (h : H) : u⁻¹ * c.chart b h = c.chart a (x * h) := by
      rw [chart_mul, he, mul_assoc, ← chart_mul, one_mul]
    simpa only [Function.comp_def, eq, inv_inv, res_apply] using
      hW x⁻¹ (c.res W D a F)
  · intro g A ha
    dsimp only
    rw [← mul_assoc, F.property.2 _ A ha]

def action (hW : LeftStable W) : Representation ℂ G (c.full W D) where
  toFun u :=
    { toFun F := ⟨_, c.translate_mem W D hW u F⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro F
    exact Subtype.ext (funext fun g => congrArg F.val (by simp : (1 : G)⁻¹ * g = g))
  map_mul' u v := by
    apply LinearMap.ext
    intro F
    exact Subtype.ext (funext fun g => congrArg F.val
      (by rw [mul_inv_rev, mul_assoc] : (u*v)⁻¹ * g = v⁻¹ * (u⁻¹ * g)))

theorem res_action_ε (hW : LeftStable W) (F : c.full W D) (b : Bool) :
    c.res W D b (c.action W D hW c.ε F) = c.res W D (!b) F := by
  refine Subtype.ext (funext fun h => congrArg F.val ?_)
  rw [inv_ε, ε_chart]

theorem res_action_inc (hW : LeftStable W) (F : c.full W D) (b : Bool) (x h : H) :
    (c.res W D b (c.action W D hW (c.inc x) F)).val h =
      (c.res W D b F).val ((if b then c.τ x else x)⁻¹ * h) := by
  change F.val ((c.inc x)⁻¹ * c.chart b h) = F.val _
  cases b
  · simp [chart]
  · simp only [chart, ite_true, map_mul, ← mul_assoc]
    rw [← map_inv c.inc, c.mul_ε, map_inv c.τ]

section Normalized
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {L : Type v} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  {R : RealReductiveGroup 𝔸 L} (c : Component L G) (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (D : Option (σ.Space →L[ℂ] σ.Space))

abbrev induced := c.full (P.normalizedInductionSmooth σ ν) D

/-- The normalized law on the entire group. The three connected factors are
those for the parabolic pair of `L`. -/
theorem mem_induced_iff [IsTopologicalGroup G] (F : G → σ.Space) :
    F ∈ c.induced P σ ν D ↔
      IsSmoothAlong (c.curves (R.coverOneParameter (MonoidHom.id L))) F ∧
      (∀ (g : G) (m : P.coverM (MonoidHom.id L)) (X : P.splitPart) (n : P.coverN (MonoidHom.id L)),
        F (g * c.inc m * c.inc (P.coverA (MonoidHom.id L) X) * c.inc n) =
          Complex.exp (-(ν X + (P.rho X : ℂ))) • σ.action (P.coverMIdHom m⁻¹) (F g)) ∧
      ∀ g, ∀ A ∈ D, F (g * c.ε) = A (F g) := by
  rw [c.smooth_iff]
  constructor
  · rintro ⟨hf,he⟩
    refine ⟨fun b => (hf b).1, ?_, he⟩
    intro g m X n
    obtain ⟨b,h,rfl⟩ := c.exists_chart g
    rw [← c.chart_mul, ← c.chart_mul, ← c.chart_mul]
    exact (hf b).2 h m X n
  · rintro ⟨hs,hf,he⟩
    refine ⟨fun b => ⟨hs b, ?_⟩, he⟩
    intro h m X n
    simp only [Function.comp_apply, chart_mul]
    exact hf (c.chart b h) m X n

abbrev induction : Representation ℂ G (c.induced P σ ν D) :=
  c.action (P.normalizedInductionSmooth σ ν) D
    (fun x f => ParabolicPair.translate_mem_normalizedInductionSmooth x f.property)

theorem res_induction (F : c.induced P σ ν D) (b : Bool) (x : L) :
    c.res _ D b (c.induction P σ ν D (c.inc x) F) =
      Ind P σ ν (if b then c.τ x else x) (c.res _ D b F) := by
  refine Subtype.ext (funext fun h => ?_)
  exact c.res_action_inc _ D
    (fun y f => ParabolicPair.translate_mem_normalizedInductionSmooth y f.property) F b x h

end Normalized
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
