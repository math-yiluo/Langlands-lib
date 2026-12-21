import Langlands.Endoscopy.CoTempered.StageDescent
import Langlands.Endoscopy.CoTempered.OuterDescentProof
import Langlands.Endoscopy.GenericIntertwining.NormalizedStepProof
import Langlands.Endoscopy.GenericIntertwining.ProductLeviSecondFactorProof

/-! # The stage maps from the normalized steps -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining
open scoped TensorProduct

universe u v w i g r o k n m v₁ v₂ u₁

namespace MainDiagram.OuterLine

variable {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    {P Q : Inducing.{g,r} G} {U : Type r} [AddCommGroup U] [Module ℂ U]
    {X : Type r} {Y : Type (max g r)} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {view : P.Sec →ₗ[ℂ] (G → U ⊗[ℂ] Y)} {e : X →ₗ[ℂ] Y}
    {a : Module.End ℂ P.Sec} {b : Module.End ℂ Q.Sec}

/-- The outer line transports `includeImage` through the two representation
isomorphisms to include the sections of `Q` in the sections of `P`. -/
def incl (Λ : OuterLine.{g,r,v₁,v₂} P Q U view e a b) : Q.act.IntertwiningMap P.act :=
  Λ.bridgeP.symm.toIntertwiningMap.comp
    ((Λ.F 0).left.includeImage.comp Λ.bridgeQ.toIntertwiningMap)

theorem incl_apply (Λ : OuterLine.{g,r,v₁,v₂} P Q U view e a b) (f : Q.Sec) :
    Λ.incl f = Λ.bridgeP.symm ((Λ.F 0).left.includeImage (Λ.bridgeQ f)) :=
  rfl

/-- The final reflection of an outer line descends through its inclusion. -/
def stageInclusion (h : OuterDescentStatement.{g,r,v₁,v₂})
    (Λ : OuterLine.{g,r,v₁,v₂} P Q U view e a b) : StageInclusion P Q U view e a b where
  value := Λ.value
  incl := Λ.incl
  injective := by
    intro f f' hf
    simp only [incl_apply] at hf
    exact Λ.bridgeQ.injective (Λ.injective (Λ.bridgeP.symm.injective hf))
  values := fun f x => (congrArg (fun y => view y x) (Λ.incl_apply f)).trans (Λ.values f x)
  last := by
    intro f
    let _ := Λ.measN
    let _ := Λ.measMax
    let _ := Λ.measRef
    have := Λ.borelN
    have := Λ.borelMax
    have := Λ.borelRef
    have := Λ.haar
    have hd := (h Λ.reflection Λ.closed Λ.μ Λ.ν Λ.ν₀ Λ.u₀ Λ.same Λ.pushMax Λ.pushRef Λ.F Λ.H
      Λ.K Λ.B Λ.c Λ.convergent Λ.regular Λ.multiplied Λ.continuous).2 Λ.eD Λ.eO Λ.extension
      (Λ.bridgeQ f)
    have h₁ : Λ.bridgeP (Λ.incl f) = (Λ.F 0).left.includeImage (Λ.bridgeQ f) := by
      rw [incl_apply]
      exact Λ.bridgeP.apply_symm_apply _
    have h₂ : Λ.bridgeQ (b f) = Λ.eO ((Λ.F 0).maximal (Λ.bridgeQ f)) := by
      rw [Λ.opQ]
      exact Λ.bridgeQ.apply_symm_apply _
    rw [Λ.opP, h₁, hd, incl_apply, h₂]

end MainDiagram.OuterLine

namespace StageView

variable {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
    {H₁ : Type u₁} {H₂ : Type g} [Group H₁] [Group H₂] [TopologicalSpace H₁]
    [TopologicalSpace H₂] [LocallyCompactSpace H₁] [LocallyCompactSpace H₂]
    [NonarchimedeanGroup H₁] [NonarchimedeanGroup H₂]
    {P : Inducing.{g,r} G} {P₁ : Subgroup H₁} {P₂ : Subgroup H₂}
    {W₁ W₂ : Type r} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]

section

variable {σ₁ : Representation ℂ P₁ W₁} {σ₂ : Representation ℂ P₂ W₂}
    [CompactSpace (Induction.LeftQuotient P₁)] [CompactSpace (Induction.LeftQuotient P₂)]

/-- A section is determined by its staged view. -/
theorem view_injective (X : StageView P σ₁ σ₂) : Function.Injective X.view :=
  X.product.view_injective.comp X.bridge.injective

theorem view_apply (X : StageView P σ₁ σ₂) (f : P.Sec) (x : G) :
    X.view f x = X.product.view (X.bridge f) x := by
  simp only [view, LinearMap.comp_apply, LinearEquiv.coe_coe]

/-- The view of a section of `P` read in the product structure `Y` at zero,
when `Y` differs from the structure of `X` by `id ⊗ start⁻¹`. -/
theorem view_start (X : StageView P σ₁ σ₂) {σ₂' : Representation ℂ P₂ W₂}
    (Y : ProductLevi X.source (Refinement.family X.source X.π X.smooth 0) X.θ σ₁ σ₂')
    (start : Induction.SmoothFunctions P₂ σ₂' ≃ₗ[ℂ] Induction.SmoothFunctions P₂ σ₂)
    (initial : ∀ t, X.product.equiv t =
      Y.equiv (TensorProduct.map LinearMap.id start.symm.toLinearMap t))
    (F : X.source.direct (Refinement.family X.source X.π X.smooth 0)) (x : G) :
    Y.view F x = TensorProduct.map LinearMap.id start.symm.toLinearMap (X.product.view F x) := by
  rw [ProductLevi.view_apply, ← X.product.equiv_view F x, initial,
    Representation.Equiv.symm_apply_apply]

/-- An inner reflection with a second factor realization acts on staged views
by `id ⊗ b`. -/
theorem InnerLine.SecondFactor.view_op
    (h₁ : NormalizedStepStatement.{g,r})
    (h₂ : ProductLevi.SecondNormalizedStatement.{g,r,u₁,g,r,r,g})
    {X : StageView P σ₁ σ₂} {a : Module.End ℂ P.Sec} {Λ : X.InnerLine a}
    {b : Module.End ℂ (Induction.SmoothFunctions P₂ σ₂)} (Φ : Λ.SecondFactor b)
    (f : P.Sec) (x : G) :
    X.view (a f) x = TensorProduct.map LinearMap.id b (X.view f x) := by
  have := Λ.compact
  let _ := Λ.measAmbient
  let _ := Λ.measInner
  have := Λ.borelAmbient
  have := Λ.borelInner
  have := Φ.compact'
  let _ := Φ.measFactor
  let _ := Φ.groupM
  let _ := Φ.topM
  have hR : Λ.R 0 = Refinement.induce (Λ.J 0) :=
    h₁ X.source X.source Λ.w Λ.K Λ.mem Λ.closed Λ.limit Λ.e Λ.μ Λ.ν Λ.push X.π X.smooth
      Λ.R Λ.J Λ.r Λ.s Λ.Ω Λ.preconnected Λ.center Λ.zero Λ.nonzero Λ.line
  have hJ : ∀ t, Λ.J 0 ((Φ.product 0).equiv t) =
      (Φ.product' 0).equiv (TensorProduct.map LinearMap.id (Φ.J₂ 0) t) :=
    h₂ X.source X.source Λ.w Λ.e Λ.closed X.π X.smooth X.θ σ₁ Φ.σ Φ.σ' Φ.product
      Φ.product' Λ.J Φ.J₂ Φ.ρ₂ Φ.ι₂ Φ.N₂ Φ.N₂' Φ.w₂ Φ.ν₂ Λ.ν Φ.κ₂ Λ.r Λ.s Λ.Ω
      Λ.preconnected Λ.center Λ.zero Λ.nonzero Φ.line
  have hb : b = (Φ.extension ∘ₗ Φ.J₂ 0) ∘ₗ Φ.start.symm.toLinearMap :=
    LinearMap.ext Φ.factor
  have hf : X.bridge (a f) = Refinement.induce (X.insideExtension Λ.e Λ.κ.hom)
      (Refinement.induce (Λ.J 0) (X.bridge f)) := by
    rw [Λ.op f, LinearEquiv.apply_symm_apply, hR]
  rw [view_apply, view_apply, hf,
    (Φ.product' 0).view_induce X.product _ LinearMap.id Φ.extension Φ.compatible,
    (Φ.product 0).view_induce (Φ.product' 0) (Λ.J 0) LinearMap.id (Φ.J₂ 0) hJ,
    X.view_start (Φ.product 0) Φ.start Φ.initial]
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.id_comp, ← hb]

end

section

variable {ρ : Representation ℂ H₁ W₁} {σ₂ : Representation ℂ P₂ W₂}
    [CompactSpace (Induction.LeftQuotient P₂)]

theorem firstTop_apply (X : StageView P (ρ.comp (⊤ : Subgroup H₁).subtype) σ₂)
    (hρ : IsSmooth ρ) (f : P.Sec) (x : G) :
    X.firstTop hρ f x = TensorProduct.map (Induction.smoothInducedTopLinearEquiv
        (ρ.comp (⊤ : Subgroup H₁).subtype)
        (isSmooth_comp _ continuous_subtype_val hρ)).toLinearMap LinearMap.id (X.view f x) := by
  simp only [firstTop, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- A section is determined by its staged view with the first factor read in
the representation space. -/
theorem firstTop_injective (X : StageView P (ρ.comp (⊤ : Subgroup H₁).subtype) σ₂)
    (hρ : IsSmooth ρ) : Function.Injective (X.firstTop hρ) := by
  intro f f' hf
  apply X.view_injective
  funext x
  have hx := congrFun hf x
  rw [firstTop_apply, firstTop_apply] at hx
  exact (LinearEquiv.rTensor _ (Induction.smoothInducedTopLinearEquiv
    (ρ.comp (⊤ : Subgroup H₁).subtype)
    (isSmooth_comp _ continuous_subtype_val hρ))).injective hx

/-- An inner reflection with a second factor realization acts on the staged
view with first factor read in the representation space by `id ⊗ b`. -/
theorem InnerLine.SecondFactor.firstTop_op
    (h₁ : NormalizedStepStatement.{g,r})
    (h₂ : ProductLevi.SecondNormalizedStatement.{g,r,u₁,g,r,r,g})
    {X : StageView P (ρ.comp (⊤ : Subgroup H₁).subtype) σ₂} {a : Module.End ℂ P.Sec}
    {Λ : X.InnerLine a} {b : Module.End ℂ (Induction.SmoothFunctions P₂ σ₂)}
    (Φ : Λ.SecondFactor b) (hρ : IsSmooth ρ) (f : P.Sec) (x : G) :
    X.firstTop hρ (a f) x = TensorProduct.map LinearMap.id b (X.firstTop hρ f x) := by
  rw [firstTop_apply, firstTop_apply, Φ.view_op h₁ h₂, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp, ← TensorProduct.map_comp]
  simp only [LinearMap.comp_id, LinearMap.id_comp]

end

end StageView

/-- The stage descent follows from the normalized step inside an outer Levi,
its descent to the second factor of a product Levi, and the descent of the
final reflection. -/
theorem stageDescent_of_steps
    (h₁ : NormalizedStepStatement.{g,r})
    (h₂ : ProductLevi.SecondNormalizedStatement.{g,r,u,g,r,r,g})
    (h₃ : MainDiagram.OuterDescentStatement.{g,r,v₁,v₂}) :
    StageDescentStatement.{u,v,w,i,g,r,o,k,n,m,v₁,v₂} := by
  intro E S M T t D I O _ _ _ _ _ _ _ _ X
  have := X.compact
  exact ⟨{
    keep := X.keep
    last := X.last
    gl := X.gl
    view := fun d => (X.inner (S.packet.label d)).firstTop X.gl.property
    faithful := fun d => (X.inner (S.packet.label d)).firstTop_injective X.gl.property
    descend := fun d j f x => (X.factor (S.packet.label d) j).firstTop_op h₁ h₂
      X.gl.property f x
    outer := fun j => (X.outer j).stageInclusion h₃ }⟩

/-- Every analytic realization of `D = O ∘ I` yields the stage maps for the inner and
final reflections, as in the application of KMSW Lemma 2.7.2 in AGIKMS Lemma 6.2.1. -/
theorem stageDescent : StageDescentStatement.{u,v,w,i,g,r,o,k,n,m,v₁,v₂} :=
  stageDescent_of_steps normalizedStep ProductLevi.secondNormalized MainDiagram.outerDescent

end Langlands.Endoscopy.CoTempered
