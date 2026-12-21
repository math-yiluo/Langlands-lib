import Langlands.Endoscopy.CoTempered.PermutationDescent
import Langlands.Endoscopy.GenericIntertwining.NormalizedStepProof
import Langlands.Endoscopy.GenericIntertwining.ProductLeviFirstFactorProof

/-! # The permutation data from the normalized steps -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining

universe u v w i g r o k n m u₁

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

/-- The staged view is the product view of the bridged section. -/
theorem view_bridge (X : StageView P σ₁ σ₂) (f : P.Sec) (x : G) :
    X.view f x = X.product.view (X.bridge f) x := by
  simp only [view, LinearMap.comp_apply, LinearEquiv.coe_coe]

/-- The view of a section of `P` read in the product structure `Y` at zero,
when `Y` differs from the structure of `X` by `start⁻¹ ⊗ id`. -/
theorem view_start_first (X : StageView P σ₁ σ₂) {σ₁' : Representation ℂ P₁ W₁}
    (Y : ProductLevi X.source (Refinement.family X.source X.π X.smooth 0) X.θ σ₁' σ₂)
    (start : Induction.SmoothFunctions P₁ σ₁' ≃ₗ[ℂ] Induction.SmoothFunctions P₁ σ₁)
    (initial : ∀ t, X.product.equiv t =
      Y.equiv (TensorProduct.map start.symm.toLinearMap LinearMap.id t))
    (F : X.source.direct (Refinement.family X.source X.π X.smooth 0)) (x : G) :
    Y.view F x = TensorProduct.map start.symm.toLinearMap LinearMap.id (X.product.view F x) := by
  rw [ProductLevi.view_apply, ← X.product.equiv_view F x, initial,
    Representation.Equiv.symm_apply_apply]

/-- An inner line with a first factor realization acts on staged views by
`b ⊗ id`. -/
theorem InnerLine.FirstFactor.view_op
    (h₁ : NormalizedStepStatement.{g,r})
    (h₂ : ProductLevi.FirstNormalizedStatement.{g,r,u₁,g,r,r,u₁})
    {X : StageView P σ₁ σ₂} {a : Module.End ℂ P.Sec} {Λ : X.InnerLine a}
    {b : Module.End ℂ (Induction.SmoothFunctions P₁ σ₁)} (Φ : Λ.FirstFactor b)
    (f : P.Sec) (x : G) :
    X.view (a f) x = TensorProduct.map b LinearMap.id (X.view f x) := by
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
      (Φ.product' 0).equiv (TensorProduct.map (Φ.J₁ 0) LinearMap.id t) :=
    h₂ X.source X.source Λ.w Λ.e Λ.closed X.π X.smooth X.θ Φ.σ Φ.σ' σ₂ Φ.product
      Φ.product' Λ.J Φ.J₁ Φ.ρ₁ Φ.ι₁ Φ.N₁ Φ.N₁' Φ.w₁ Φ.ν₁ Λ.ν Φ.κ₁ Λ.r Λ.s Λ.Ω
      Λ.preconnected Λ.center Λ.zero Λ.nonzero Φ.line
  have hb : b = (Φ.extension ∘ₗ Φ.J₁ 0) ∘ₗ Φ.start.symm.toLinearMap :=
    LinearMap.ext Φ.factor
  have hf : X.bridge (a f) = Refinement.induce (X.insideExtension Λ.e Λ.κ.hom)
      (Refinement.induce (Λ.J 0) (X.bridge f)) := by
    rw [Λ.op f, LinearEquiv.apply_symm_apply, hR]
  rw [view_bridge, view_bridge, hf,
    (Φ.product' 0).view_induce X.product _ Φ.extension LinearMap.id Φ.compatible,
    (Φ.product 0).view_induce (Φ.product' 0) (Λ.J 0) (Φ.J₁ 0) LinearMap.id hJ,
    X.view_start_first (Φ.product 0) Φ.start Φ.initial,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.comp_id, ← hb]

end

section

variable {σ₁ : Representation ℂ P₁ W₁} {ρ : Representation ℂ H₂ W₂}
    [CompactSpace (Induction.LeftQuotient P₁)]

theorem secondTop_apply (X : StageView P σ₁ (ρ.comp (⊤ : Subgroup H₂).subtype))
    (hρ : IsSmooth ρ) (f : P.Sec) (x : G) :
    X.secondTop hρ f x = TensorProduct.map LinearMap.id (Induction.smoothInducedTopLinearEquiv
        (ρ.comp (⊤ : Subgroup H₂).subtype)
        (isSmooth_comp _ continuous_subtype_val hρ)).toLinearMap (X.view f x) := by
  simp only [secondTop, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]

set_option maxRecDepth 4000 in
/-- A section is determined by its staged view with the second factor read in
the representation space. -/
theorem secondTop_injective (X : StageView P σ₁ (ρ.comp (⊤ : Subgroup H₂).subtype))
    (hρ : IsSmooth ρ) : Function.Injective (X.secondTop hρ) := by
  intro f f' hf
  let e := Induction.smoothInducedTopLinearEquiv (ρ.comp (⊤ : Subgroup H₂).subtype)
    (isSmooth_comp _ continuous_subtype_val hρ)
  apply X.bridge.injective
  apply X.product.view_injective
  funext x
  have hx := congrFun hf x
  rw [secondTop_apply, secondTop_apply, view_bridge, view_bridge] at hx
  exact (e.lTensor (Induction.SmoothFunctions P₁ σ₁)).injective hx

/-- An inner line with a first factor realization acts on the staged view with
second factor read in the representation space by `b ⊗ id`. -/
theorem InnerLine.FirstFactor.secondTop_op
    (h₁ : NormalizedStepStatement.{g,r})
    (h₂ : ProductLevi.FirstNormalizedStatement.{g,r,u₁,g,r,r,u₁})
    {X : StageView P σ₁ (ρ.comp (⊤ : Subgroup H₂).subtype)} {a : Module.End ℂ P.Sec}
    {Λ : X.InnerLine a} {b : Module.End ℂ (Induction.SmoothFunctions P₁ σ₁)}
    (Φ : Λ.FirstFactor b) (hρ : IsSmooth ρ) (f : P.Sec) (x : G) :
    X.secondTop hρ (a f) x = TensorProduct.map b LinearMap.id (X.secondTop hρ f x) := by
  rw [secondTop_apply, secondTop_apply, Φ.view_op h₁ h₂, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp, ← TensorProduct.map_comp]
  simp only [LinearMap.comp_id, LinearMap.id_comp]

end

end StageView

/-- The permutation descent follows from the normalized step inside an outer
Levi and its descent to the first factor of a product Levi. -/
theorem permutationDescent_of_steps
    (h₁ : NormalizedStepStatement.{g,r})
    (h₂ : ProductLevi.FirstNormalizedStatement.{g,r,u,g,r,r,u}) :
    PermutationDescentStatement.{u,v,w,i,g,r,o,k,n,m} := by
  intro E S T t D A hc _ _ _ _ _ _ _ X
  have := X.compact
  exact ⟨{
    gl := A
    R := fun σ => (X.op σ).selfMap.toLinearMap
    view := fun d => (X.inner (S.packet.label d)).secondTop (S.model (S.packet.label d)).property
    faithful := fun d =>
      (X.inner (S.packet.label d)).secondTop_injective (S.model (S.packet.label d)).property
    descend := fun d σ f x => (X.factor (S.packet.label d) σ).secondTop_op h₁ h₂
      (S.model (S.packet.label d)).property f x }, rfl, fun _ => rfl⟩

/-- Each analytic realization through the merged general linear induction gives
permutation data with the specified normalized self-intertwiners. This is the
permutation case of KMSW Lemma 2.7.2 used in the proof of AGIKMS Lemma 6.2.1. -/
theorem permutationDescent : PermutationDescentStatement.{u,v,w,i,g,r,o,k,n,m} :=
  permutationDescent_of_steps normalizedStep ProductLevi.firstNormalized

end Langlands.Endoscopy.CoTempered
