import Langlands.Endoscopy.CoTempered.StagePaths
import Langlands.Endoscopy.CoTempered.OuterDescent
import Langlands.Endoscopy.GenericIntertwining.NormalizedStep
import Langlands.Endoscopy.GenericIntertwining.ProductLeviFirstFactor
import Langlands.Endoscopy.GenericIntertwining.ProductLeviSecondFactor

/-! # Realizing the stage maps by actual normalized operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Filter MeasureTheory GenericIntertwining
open scoped TensorProduct _root_.Topology

universe u v w i g r o k n m v₁ v₂

namespace MainDiagram

/-- The final reflection, realized for one chosen intermediate summand by a
family of main-diagram fibers. The operators `a` on `P` and `b` on `Q` are,
through the representation isomorphisms `bridgeP` and `bridgeQ`, the composites
of the extensions `eD`, `eO` with the bottom operator `B 0` and the maximal
operator at zero. The hypotheses on `B` are those of
`OuterDescentStatement`: convergence on a common region, raw regularity, one
common normalizer, and continuity at zero of the normalized coefficients. The
inclusion of `Q` in `P` is the actual inclusion `includeImage`, whose values are
read through `view` as `e` tensored with an identity. -/
structure OuterLine {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    (P Q : Inducing.{g,r} G) (U : Type r) [AddCommGroup U] [Module ℂ U]
    {X : Type r} {Y : Type (max g r)} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (view : P.Sec →ₗ[ℂ] (G → U ⊗[ℂ] Y)) (e : X →ₗ[ℂ] Y)
    (a : Module.End ℂ P.Sec) (b : Module.End ℂ Q.Sec) where
  {P₀ M₀ N₀ : Subgroup G}
  parabolic : OuterParabolic P₀ M₀ N₀
  reflection : Reflection parabolic
  closed : IsClosed (reflection.fine.M : Set G)
  [measN : MeasurableSpace N₀]
  [borelN : BorelSpace N₀]
  [measMax : MeasurableSpace reflection.maximalDomain]
  [borelMax : BorelSpace reflection.maximalDomain]
  [measRef : MeasurableSpace reflection.refinedDomain]
  [borelRef : BorelSpace reflection.refinedDomain]
  μ : Measure N₀
  [haar : μ.IsHaarMeasure]
  ν : Measure reflection.maximalDomain
  ν₀ : Measure reflection.refinedDomain
  u₀ : N₀ → reflection.fine.N
  same : ∀ n, reflection.Same n (u₀ n)
  pushMax : MeasurePreserving (fun n : N₀ => Quotient.mk _ n) μ ν
  pushRef : MeasurePreserving (fun n => Quotient.mk _ (u₀ n)) μ ν₀
  F : ℂ → Fiber.{g,r} G
  H : Charts F
  K : ∀ s, Raw (F s)
  B : ∀ s, (F s).Bottom
  c : ℂ → ℂ
  convergent : ∃ z : ℂ, ∀ᶠ s in 𝓝[≠] z,
    Nonempty ((K s).Convergent.{g,r,v₁,v₂} reflection ν ν₀)
  regular : H.RawRegular K
  multiplied : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (K s).Multiplied (B s) (c s) (c s)
  continuous : ∀ f (l : Module.Dual ℂ (F 0).right.P₀.Sec),
    ContinuousAt (fun s =>
      l (H.bottom s (B s ((F s).left.includeImage (H.source s f))))) 0 ∧
    ContinuousAt (fun s =>
      l (H.bottom s ((F s).right.includeImage ((F s).maximal (H.source s f))))) 0
  eD : (F 0).right.P₀.act.IntertwiningMap (F 0).left.P₀.act
  eO : (F 0).wI.act.IntertwiningMap (F 0).I.act
  extension : ∀ f, eD ((F 0).right.includeImage f) = (F 0).left.includeImage (eO f)
  bridgeP : Representation.Equiv P.act (F 0).left.P₀.act
  bridgeQ : Representation.Equiv Q.act (F 0).I.act
  opP : ∀ f, a f = bridgeP.symm (eD (B 0 (bridgeP f)))
  opQ : ∀ f, b f = bridgeQ.symm (eO ((F 0).maximal (bridgeQ f)))
  injective : Function.Injective (F 0).left.includeImage
  value : Q.levi ≃ₗ[ℂ] U ⊗[ℂ] X
  values : ∀ f g, view (bridgeP.symm ((F 0).left.includeImage (bridgeQ f))) g =
    TensorProduct.map LinearMap.id e (value (f.1.1 g))

end MainDiagram

universe u₁

/-- Induction in stages through an outer Levi `L ≅ H₁ × H₂`. `P` is identified
with the direct induction, from a source refinement of an outer parabolic with
Levi `L`, of a smooth representation: the value at zero of a line `π` on one
carrier. Under `θ` the induction inside `L` is the tensor product of the
inductions of `σ₁` from `P₁ ≤ H₁` and of `σ₂` from `P₂ ≤ H₂` (`ProductLevi`). -/
structure StageView {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {H₁ : Type u₁} {H₂ : Type g} [Group H₁] [Group H₂] [TopologicalSpace H₁]
    [TopologicalSpace H₂] (P : Inducing.{g,r} G) {P₁ : Subgroup H₁} {P₂ : Subgroup H₂}
    {W₁ W₂ : Type r} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (σ₁ : Representation ℂ P₁ W₁) (σ₂ : Representation ℂ P₂ W₂) where
  {Q L U : Subgroup G}
  parabolic : OuterParabolic Q L U
  source : Refinement parabolic
  θ : L ≃ₜ* H₁ × H₂
  V : Type r
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  π : ℂ → Representation ℂ source.M V
  smooth : ∀ z, IsSmooth (π z)
  bridge : P.Sec ≃ₗ[ℂ] source.direct (Refinement.family source π smooth 0)
  product : ProductLevi source (Refinement.family source π smooth 0) θ σ₁ σ₂

attribute [instance] StageView.addV StageView.modV

namespace StageView

variable {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
    {H₁ : Type u₁} {H₂ : Type g} [Group H₁] [Group H₂] [TopologicalSpace H₁]
    [TopologicalSpace H₂] [LocallyCompactSpace H₁] [LocallyCompactSpace H₂]
    [NonarchimedeanGroup H₁] [NonarchimedeanGroup H₂]
    {P : Inducing.{g,r} G} {P₁ : Subgroup H₁} {P₂ : Subgroup H₂}
    {W₁ W₂ : Type r} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {σ₁ : Representation ℂ P₁ W₁} {σ₂ : Representation ℂ P₂ W₂}
    [CompactSpace (Induction.LeftQuotient P₁)] [CompactSpace (Induction.LeftQuotient P₂)]

/-- The staged value of a section of `P` at a point: its slice in the induction
inside `L`, read in the tensor product of the two factor inductions. -/
def view (X : StageView P σ₁ σ₂) :
    P.Sec →ₗ[ℂ] (G → Induction.SmoothFunctions P₁ σ₁ ⊗[ℂ] Induction.SmoothFunctions P₂ σ₂) :=
  X.product.view ∘ₗ X.bridge.toLinearMap

end StageView

/-- The staged view when the first factor carries no induction (`P₁ = ⊤`), with
the first factor induction identified with the representation space of `ρ`. -/
def StageView.firstTop {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
    {H₁ : Type u₁} {H₂ : Type g} [Group H₁] [Group H₂] [TopologicalSpace H₁]
    [TopologicalSpace H₂] [LocallyCompactSpace H₁] [LocallyCompactSpace H₂]
    [NonarchimedeanGroup H₁] [NonarchimedeanGroup H₂]
    {P : Inducing.{g,r} G} {P₂ : Subgroup H₂}
    {W₁ W₂ : Type r} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {ρ : Representation ℂ H₁ W₁} {σ₂ : Representation ℂ P₂ W₂}
    [CompactSpace (Induction.LeftQuotient P₂)]
    (X : StageView P (ρ.comp (⊤ : Subgroup H₁).subtype) σ₂) (hρ : IsSmooth ρ) :
    P.Sec →ₗ[ℂ] (G → W₁ ⊗[ℂ] Induction.SmoothFunctions P₂ σ₂) :=
  LinearMap.pi fun x =>
    (TensorProduct.map (Induction.smoothInducedTopLinearEquiv
        (ρ.comp (⊤ : Subgroup H₁).subtype)
        (isSmooth_comp _ continuous_subtype_val hρ)).toLinearMap LinearMap.id) ∘ₗ
      (LinearMap.proj x ∘ₗ X.view)

/-- The staged view when the second factor carries no induction (`P₂ = ⊤`), with
the second factor induction identified with the representation space of `ρ`. -/
def StageView.secondTop {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
    {H₁ : Type u₁} {H₂ : Type g} [Group H₁] [Group H₂] [TopologicalSpace H₁]
    [TopologicalSpace H₂] [LocallyCompactSpace H₁] [LocallyCompactSpace H₂]
    [NonarchimedeanGroup H₁] [NonarchimedeanGroup H₂]
    {P : Inducing.{g,r} G} {P₁ : Subgroup H₁}
    {W₁ W₂ : Type r} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {σ₁ : Representation ℂ P₁ W₁} {ρ : Representation ℂ H₂ W₂}
    [CompactSpace (Induction.LeftQuotient P₁)]
    (X : StageView P σ₁ (ρ.comp (⊤ : Subgroup H₂).subtype)) (hρ : IsSmooth ρ) :
    P.Sec →ₗ[ℂ] (G → Induction.SmoothFunctions P₁ σ₁ ⊗[ℂ] W₂) :=
  LinearMap.pi fun x =>
    (TensorProduct.map LinearMap.id (Induction.smoothInducedTopLinearEquiv
        (ρ.comp (⊤ : Subgroup H₂).subtype)
        (isSmooth_comp _ continuous_subtype_val hρ)).toLinearMap) ∘ₗ
      (LinearMap.proj x ∘ₗ X.view)

namespace StageView

variable {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
    {H₁ : Type u₁} {H₂ : Type g} [Group H₁] [Group H₂] [TopologicalSpace H₁]
    [TopologicalSpace H₂]
    {P : Inducing.{g,r} G} {P₁ : Subgroup H₁} {P₂ : Subgroup H₂}
    {W₁ W₂ : Type r} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {σ₁ : Representation ℂ P₁ W₁} {σ₂ : Representation ℂ P₂ W₂}

/-- The extension operator inside the outer Levi: normalized induction, inside
`L`, of an isomorphism `κ` from the conjugated representation at zero to the
representation at zero. -/
abbrev insideExtension (X : StageView P σ₁ σ₂) (e : X.source.M ≃ₜ* X.source.M)
    (κ : SmoothRep.pullback e (Refinement.family X.source X.π X.smooth 0) ⟶
      Refinement.family X.source X.π X.smooth 0) :
    (X.source.inside (SmoothRep.pullback e (Refinement.family X.source X.π X.smooth 0))).representation.IntertwiningMap
      (X.source.inside (Refinement.family X.source X.π X.smooth 0)).representation :=
  SmoothRep.hom ((Aubert.General.leviNormalizedInductionFunctor X.parabolic.closedLevi
    X.source.levi_le X.source.innerSplit X.source.closed).map κ)

open Aubert.General in
/-- A self-intertwiner `a` of `P` realized by the normalized Weyl operator of a
representative `w` of the outer Levi along the line `π`. Near `s`, away from `s`,
the ambient operators `R z` and the operators `J z` inside `L` are `r z`⁻¹ times
the Weyl integrals (`StageLine`). At zero, `a` is the ambient normalized
operator followed by the extension: the induction of the isomorphism `κ`. -/
structure InnerLine (X : StageView P σ₁ σ₂)
    (a : Module.End ℂ P.Sec) where
  w : X.L
  K : Subgroup X.L
  [compact : CompactSpace K]
  mem : w ∈ K
  closed : IsClosed (X.source.M : Set G)
  limit : Jacquet.Localization.IsLimitOfCompactSubgroups X.source.N
  e : X.source.M ≃ₜ* X.source.M
  [measAmbient : MeasurableSpace (WeylQuotient X.source.N X.source.N (w : G))]
  [borelAmbient : BorelSpace (WeylQuotient X.source.N X.source.N (w : G))]
  [measInner : MeasurableSpace
    (WeylQuotient (X.source.N.subgroupOf X.L) (X.source.N.subgroupOf X.L) w)]
  [borelInner : BorelSpace
    (WeylQuotient (X.source.N.subgroupOf X.L) (X.source.N.subgroupOf X.L) w)]
  μ : Measure (WeylQuotient X.source.N X.source.N (w : G))
  ν : Measure (WeylQuotient (X.source.N.subgroupOf X.L) (X.source.N.subgroupOf X.L) w)
  push : μ.map (X.source.weylQuotientEquiv X.source w) = ν
  R : ∀ z, (X.source.direct (Refinement.family X.source X.π X.smooth z)).representation.IntertwiningMap
    (X.source.direct (SmoothRep.pullback e
      (Refinement.family X.source X.π X.smooth z))).representation
  J : ∀ z, (X.source.inside (Refinement.family X.source X.π X.smooth z)).representation.IntertwiningMap
    (X.source.inside (SmoothRep.pullback e
      (Refinement.family X.source X.π X.smooth z))).representation
  r : ℂ → ℂ
  s : ℂ
  Ω : Set ℂ
  preconnected : IsPreconnected Ω
  center : s ∈ Ω
  zero : (0 : ℂ) ∈ Ω
  nonzero : ∀ᶠ z in 𝓝[≠] s, r z ≠ 0
  line : Refinement.StageLine X.source X.source w e X.π X.smooth μ ν R J r s Ω
  κ : SmoothRep.pullback e (Refinement.family X.source X.π X.smooth 0) ≅
    Refinement.family X.source X.π X.smooth 0
  op : ∀ f, a f = X.bridge.symm (Refinement.induce (X.insideExtension e κ.hom) (R 0 (X.bridge f)))

end StageView

namespace StageView

variable {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
    {H₁ : Type u₁} {H₂ : Type g} [Group H₁] [Group H₂] [TopologicalSpace H₁]
    [TopologicalSpace H₂] [LocallyCompactSpace H₁] [LocallyCompactSpace H₂]
    [NonarchimedeanGroup H₁] [NonarchimedeanGroup H₂]
    {P : Inducing.{g,r} G} {P₁ : Subgroup H₁} {P₂ : Subgroup H₂}
    {W₁ W₂ : Type r} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {σ₁ : Representation ℂ P₁ W₁} {σ₂ : Representation ℂ P₂ W₂}
    [CompactSpace (Induction.LeftQuotient P₁)] [CompactSpace (Induction.LeftQuotient P₂)]

attribute [local instance] InnerLine.measInner

/-- The operator `b` on the second factor induction realized along an inner line
`Λ` whose representative lies in the second factor. Along the line, the inner
operators of `Λ` and normalized operators `J₂ z` on the second factor are given
by the same normalized Weyl integral (`ProductLevi.SecondLine`, for product
structures `product z` and `product' z` on the inner inductions of `π z` and of
its conjugate). At zero, `start` identifies the second factor induction of the
line with that of `σ₂` compatibly with the product structures, the extension of
`Λ` acts on the second factor by `extension`, and `b` is `extension ∘ J₂ 0`. -/
structure InnerLine.SecondFactor {X : StageView P σ₁ σ₂} {a : Module.End ℂ P.Sec}
    (Λ : X.InnerLine a) (b : Module.End ℂ (Induction.SmoothFunctions P₂ σ₂)) where
  {P₂' : Subgroup H₂}
  [compact' : CompactSpace (Induction.LeftQuotient P₂')]
  σ : ℂ → Representation ℂ P₂ W₂
  σ' : ℂ → Representation ℂ P₂' W₂
  product : ∀ z, ProductLevi X.source (Refinement.family X.source X.π X.smooth z) X.θ σ₁ (σ z)
  product' : ∀ z, ProductLevi X.source
    (SmoothRep.pullback Λ.e (Refinement.family X.source X.π X.smooth z)) X.θ σ₁ (σ' z)
  J₂ : ∀ z, Induction.SmoothFunctions P₂ (σ z) →ₗ[ℂ] Induction.SmoothFunctions P₂' (σ' z)
  M₂ : Type g
  [groupM : Group M₂]
  [topM : TopologicalSpace M₂]
  ρ₂ : ℂ → Representation ℂ M₂ W₂
  ι₂ : M₂ →* X.source.M.subgroupOf X.L
  N₂ : Subgroup H₂
  N₂' : Subgroup H₂
  w₂ : H₂
  [measFactor : MeasurableSpace (WeylQuotient N₂ N₂' w₂)]
  ν₂ : Measure (WeylQuotient N₂ N₂' w₂)
  κ₂ : WeylQuotient N₂ N₂' w₂ ≃ᵐ
    WeylQuotient (X.source.N.subgroupOf X.L) (X.source.N.subgroupOf X.L) Λ.w
  line : ProductLevi.SecondLine X.source X.source Λ.w Λ.e X.π X.smooth X.θ σ₁ σ σ' product
    product' Λ.J J₂ ρ₂ ι₂ N₂ N₂' w₂ ν₂ Λ.ν κ₂ Λ.r Λ.s Λ.Ω
  start : Induction.SmoothFunctions P₂ (σ 0) ≃ₗ[ℂ] Induction.SmoothFunctions P₂ σ₂
  initial : ∀ t, X.product.equiv t =
    (product 0).equiv (TensorProduct.map LinearMap.id start.symm.toLinearMap t)
  extension : Induction.SmoothFunctions P₂' (σ' 0) →ₗ[ℂ] Induction.SmoothFunctions P₂ σ₂
  compatible : ∀ t, X.insideExtension Λ.e Λ.κ.hom ((product' 0).equiv t) =
    X.product.equiv (TensorProduct.map LinearMap.id extension t)
  factor : ∀ g, b g = extension (J₂ 0 (start.symm g))

/-- The operator `b` on the first factor induction realized along an inner line
`Λ` whose representative lies in the first factor: the mirror image of
`InnerLine.SecondFactor`, with `ProductLevi.FirstLine`. -/
structure InnerLine.FirstFactor {X : StageView P σ₁ σ₂} {a : Module.End ℂ P.Sec}
    (Λ : X.InnerLine a) (b : Module.End ℂ (Induction.SmoothFunctions P₁ σ₁)) where
  {P₁' : Subgroup H₁}
  [compact' : CompactSpace (Induction.LeftQuotient P₁')]
  σ : ℂ → Representation ℂ P₁ W₁
  σ' : ℂ → Representation ℂ P₁' W₁
  product : ∀ z, ProductLevi X.source (Refinement.family X.source X.π X.smooth z) X.θ (σ z) σ₂
  product' : ∀ z, ProductLevi X.source
    (SmoothRep.pullback Λ.e (Refinement.family X.source X.π X.smooth z)) X.θ (σ' z) σ₂
  J₁ : ∀ z, Induction.SmoothFunctions P₁ (σ z) →ₗ[ℂ] Induction.SmoothFunctions P₁' (σ' z)
  M₁ : Type u₁
  [groupM : Group M₁]
  [topM : TopologicalSpace M₁]
  ρ₁ : ℂ → Representation ℂ M₁ W₁
  ι₁ : M₁ →* X.source.M.subgroupOf X.L
  N₁ : Subgroup H₁
  N₁' : Subgroup H₁
  w₁ : H₁
  [measFactor : MeasurableSpace (WeylQuotient N₁ N₁' w₁)]
  ν₁ : Measure (WeylQuotient N₁ N₁' w₁)
  κ₁ : WeylQuotient N₁ N₁' w₁ ≃ᵐ
    WeylQuotient (X.source.N.subgroupOf X.L) (X.source.N.subgroupOf X.L) Λ.w
  line : ProductLevi.FirstLine X.source X.source Λ.w Λ.e X.π X.smooth X.θ σ σ' σ₂ product
    product' Λ.J J₁ ρ₁ ι₁ N₁ N₁' w₁ ν₁ Λ.ν κ₁ Λ.r Λ.s Λ.Ω
  start : Induction.SmoothFunctions P₁ (σ 0) ≃ₗ[ℂ] Induction.SmoothFunctions P₁ σ₁
  initial : ∀ t, X.product.equiv t =
    (product 0).equiv (TensorProduct.map start.symm.toLinearMap LinearMap.id t)
  extension : Induction.SmoothFunctions P₁' (σ' 0) →ₗ[ℂ] Induction.SmoothFunctions P₁ σ₁
  compatible : ∀ t, X.insideExtension Λ.e Λ.κ.hom ((product' 0).equiv t) =
    X.product.equiv (TensorProduct.map extension LinearMap.id t)
  factor : ∀ f, b f = extension (J₁ 0 (start.symm f))

end StageView

section Realization

variable {E : Blocks.{u,v,w}} {S M T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
  (D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T (t+1))
  (I : Presentation.{u,v,w,i,g,r,o,k,n,m} S M t)
  (O : Presentation.{u,v,w,i,g,r,o,k,n,m} M T 1)

/-- The realization of the final reflection required for the intermediate
summand `j`: an `OuterLine` between the top induction of its class and the
outer induction of its intermediate label, read through the staged view. -/
abbrev OuterStage [LocallyCompactSpace T.G] [NonarchimedeanGroup T.G] [T2Space T.G]
    [SecondCountableTopology T.G] [LocallyCompactSpace M.G] [NonarchimedeanGroup M.G]
    [LocallyCompactSpace (GeneralLinear (E.C.dim (O.block 0)) E.E)]
    [NonarchimedeanGroup (GeneralLinear (E.C.dim (O.block 0)) E.E)]
    (gl : SmoothRep.{0,u,r} ℂ (GeneralLinear (E.C.dim (O.block 0)) E.E))
    (inner : ∀ c : S.Irr, StageView (D.ind c)
      (gl.representation.comp (⊤ : Subgroup (GeneralLinear (E.C.dim (O.block 0)) E.E)).subtype)
      (twist (I.ind c).half.toMonoidHom (I.ind c).levi.representation))
    [∀ c : S.Irr, CompactSpace (Induction.LeftQuotient (I.ind c).P)] (j : I.data.Occ) :=
  let c := S.packet.label j.1
  let x := M.packet.label (I.data.matchOcc j)
  MainDiagram.OuterLine.{g,r,v₁,v₂} (D.ind c) (O.ind x) gl ((inner c).firstTop gl.property)
      (I.emb c j.2).toLinearMap (D.op c (D.refl (Fin.last t))) (O.op x (O.refl 0))

set_option maxHeartbeats 900000 in
/-- Analytic realization of one stage `D = O ∘ I`: every abstract operator used
by `StageMaps` is an actual normalized operator. For each class `c` the top
induction is staged through an outer Levi `GL × M.G` (`inner c`); each inner
reflection is a normalized Weyl operator of a representative of that Levi
(`reflect`); and the final reflection is realized, for each chosen intermediate
summand, by a family of main-diagram fibers (`outer`). No descent identity is
assumed. -/
structure StageRealization [LocallyCompactSpace T.G] [NonarchimedeanGroup T.G] [T2Space T.G]
    [SecondCountableTopology T.G] [LocallyCompactSpace M.G] [NonarchimedeanGroup M.G]
    [LocallyCompactSpace (GeneralLinear (E.C.dim (O.block 0)) E.E)]
    [NonarchimedeanGroup (GeneralLinear (E.C.dim (O.block 0)) E.E)] where
  keep : ∀ j, I.block j = D.block j.castSucc
  last : O.block 0 = D.block (Fin.last t)
  gl : SmoothRep.{0,u,r} ℂ (GeneralLinear (E.C.dim (O.block 0)) E.E)
  inner : ∀ c : S.Irr, StageView (D.ind c)
      (gl.representation.comp (⊤ : Subgroup (GeneralLinear (E.C.dim (O.block 0)) E.E)).subtype)
      (twist (I.ind c).half.toMonoidHom (I.ind c).levi.representation)
  [compact : ∀ c : S.Irr, CompactSpace (Induction.LeftQuotient (I.ind c).P)]
  reflect : ∀ (c : S.Irr) (j : Fin t), (inner c).InnerLine (D.op c (D.refl j.castSucc))
  factor : ∀ (c : S.Irr) (j : Fin t), (reflect c j).SecondFactor (I.op c (I.refl j))
  outer : ∀ j : I.data.Occ, OuterStage.{u,v,w,i,g,r,o,k,n,m,v₁,v₂} D I O gl inner j

end Realization

/-- KMSW Lemma 2.7.2 for one stage `D = O ∘ I` (AGIKMS §6.2, proof of Lemma
6.2.1): an analytic realization of the stage yields the stage maps, that is, the
staged views in which every inner reflection of `D` descends to the matching
reflection of `I` and the final reflection descends through the outer
inclusions. -/
def StageDescentStatement : Prop :=
  ∀ {E : Blocks.{u,v,w}} {S M T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    (D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T (t+1))
    (I : Presentation.{u,v,w,i,g,r,o,k,n,m} S M t)
    (O : Presentation.{u,v,w,i,g,r,o,k,n,m} M T 1)
    [LocallyCompactSpace T.G] [NonarchimedeanGroup T.G] [T2Space T.G]
    [SecondCountableTopology T.G] [LocallyCompactSpace M.G] [NonarchimedeanGroup M.G]
    [LocallyCompactSpace (GeneralLinear (E.C.dim (O.block 0)) E.E)]
    [NonarchimedeanGroup (GeneralLinear (E.C.dim (O.block 0)) E.E)],
    StageRealization.{u,v,w,i,g,r,o,k,n,m,v₁,v₂} D I O → Nonempty (StageMaps D I O)

end Langlands.Endoscopy.CoTempered
