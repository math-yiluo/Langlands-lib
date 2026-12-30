import Langlands.Endoscopy.CoTempered.ArthurComparison

/-! # Tensor slices for a regular Weyl operator -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining
open scoped TensorProduct

universe g g' r r' u u' t

/-- A realization of a self-operator by a regular normalized Weyl operator
followed by an extension on the inducing carrier. -/
structure ArthurAction (G : Type g) [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {U : Type u} [AddCommGroup U]
    [Module ℂ U] (A : Module.End ℂ U) where
  D : Parabolic G
  closed : IsClosed (D.M : Set G)
  V : Type r
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  π : Representation ℂ D.M V
  smooth : IsSmooth π
  w : Lift D D
  C : ArthurSection D w.pullback
  F : SameLeviFamily D.M π
  regular : C.Regular π F
  c : ℂ
  read : U ≃ₗ[ℂ] D.sections π
  extension : Module.End ℂ V
  op : ∀ f x, D.eval π (read (A f)) x =
    extension (D.eval (w.act π) (w.normalizedOperator π F c (read f)) x)

attribute [instance] ArthurAction.addV ArthurAction.modV

namespace ArthurAction

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {U : Type u} [AddCommGroup U] [Module ℂ U]
    {A : Module.End ℂ U} (X : ArthurAction.{g,r,u} G A)

/-- Evaluate a section in these coordinates. -/
def value (x : G) : U →ₗ[ℂ] X.V where
  toFun f := X.D.eval X.π (X.read f) x
  map_add' f h := by rw [map_add]; rfl
  map_smul' z f := by rw [map_smul]; rfl

/-- The normalized inducing action of a parabolic correction. -/
abbrev correction (p : X.D.P) : Module.End ℂ X.V :=
  twist X.D.half.toMonoidHom (X.π.comp X.D.split.projection) p

variable {G' : Type g'} [Group G'] [TopologicalSpace G'] [LocallyCompactSpace G']
    [NonarchimedeanGroup G'] {U' : Type u'} [AddCommGroup U'] [Module ℂ U']
    {B : Module.End ℂ U'} (Y : ArthurAction.{g',r',u'} G' B)
    {W : Type t} [AddCommGroup W] [Module ℂ W]

/-- Geometry and inducing maps of a tensor slice at one point. The evaluation
law applies to input sections. The extension compatibility is on inducing
vectors, before any intertwining integral is taken. -/
structure TensorSlice (view : U →ₗ[ℂ] W ⊗[ℂ] U') (x : G) where
  j : G' →* G
  p : X.D.P
  rep : X.w.rep⁻¹ = p.val * j Y.w.rep⁻¹
  lift : Y.D.N → X.D.N
  lift_val : ∀ v, (lift v).val = j v.val
  ι : Y.w.domain → X.w.domain
  quotient : ∀ v : Y.D.N, ι (Quotient.mk _ v) = Quotient.mk _ (lift v)
  matchLine : X.C.MatchesWeyl Y.C ι X.c Y.c
  a : ℝ
  height : ∀ y, X.C.height (p.val * (j y * x)) = Y.C.height y + a
  e : W ⊗[ℂ] Y.V ≃ₗ[ℂ] X.V
  δ : G' → ℂˣ
  weight : ∀ (v : Y.D.N) y, δ (Y.w.rep⁻¹ * v * y) = δ y
  slice : ∀ f y, X.value (j y * x) f = (δ y : ℂ) • e
    (TensorProduct.map LinearMap.id (Y.value y) (view f))
  levi : Y.D.M →* X.D.M
  continuous : Continuous levi
  equivariant : ∀ m u v, e (u ⊗ₜ[ℂ] Y.π m v) = X.π (levi m) (e (u ⊗ₜ[ℂ] v))
  extension : ∀ u v, X.extension (X.correction p (e (u ⊗ₜ[ℂ] v))) =
    e (u ⊗ₜ[ℂ] Y.extension v)

end ArthurAction

/-- A regular reflection at a tensor slice acts on the moving factor. -/
def ArthurTensorStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {U : Type u} [AddCommGroup U] [Module ℂ U]
    {A : Module.End ℂ U} {X : ArthurAction.{g,r,u} G A}
    {G' : Type g'} [Group G'] [TopologicalSpace G'] [LocallyCompactSpace G']
    [NonarchimedeanGroup G'] {U' : Type u'} [AddCommGroup U'] [Module ℂ U']
    {B : Module.End ℂ U'} {Y : ArthurAction.{g',r',u'} G' B}
    {W : Type t} [AddCommGroup W] [Module ℂ W]
    {view : U →ₗ[ℂ] W ⊗[ℂ] U'} {x : G},
    X.TensorSlice Y view x → ∀ f, view (A f) = TensorProduct.map LinearMap.id B (view f)

end Langlands.Endoscopy.CoTempered
