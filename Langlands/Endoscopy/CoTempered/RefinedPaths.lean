import Langlands.Endoscopy.CoTempered.SortedRefinement

/-! # Both paths of the diagram under refinement -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open GenericIntertwining PairedExtension MeasureTheory Induction.BinaryTensor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.LocalFactor

universe u g r i o t v k a w h j m n l

section
variable {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
    {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
    (K : StarKeyData X (L.table G.extension) p) (paired : X.I.act.IntertwiningMap X.I.act)
    (Y : Index (Quadratic V)) (ψ₁ : Y.Param)

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

/-- The sorted induction is compared with the compact family after expansion
along a refinement. On the maximal induction use the binary coordinates
of the packet operator. -/
structure RefinedCompact {A : SortedModel X} {Q : Parabolic X.G} (C : A.Refined Q) where
  decomp : A.Decomposition
  U : OpenSubgroup X.G
  F : WeylDiagram.{g,max g r} U
  M : Model (L.table G.extension) p.residual X.ambient.group
    ((L.transfer Y.extension).gl (Y.key ψ₁)).glGroup ((L.transfer Y.extension).gl (Y.key ψ₁)).rep
  S : Standard (L.transfer Y.extension) (Y.key ψ₁)
  fine : (F.P₂.induced 0).act.Equiv (C.F.ind C.π.representation)
  target : ((F.P₂.translate F.w₂).induced 0).act.Equiv
    (A.P.ind ((external A.ρ A.Y.representation).comp decomp.w.act.symm.toMonoidHom))
  maximal : LeviCoordinates (F.I.family 0) (F.I.modelLift F.w)
    (levi (L.table G.extension) p.residual ((L.transfer Y.extension).gl (Y.key ψ₁)).rep
      (inducingClass L K)) M.w
  topZero : ∀ f, target (F.sorted 0 (fine.symm (C.source f))) = decomp.op.normalized f
  maxZero : F.maximal 0 = F.I.normalized F.w maximal (M.op (inducingClass L K))
  binary : X.I.act.Equiv (M.inducing (inducingClass L K)).act
  packet : ∀ f, binary (paired f) = M.paired (inducingClass L K) (binary f)

namespace RefinedCompact
variable {L K paired Y ψ₁} {A : SortedModel X}
  {Q₀ : Parabolic X.G} {C : A.Refined Q₀} (E : RefinedCompact L K paired Y ψ₁ C)

/-- Change from the specified induction to the compact picture. -/
def image : X.I.act.Equiv (E.F.I.induced 0).act := E.binary.trans E.maximal.source.symm

def source : A.P₂.act.Equiv (E.F.P₂.induced 0).act := C.source.trans E.fine.symm

/-- The column with the given sorted and maximal inductions. -/
def column : Column A.P₂ X.I := C.column E.F E.fine E.image

abbrev maps : StarMaps X := E.decomp.maps E.column paired

/-- Induce the Levi extension after returning to the coarse parabolic. -/
def extend : (A.P.ind ((external A.ρ A.Y.representation).comp
    E.decomp.w.act.symm.toMonoidHom)).Equiv A.P₂.act :=
  Induction.smoothInducedEquiv A.P.P (twistEquiv A.P.half.toMonoidHom
    (Representation.Equiv.mk E.decomp.op.extension.toLinearEquiv
      (fun p => E.decomp.op.extension.isIntertwining' (A.P.project p))))

def translated : ((E.F.P₂.translate E.F.w₂).induced 0).act.Equiv (E.F.P₂.induced 0).act :=
  E.target.trans (E.extend.trans E.source)

def identification : (E.F.compact.fiber 0).Identification :=
  E.F.identify E.translated
    (E.F.I.extension E.F.w E.maximal (E.M.op (inducingClass L K)))

theorem image_eval (f) : E.maximal.source (E.image f) = E.binary f :=
  E.maximal.source.toLinearEquiv.apply_symm_apply _

theorem paired_eq (f) :
    E.maximal.source (E.image (E.maps.paired f)) = E.M.paired (inducingClass L K) (E.maximal.source (E.image f)) :=
  (E.image_eval _).trans ((E.packet f).trans (congrArg (E.M.paired (inducingClass L K)) (E.image_eval f).symm))

set_option maxHeartbeats 900000 in
theorem vertical (f) :
    E.image (E.maps.vertical f) = (E.F.left.column 0).vertical (E.source f) :=
  (E.F.left.column 0).change_vertical (P' := A.P₂) (I' := X.I) E.source E.image f

set_option maxHeartbeats 900000 in
theorem top (f) :
    E.source (E.maps.top f) = E.identification.top (E.source f) := by
    change _ = E.source (E.extend (E.target (E.F.sorted 0 (E.fine.symm (C.source f)))))
    rw [E.topZero]
    rfl

set_option maxHeartbeats 3200000 in
/-- Construct both paths using the compact chart of the same Weyl diagram
for the two regularity tests and the comparison of integrals. -/
theorem paths (regular : DiagramRegularityStatement.{g,max g r})
    (dual : X.factors.ResidualDual) (hy : Y.extension = G.extension)
    (block : BlockImage (L.table G.extension) (p.gl K.j) Y hy ψ₁)
    (weight_ne : weight (L.table G.extension) p.residual (inducingClass L K) ≠ 0)
    (reflection : ReflectionIdentity (L.transfer Y.extension) (Y.key ψ₁) E.M) (inj : Function.Injective (E.F.maximal 0))
    {T : Type j} [AddCommGroup T] [Module ℂ T]
    {q₀ : T →ₗ[ℂ] ((L.table G.extension).group p.residual).model (inducingClass L K).val}
    (slices : E.F.Slices E.maximal E.S q₀)
    (adm : (E.F.compact.fiber 0).AdmissibleSteps) (arrows : E.F.compact.intermediate.RegularArrows)
    (J : ∀ s, (E.F.compact.fiber s).Bottom)
    (upper : Nonempty (UpperLine.{g,max g r,w} X.factors.b E.F.compact.fiber J))
    {P Q : Parabolic X.G} {w₂ : Lift P Q} {H : Type h} [AddCommGroup H] [Module ℂ H]
    [MeasurableSpace w₂.domain] (Z : Reordering w₂ H) (ν : Measure w₂.domain) (b : ℂ → ℂ)
    (closed : IsClosed (P.M : Set X.G)) (conv : Z.Converges ν b) (reg : Z.Regular)
    (reorder : Nonempty (E.identification.ReorderModels Z))
    {P' L₀ N₀ : Subgroup X.G} {O : OuterParabolic P' L₀ N₀} (R : Reflection O)
    (I : X.G → InversionFields X.factors.ψF)
    (μ : SelfDualMeasure X.factors.F (baseExtension X.factors.F) X.factors.ψF)
    {n₂ : ℕ} (τ₂ : LRep nonarchimedean (weilSubgroup X.factors.F (baseExtension X.factors.F)) n₂)
    (same : E.M.w.rep = R.w)
    (integral : ∃ w₀ : E.F.left.P₀.model.Lift, w₀.rep = R.w ∧
      Nonempty (IntegralLine.{g,max g r,m,n} R E.F.compact.charts J
        (X.factors.maximalMultiplier μ τ₂ (I R.w)) (X.factors.refinedMultiplier μ τ₂ (I R.w)))) :
    StarPaths.{u,g,max g r,i,o,t,v,k,a,w,h,j,m,n} L G ψ p K E.maps := by
  obtain ⟨w₀, hw₀, hi⟩ := integral
  have hinj := E.F.injective E.maximal E.maxZero inj
  let C := E.F.pairedModels E.maximal E.translated
    E.maxZero slices
  exact ⟨dual, Y, hy, ψ₁, block, weight_ne, E.M, E.S, reflection, hinj,
    E.F.compact.fiber, E.F.compact.charts, J, E.identification, T, inferInstance, inferInstance,
    q₀, C, E.source, E.image, E.top, E.vertical, E.paired_eq,
    regular _ _ adm arrows, upper, P, Q, w₂, H, inferInstance, inferInstance, inferInstance,
    Z, ν, b, closed, conv, reg, reorder, P', L₀, N₀, O, R, _, inferInstance, inferInstance,
    E.F.left.P₀.model, w₀, I, μ, n₂, τ₂, same, hw₀, hi⟩

end RefinedCompact
end

section
variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)} {ψ : G.Param}
    {p : (L.table G.extension).Presentation (G.key ψ)}
    {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
    {K : StarKeyData X (L.table G.extension) p} {paired : X.I.act.IntertwiningMap X.I.act}
    {Y : Index (Quadratic V)} {ψ₁ : Y.Param}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {ρ : Λ}
    {H : HNTRealization X S ρ} (middle : StarMiddle H)
    {Q : Parabolic X.G} {C : middle.model.Refined Q} (E : RefinedCompact L K paired Y ψ₁ C)

set_option maxHeartbeats 1200000 in
/-- Keep the very same column when passing to the Jacquet and reordering
tests on the marked summand. -/
def RefinedCompact.marked
    (trivial : ∀ p ∈ E.decomp.pieces, p.op.selfMap = 1)
    (even : Even X.b → E.decomp.mid = 1)
    (odd : ¬ Even X.b → ∀ x, E.decomp.mid (middle.ι x) = X.residualValue • middle.ι x)
    (opposite : Subgroup X.G)
    (jacquet : E.maps.JacquetData Q opposite)
    {P : Parabolic X.G} {w : Lift C.F P}
    [MeasurableSpace w.domain] [BorelSpace w.domain] (μ : Measure w.domain)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (J : (C.F.ind C.π.representation).IntertwiningMap (P.ind (w.act C.π.representation)))
    (e₁ : (E.F.left.P₁.induced 0).act.Equiv (P.ind (w.act C.π.representation)))
    (closed : IsClosed (C.F.M : Set X.G)) (flags : ReorderingFlags.{u,g} w Q.P opposite)
    (integral : w.Realizes C.π.representation μ J) {c : ℂ} (hc : c ≠ 0)
    (norm : ∀ f, e₁ (E.F.left.reorder 0 f) = c • J (E.fine f))
    (factors : HaveSameJordanHolderFactors (Rep.of middle.model.P₂.act) (Rep.of E.column.P₁.act)) :
    StarColumn H paired :=
  ⟨middle, E.decomp, E.column, trivial, even, odd, Q, opposite, jacquet,
    C.compact_reordering E.F E.fine E.image E.decomp paired μ J e₁ closed flags integral hc norm,
    factors⟩

end
end Langlands.Endoscopy.CoTempered.MainDiagram
