import Langlands.Endoscopy.CoTempered.MarkedMixed
import Langlands.Endoscopy.UntwistedGL.ConsumerStatement

/-! # The mixed comparison at an arbitrary packet key -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MainDiagram GenericIntertwining PairedExtension
open scoped Classical

universe u g r i o t v k a l z j m n

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

/-- Data for both paths at one marked column. The maximal map's injectivity
will be supplied from the normalized packet operator. -/
def StarMixedAt {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {K : Option (Quadratic V)} {x : Key K}
    {p : (L.table K).Presentation x} {X : StarData.{u,g,max g r,i,o}}
    (T : StarKeyData X (L.table K) p) {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ρ : Λ} (H : HNTRealization X S ρ) (paired : X.I.act.IntertwiningMap X.I.act) : Prop := by
  letI := X.nonarchimedean
  cases x with
  | mk G eq ψ =>
    subst K
    exact ∃ (_ : SecondCountableTopology X.G) (Y : Index (Quadratic V)) (ψ₁ : Y.Param)
      (middle : StarMiddle H) (Q : Parabolic X.G) (C : middle.model.Refined Q)
      (E : RefinedCompact L T paired Y ψ₁ C),
      (Function.Injective (E.F.maximal 0) → MixedFamily.{u,g,max g r,m,n} E.F E.M.w.rep X.factors) ∧
      (∀ h ∈ E.decomp.pieces, UntwistedGL.EqualModel.{u,z,g,max g r} h.op) ∧
      (Even X.b → E.decomp.mid = 1) ∧
      (¬ Even X.b → ∀ v, E.decomp.mid (middle.ι v) = X.residualValue • middle.ι v) ∧
      ∃ (opposite : Subgroup X.G), E.maps.JacquetData Q opposite ∧
      ∃ (P : Parabolic X.G) (w : Lift C.F P) (_ : MeasurableSpace w.domain) (_ : BorelSpace w.domain)
        (J : MatchedReorder w C.π) (M : E.identification.ReorderModels J.family),
        M.source = E.fine ∧ IsClosed (C.F.M : Set X.G) ∧
        ReorderingFlags.{u,g} w Q.P opposite ∧
        HaveSameJordanHolderFactors (Rep.of middle.model.P₂.act) (Rep.of E.column.P₁.act) ∧
        (∃ hy : Y.extension = G.extension, BlockImage (L.table G.extension) (p.gl T.j) Y hy ψ₁) ∧
        ReflectionIdentity (L.transfer Y.extension) (Y.key ψ₁) E.M ∧
        ∃ (U : Type j) (_ : AddCommGroup U) (_ : Module ℂ U)
          (q₀ : U →ₗ[ℂ] ((L.table G.extension).group p.residual).model (inducingClass L T).val),
          Nonempty (E.F.Slices E.maximal E.S q₀)

/-- The marked test for use with the scalar equation at the same key. -/
def StarMixedStatement : Prop :=
  NormalizedProductOnStatement.{g,max g r} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {x : Key K} {p : (L.table K).Presentation x}
    {X : StarData.{u,g,max g r,i,o}} {T : StarKeyData X (L.table K) p}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {N : p.Counts} {y : N.Occ}
    (M : StarMarked (L.ops K) S T N y) (paired : X.I.act.IntertwiningMap X.I.act),
    L.PacketInput x.G → HEq paired ((L.ops K).blockOp p T.one T.j p.flipAll
      (((L.table K).packet p.residual).toSupport y.1)).selfMap →
    PacketCoordinates.Normalized (L.ops K) p → ((L.table K).packet p.residual).MultiplicityFree →
    StarMixedAt.{u,g,r,i,o,t,v,k,a,l,z,j,m,n} L T M.hnt paired →
    ∃ C : StarColumn M.hnt paired, X.Equation → StarTest C.maps

end Langlands.Endoscopy.CoTempered
