import Langlands.Endoscopy.CoTempered.FlagConclusion
import Langlands.Endoscopy.CoTempered.StarFieldEquationProof

/-! # The integral diagram at the marks of the scalar induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open GenericIntertwining PairedExtension Mixed Mixed.UpperSeries
open scoped TensorProduct Classical
universe u g r i o t v k a l z j m n
set_option maxHeartbeats 3100000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false

section
variable {V : Type t} [Group V] [TopologicalSpace V]
  {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
  {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
  {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
  {T : StarKeyData X (L.table G.extension) p}
  {Y : Index (Quadratic V)} {ψ₁ : Y.Param}
  {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {N : p.Counts} {y : N.Occ}
  (mark : StarMarked (L.ops G.extension) S T N y) (paired : X.I.act.IntertwiningMap X.I.act)

/-- Recover the inverse on the maximal induction from the normalized
packet action in the coordinates of this realization. -/
theorem Realization.bijective {A : SortedModel X} {Q : Parabolic X.G} {C : A.Refined Q}
    {U : OpenSubgroup X.G} {F : WeylDiagram.{g,max g r} U}
    (D : Realization L T Y ψ₁ C F) (norm : PacketCoordinates.Normalized (L.ops G.extension) p) :
    Function.Bijective (F.maximal 0) := by
  let c := selected T
  let E := (F.I.extension F.w D.maximal (D.M.op c)).trans D.maximal.source
  have eq : ∀ f, E (F.maximal 0 f) = D.M.paired c (D.maximal.source f) := by
    intro f
    rw [F.I.normalized_of_compact F.w D.maximal (D.M.op c) (F.maximal 0) D.value]
    exact F.I.selfMap F.w D.maximal (D.M.op c) f
  have h := D.model.paired_bijective norm c
  constructor
  · intro f g he
    exact D.maximal.source.injective (h.1 ((eq f).symm.trans ((congrArg E he).trans (eq g))))
  · intro g
    obtain ⟨v,hv⟩ := h.2 (E g)
    obtain ⟨f,rfl⟩ := D.maximal.source.surjective v
    exact ⟨f, E.injective ((eq f).trans hv)⟩

/-- The two inner tests, analytic and packet data at a single occurrence,
before using packet normalization or the scalar equation. -/
structure FlagInput where
  Y : Index (Quadratic V)
  ψ₁ : Y.Param
  hy : Y.extension = G.extension
  block : BlockImage (L.table G.extension) (p.gl T.j) Y hy ψ₁
  k₁ : ℕ
  U : OpenSubgroup X.G
  W : IntegralDiagram.{g,max g r} X.factors.b k₁ U
  e : Fin k₁ → ℝ
  J : W.upper.Images e
  middle : StarMiddle mark.hnt
  Q : Parabolic X.G
  C : middle.model.Refined Q
  D : Realization L T Y ψ₁ C J.diagram
  reflection : ReflectionIdentity (L.transfer Y.extension) (Y.key ψ₁) D.M
  T₀ : Type j
  [add : AddCommGroup T₀]
  [mod : Module ℂ T₀]
  q₀ : T₀ →ₗ[ℂ] ((L.table G.extension).group p.residual).model (selected T).val
  Z : D.TensorCharts (W := W) (J := J) q₀
  R : IntegralDiagram.ReorderingData.{g,r} W e
  P : W.upper.Presentations e
  φ : (W.w₂.act ((W.P₂.onLine e).family 0)).Equiv ((W.P₂.onLine e).family 0)
  pure : ∀ u z, Z.left.evaluate (D.S.T.op u ⊗ₜ[ℂ] z) =
    W.middleValue e φ (Z.right.evaluate (u ⊗ₜ[ℂ] z))
  inner : ∀ (v : middle.model.U) (y : middle.Y),
    (C.large.symm (D.charts.extension (v ⊗ₜ[ℂ] y))).1.1 1 =
      D.charts.leftValue (φ (D.charts.rightValue.symm ((D.charts.large.symm (v ⊗ₜ[ℂ] y)).1.1 1)))
  comparison : Images.Comparison.{g,max g r,u,m,n} X.factors J
  products : OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty (W.upper.rectangle p).FourProducts)
  opposite : Subgroup X.G
  flags : ReorderingFlags.{u,g} W.reorder.change.w Q.P opposite
  jac : ∀ b : Binary (T := T) paired D.M, (D.refined b).maps.JacquetData Q opposite
  models : ∀ p ∈ D.factors.pieces, UntwistedGL.EqualModel.{u,z,g,max g r} p.op
  residual : ∀ x, D.factors.mid (middle.ι x) =
    (if Even X.b then (1 : ℂ) else X.residualValue) • middle.ι x

namespace FlagInput
variable {mark paired} (A : FlagInput.{u,g,r,i,o,t,v,k,a,l,z,j,m,n} mark paired)
  (op : HEq paired ((L.ops G.extension).blockOp p T.one T.j p.flipAll
    (((L.table G.extension).packet p.residual).toSupport y.1)).selfMap)
  (packet : L.PacketInput G) (norm : PacketCoordinates.Normalized (L.ops G.extension) p)
  (free : ((L.table G.extension).packet p.residual).MultiplicityFree)

/-- The marked scalar and diagram obtained using packet normalization. -/
def output (packet : L.PacketInput G) (norm : PacketCoordinates.Normalized (L.ops G.extension) p)
    (free : ((L.table G.extension).packet p.residual).MultiplicityFree) :
    @Realization.Specialized V _ _ L G ψ p X _ _ T A.Y A.ψ₁ A.k₁ A.U A.W A.e A.J Λ S N y
      mark A.middle A.Q A.C A.D paired op := by
  let := A.add
  let := A.mod
  exact A.D.specialize (W := A.W) (J := A.J) (mark := mark) (middle := A.middle) (paired := paired)
    op A.Z packet A.hy A.block free A.reflection A.R A.P A.φ A.pure A.inner A.comparison
    A.products (A.D.bijective norm) A.opposite A.flags (A.jac _) A.models A.residual

include A op packet norm free in
theorem test (eqn : X.Equation) : ∃ M : StarMaps X, StarAt (L.ops G.extension) p N y T M ∧
    StarTest M := by
  let H := A.output op packet norm free
  exact ⟨_,H.marked,H.test eqn⟩

end FlagInput
end

section
variable {V : Type t} [Group V] [TopologicalSpace V]
  {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {K : Option (Quadratic V)}
  {x : Key K} {p : (L.table K).Presentation x} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
  {X : StarData.{u,g,max g r,i,o}} {T : StarKeyData X (L.table K) p} {N : p.Counts} {y : N.Occ}

/-- Integral inputs at an arbitrary key of the fixed table. -/
def FlagAtKey (M : StarMarked (L.ops K) S T N y) (paired : X.I.act.IntertwiningMap X.I.act) : Prop := by
  letI := X.nonarchimedean
  cases x with
  | mk G eq ψ =>
    subst K
    exact ∃ _ : SecondCountableTopology X.G,
      Nonempty (FlagInput.{u,g,r,i,o,t,v,k,a,l,z,j,m,n} M paired)

theorem flagTests (packet : L.PacketInput x.G) (norm : PacketCoordinates.Normalized (L.ops K) p)
    (free : ((L.table K).packet p.residual).MultiplicityFree)
    (marks : ∀ d : ((L.table K).packet p.residual).Occ,
      ∃ (I : StarInducing.{u,g,max g r,i,o,t,v,k} p) (Q : StarSource I S d)
        (Y : StarSelection (L.ops K) N Q),
        FlagAtKey.{u,g,r,i,o,t,v,k,a,l,z,j,m,n} Y.mark Y.paired ∧ Y.X.Equation) :
    HasStarTests.{u,g,max g r,i,o,t,v,k,a} (L.ops K) p N := by
  cases x with
  | mk G eq ψ =>
    subst K
    intro d
    obtain ⟨I,Q,Y,H,eqn⟩ := marks d
    let := Y.X.nonarchimedean
    obtain ⟨_, ⟨A⟩⟩ := H
    exact ⟨Y.s,Y.X,Y.key,A.test (by rw [Y.index]; exact Y.operator) packet norm free eqn⟩
end

end Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates MainDiagram
open scoped Classical
universe u g r i o w t v k a l e h f b j m n s n₁ f₁ j₁ q z j₂ m₂ n₂
set_option maxHeartbeats 3100000
set_option maxRecDepth 4096

/-- Use the scalar induction on the fixed field to choose the mark for
each inducing occurrence. Only these marks need integral realizations. -/
theorem starFieldIntegralTests
    (lem : StarFieldEquationLemmas.{u,g,r,i,o,w,t,v,k,a,l,e,h,f,b,j,m,n,s,n₁,f₁,j₁,q})
    {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)) (hp : L.PacketInput G)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (ha : U.Assigned) {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (coords : PacketCoordinates (L.table G.extension)) (std : StandardRange (L.table G.extension))
    (W : Type w) [DecidableEq W] (labels : Nonempty (W ≃ A.P.Label))
    (rows : ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
        (starScope L G (A.domain (L.ops G.extension))),
      ∀ h co, Nonempty (StarRowInputs.{u,g,r,i,o,w,t,v,k,a,l,s,n₁,f₁,j₁,f,b,j,m,n,q}
        L (G := G) U c h co))
    (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x)
    (one : p.t = 1) (j₀ : Fin p.t) (N : p.Counts) (real : (L.ops G.extension).Realizes p N)
    (hr : A.Rows N j₀) (del : StarFieldDeletions.{u,g,r,i,o,t,v,k,a,l,e,h} L A N)
    (norm : Normalized (L.ops G.extension) p)
    (free : ((L.table G.extension).packet p.residual).MultiplicityFree)
    (flags : ∀ {d : ((L.table G.extension).packet p.residual).Occ}
      {I : StarInducing.{u,g,max g r,i,o,t,v,k} p} {Q : StarSource I S d}
      (Y : StarSelection (L.ops G.extension) N Q), A.domain (L.ops G.extension) Y.mark →
        ExistenceInputs N S Y.mark.ρ Y.X.factors.a Y.X.factors.b →
        PacketSeries.FlagAtKey.{u,g,r,i,o,t,v,k,a,l,z,j₂,m₂,n₂} Y.mark Y.paired) :
    HasStarTests.{u,g,max g r,i,o,t,v,k,a} (L.ops G.extension) p N ∧
      (((L.table G.extension).packet x).MultiplicityFree →
        ∀ D : (L.ops G.extension).Splitting p N, (L.ops G.extension).Distinguished p N D) := by
  have packet : L.PacketInput x.G := by
    rcases hx.1 with eq | lt
    · rw [eq]
      exact hp
    · exact ⟨fun ψ _ => hp.2 x.G lt ψ, fun J h => hp.2 J (h.trans lt)⟩
  have tests : HasStarTests.{u,g,max g r,i,o,t,v,k,a} (L.ops G.extension) p N := by
    refine PacketSeries.flagTests.{u,g,r,i,o,t,v,k,a,l,z,j₂,m₂,n₂} (S := S) packet norm free ?_
    intro d
    obtain ⟨I,Q,Y,dom,ex,eqn⟩ := starFieldEquation lem L G hp U ha A coords std W labels rows
      x hx p one j₀ N real hr del d
    exact ⟨I,Q,Y,flags Y dom ex,eqn⟩
  exact ⟨tests,fun mf D => ((lem.summand (L.ops G.extension) p).2 N D mf).2 tests⟩

end Langlands.Endoscopy.CoTempered
