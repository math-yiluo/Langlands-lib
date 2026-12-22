import Langlands.Endoscopy.CoTempered.PacketAnalytic
import Langlands.Endoscopy.CoTempered.ReorderSections
import Langlands.Endoscopy.CoTempered.StarBlockModelProof
import Langlands.Endoscopy.CoTempered.StarMixedProof
import Langlands.Endoscopy.CoTempered.StarReduction
import Langlands.Endoscopy.GenericIntertwining.NormalizedProductOnProof

/-! # The comparison on the selected packet column -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries
open Langlands.Endoscopy.Classification Parameter GenericIntertwining PairedExtension
open scoped Classical

universe u g r i o t v k a l z j w m n
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000

variable {V : Type t} [Group V] [TopologicalSpace V]
  {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
  {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
  {X : StarData.{u,g,max g r,i,o}}

section
variable {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
  [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
  {T : StarKeyData X (L.table G.extension) p} {N : p.Counts} {y : N.Occ}
  (M : StarMarked (L.ops G.extension) S T N y) (paired : X.I.act.IntertwiningMap X.I.act)
  (op : HEq paired ((L.ops G.extension).blockOp p T.one T.j p.flipAll
    (((L.table G.extension).packet p.residual).toSupport y.1)).selfMap)

/-- Data for the two columns over a key in its group coordinates. The
middle scalar is tested only on the chosen residual summand. -/
structure MarkedInput where
  Y : Index (Quadratic V)
  ψ₁ : Y.Param
  middle : StarMiddle M.hnt
  Q : Parabolic X.G
  C : middle.model.Refined Q
  Z : PacketCompact.{u,g,r,i,o,t,v,k,a,j} L T Y ψ₁ C
  W : Type w
  [group : Group W]
  analytic : PacketCompact.AnalyticData.{u,g,r,i,o,t,v,k,a,j,w,m,n} Z W
  models : ∀ h ∈ Z.factors.pieces, UntwistedGL.EqualModel.{u,z,g,max g r} h.op
  residual : ∀ x, Z.factors.mid (middle.ι x) =
    (if Even X.b then (1 : ℂ) else X.residualValue) • middle.ι x
  opposite : Subgroup X.G
  jacquet : ∀ b : Binary (T := T) paired Z.M, (Z.refined b).maps.JacquetData Q opposite
  P : Parabolic X.G
  w₂ : Lift C.F P
  [meas : MeasurableSpace w₂.domain]
  [borel : BorelSpace w₂.domain]
  J : MatchedReorder w₂ C.π
  checks : ∀ b : Binary (T := T) paired Z.M, J.Tests (Z.refined b).identification Z.charts.fine
  closed : IsClosed (C.F.M : Set X.G)
  flags : ReorderingFlags.{u,g} w₂ Q.P opposite
  factors : HaveSameJordanHolderFactors (Rep.of middle.model.P₂.act)
    (Rep.of (Z.upper.P₁.induced (exponents X.factors.b Z.e 0)).act)
  hy : Y.extension = G.extension
  block : BlockImage (L.table G.extension) (p.gl T.j) Y hy ψ₁
  reflection : ReflectionIdentity (L.transfer Y.extension) (Y.key ψ₁) Z.M

namespace MarkedInput
variable {M paired} (A : MarkedInput.{u,g,r,i,o,t,v,k,a,l,z,j,w,m,n} M paired)

theorem even (h : Even X.b) : A.Z.factors.mid = 1 := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := A.middle.even h y
  change A.Z.factors.mid (A.middle.ι x) = A.middle.ι x
  rw [A.residual, ite_eq_left h, one_smul]

theorem odd (h : ¬ Even X.b) (x) :
    A.Z.factors.mid (A.middle.ι x) = X.residualValue • A.middle.ι x := by
  exact (A.residual x).trans (by rw [ite_eq_right h])

include A op in
theorem mixedAt : StarMixedAt.{u,g,r,i,o,t,v,k,a,l,z,j,m,n} L T M.hnt paired := by
  let := A.group
  let := A.meas
  let := A.borel
  let b := (A.Z.atMark M op starBlockModel).some
  exact ⟨inferInstance, A.Y, A.ψ₁, A.middle, A.Q, A.C, A.Z.refined b, A.analytic.mixedFamily,
    A.models, A.even, A.odd, A.opposite, A.jacquet b, A.P, A.w₂, A.meas, A.borel, A.J,
    (A.checks b).models, (A.checks b).source, A.closed, A.flags, A.factors, ⟨A.hy, A.block⟩,
    A.reflection, A.Z.W, A.Z.add, A.Z.mod, A.Z.q₀,
    ⟨A.Z.slices b⟩⟩

end MarkedInput
end

variable {K : Option (Quadratic V)} {x : Key K} {p : (L.table K).Presentation x}
  {T : StarKeyData X (L.table K) p} {N : p.Counts} {y : N.Occ}

/-- Classical inputs at a marked occurrence for an arbitrary key. -/
def AtKey (M : StarMarked (L.ops K) S T N y) (paired : X.I.act.IntertwiningMap X.I.act) : Prop := by
  letI := X.nonarchimedean
  cases x with
  | mk G eq ψ =>
    subst K
    exact ∃ _ : SecondCountableTopology X.G,
      Nonempty (MarkedInput.{u,g,r,i,o,t,v,k,a,l,z,j,w,m,n} M paired)

theorem AtKey.mixedAt {M : StarMarked (L.ops K) S T N y}
    {paired : X.I.act.IntertwiningMap X.I.act}
    (A : AtKey.{u,g,r,i,o,t,v,k,a,l,z,j,w,m,n} M paired)
    (op : HEq paired ((L.ops K).blockOp p T.one T.j p.flipAll
      (((L.table K).packet p.residual).toSupport y.1)).selfMap) :
    StarMixedAt.{u,g,r,i,o,t,v,k,a,l,z,j,m,n} L T M.hnt paired := by
  cases x with
  | mk G eq ψ =>
    subst K
    let := X.nonarchimedean
    obtain ⟨_, ⟨H⟩⟩ := A
    exact H.mixedAt op

variable {d : ((L.table K).packet p.residual).Occ}
  {I : StarInducing.{u,g,max g r,i,o,t,v,k} p} {Q : StarSource I S d}
  (Y : StarSelection (L.ops K) N Q)

theorem selectedAt (A : AtKey.{u,g,r,i,o,t,v,k,a,l,z,j,w,m,n} Y.mark Y.paired) :
    StarMixedAt.{u,g,r,i,o,t,v,k,a,l,z,j,m,n} L Y.key Y.mark.hnt Y.paired := by
  apply A.mixedAt
  rw [Y.index]
  exact Y.operator

theorem selectedTest (A : AtKey.{u,g,r,i,o,t,v,k,a,l,z,j,w,m,n} Y.mark Y.paired)
    (packet : L.PacketInput x.G) (norm : PacketCoordinates.Normalized (L.ops K) p)
    (free : ((L.table K).packet p.residual).MultiplicityFree) :
    ∃ C : StarColumn Y.mark.hnt Y.paired, Y.X.Equation → StarTest C.maps := by
  refine starMixed normalizedProductOn L Y.mark Y.paired packet ?_ norm free (selectedAt Y A)
  rw [Y.index]
  exact Y.operator

end Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries
