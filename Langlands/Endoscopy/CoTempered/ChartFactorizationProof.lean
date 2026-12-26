import Langlands.Endoscopy.CoTempered.ChartFactorization
import Langlands.Endoscopy.CoTempered.MiddleParametersProof
import Langlands.Endoscopy.CoTempered.ChartCutsProof
import Langlands.Endoscopy.CoTempered.StageDescentProof
import Langlands.Endoscopy.CoTempered.PermutationDescentProof
import Langlands.Endoscopy.Classification.LocalFactorsProof
import Langlands.Endoscopy.UntwistedGL.ConsumerProof

/-! # From the two parabolic comparisons to cuts on packet charts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind UntwistedGL PacketCoordinates

universe u v w i g r o a z v₁ v₂ s

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}

/-- Transfer the trivial Deligne action in a chart row from the base key to
the parameter presented at the row's own key. -/
theorem PacketCoordinates.Row.coTempered {x : Key K} (Y : A.Row x)
    {V : Type s} [Group V] [TopologicalSpace V] {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)}
    (M : B.BlockModels ρ) (hp : B.Presents x) : x.G.CoTempered x.ψ := by
  apply (B.coTempered_iff_blocks x hp).mpr
  intro b hb d
  have same (y : Key K) :
      (B.block y.G y.field_eq b).val ((1,d),1) = 1 ↔ (ρ b).val ((1,d),1) = 1 := by
    obtain ⟨e, he⟩ := M.compare y.G y.field_eq b
    have eq := he 1 d 1
    rw [map_one] at eq
    have eid : e.conj LinearMap.id = LinearMap.id := by ext; simp
    have test (m : ComplexGL (B.C.dim b)) : m = 1 ↔ Matrix.toLin' m.val = LinearMap.id := by
      rw [← Matrix.toLin'_one, Matrix.toLin'.injective.eq_iff]
      exact ⟨by rintro rfl; rfl, fun h => Units.ext h⟩
    rw [test, test ((ρ b).val ((1,d),1)), eq]
    exact ⟨fun h => (congrArg e.conj h).trans eid, fun h => e.conj.injective (h.trans eid.symm)⟩
  exact (same x).mpr ((same A.base).mp (Y.co b hb d))

/-- The factorization of charts from the intermediate keys, the choice of the
two charts of a cut and the descent of the inner and final reflections. -/
theorem chartFactorizationOf
    (middle : MiddleParametersStatement.{u,v,w,i,g,r,o})
    (cuts : ChartCutsStatement.{u,v,w,i,g,r,o,a})
    (stage : StageDescentStatement.{u,v,w,i,g,r,o,o,i,max g (r+1),v₁,v₂}) :
    ChartFactorizationStatement.{u,v,w,i,g,r,o,a,z,v₁,v₂,s} := by
  intro he hr W _ _ K B D R G A V _ _ ρ M hp hc Y H
  have co (x : Key K) (hx : InRange G x) (p : B.Presentation x) :
      p.residual.G.CoTempered p.residual.ψ :=
    (Y x hx p).source.coTempered M (hp _)
  refine ⟨co, cuts Y (middle B hp hc G) co ?_ ?_⟩
  · intro L T t x p P h
    obtain ⟨J,hcJ,lT,nT,cT,lL,nL,lJ,nJ,X,hm⟩ := H.merge p P h
    obtain ⟨Q,rfl,hR⟩ := permutationDescent P J hcJ X
    exact ⟨Q, ((consumer.{u,z,g,r,i,o,v,w,o,i,max g (r+1)} he hr).2
      Q hcJ X.w X.op hR hm).2⟩
  · intro L U T t x y p q s hq hs P I O hP hI hO keep last
    obtain ⟨lT,nT,tT,cT,lU,nU,lJ,nJ,⟨X⟩⟩ := H.stage p q s hq hs P I O hP hI hO keep last
    exact stage P I O X

/-- Analytic models of the cuts give the factorization of packet charts, and
every residual parameter of a presentation in range is co-tempered. -/
theorem chartFactorization : ChartFactorizationStatement.{u,v,w,i,g,r,o,a,z,v₁,v₂,s} :=
  chartFactorizationOf middleParameters chartCuts stageDescent

end Langlands.Endoscopy.CoTempered
