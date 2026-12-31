import Langlands.Endoscopy.CoTempered.FlagTests
import Langlands.Endoscopy.CoTempered.FlagCentral
import Langlands.Endoscopy.CoTempered.FlagDynamic

/-! # The central calculation at a marked occurrence of the integral diagram -/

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

omit [NonarchimedeanGroup X.G] [SecondCountableTopology X.G] in
/-- The same tempered key controls both the Jacquet count and the action on the
selected middle member. The even case uses no tempered reflection. -/
theorem middle_data (packet : L.PacketInput G) (temp : L.TemperedInput G)
    (middle : StarMiddle mark.hnt)
    (A : middle.Y.representation.IntertwiningMap middle.Y.representation)
    (even : Even X.b → A = 1)
    (odd : ¬Even X.b → T.τ.G.degree ≤ G.degree ∧
      SecondCountableTopology ((L.table G.extension).group T.τ).X ∧
      Function.Injective ((L.table G.extension).packet T.τ).pairing ∧
      Central.Reflection (L.ops G.extension) (x := T.τ) (m := X.residual) (Y := middle.Y)
        X.eτ A (congrArg StarMember.group T.residual)) :
    (¬Even X.b → repLength middle.Y.representation ≤ 2 ∧
      HasJordanHolderMultiplicity middle.Y.obj X.τ.obj 1) ∧
    ∀ v, A (middle.ι v) = (if Even X.b then (1 : ℂ) else X.residualValue) • middle.ι v := by
  by_cases h : Even X.b
  · refine ⟨fun n => (n h).elim, fun v => ?_⟩
    rw [even h, ite_eq_left h, one_smul]
    rfl
  obtain ⟨degree,sc,sep,F⟩ := odd h
  obtain ⟨he,ha,hm⟩ := SelectedReflection.tempered_input L G packet temp T.τ T.same degree T.temp
  let := sc
  have reg : ((L.table G.extension).group T.τ).haar.Regular := inferInstance
  obtain ⟨count,value⟩ := Central.reflection_data (L.ops G.extension) reg he ha hm sep
    X.residual T.residualOcc T.residual X.eτ middle.Y A F middle.ι middle.split.injective
  rw [ite_eq_right h]
  exact ⟨fun _ => count,value⟩

/-- Populate the integral inputs at the given mark. One positive flag and one
central reflection suffice for all binary coordinate identifications. -/
def FlagInput.ofReflection (packet : L.PacketInput G) (temp : L.TemperedInput G)
    (Y : Index (Quadratic V))
    (ψ₁ : Y.Param)
    (hy : Y.extension = G.extension)
    (block : BlockImage (L.table G.extension) (p.gl T.j) Y hy ψ₁)
    (k₁ : ℕ)
    (U : OpenSubgroup X.G)
    (W : IntegralDiagram.{g,max g r} X.factors.b k₁ U)
    (e : Fin k₁ → ℝ)
    (J : W.upper.Images e)
    (middle : StarMiddle mark.hnt)
    (Q : Parabolic X.G)
    (C : middle.model.Refined Q)
    (D : Realization L T Y ψ₁ C J.diagram)
    (reflection : ReflectionIdentity (L.transfer Y.extension) (Y.key ψ₁) D.M)
    (T₀ : Type j)
    [add : AddCommGroup T₀]
    [mod : Module ℂ T₀]
    (q₀ : T₀ →ₗ[ℂ] ((L.table G.extension).group p.residual).model (selected T).val)
    (Z : D.TensorCharts (W := W) (J := J) q₀)
    (R : IntegralDiagram.ReorderingData.{g,r} W e)
    (P : W.upper.Presentations e)
    (φ : (W.w₂.act ((W.P₂.onLine e).family 0)).Equiv ((W.P₂.onLine e).family 0))
    (pure : ∀ u z, Z.left.evaluate (D.S.T.op u ⊗ₜ[ℂ] z) =
      W.middleValue e φ (Z.right.evaluate (u ⊗ₜ[ℂ] z)))
    (inner : ∀ (v : middle.model.U) (y : middle.Y),
      (C.large.symm (D.charts.extension (v ⊗ₜ[ℂ] y))).1.1 1 =
        D.charts.leftValue (φ (D.charts.rightValue.symm ((D.charts.large.symm (v ⊗ₜ[ℂ] y)).1.1 1))))
    (comparison : Images.Comparison.{g,max g r,u,m,n} X.factors J)
    (products : OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty (W.upper.rectangle p).FourProducts))
    (opposite : Subgroup X.G)
    (flags : ReorderingFlags.{u,g} W.reorder.change.w Q.P opposite)
    (models : ∀ p ∈ D.factors.pieces, UntwistedGL.EqualModel.{u,z,g,max g r} p.op)
    (positive : PositiveFlag.{g,r} Q opposite (C.S.inside C.π))
    (standard : X.std.P = mark.hnt.induced.model.P)
    (even : Even X.b → D.factors.mid = 1)
    (odd : ¬Even X.b → T.τ.G.degree ≤ G.degree ∧
      SecondCountableTopology ((L.table G.extension).group T.τ).X ∧
      Function.Injective ((L.table G.extension).packet T.τ).pairing ∧
      Central.Reflection (L.ops G.extension) (x := T.τ) (m := X.residual) (Y := middle.Y)
        X.eτ D.factors.mid (congrArg StarMember.group T.residual)) :
    FlagInput.{u,g,r,i,o,t,v,k,a,l,z,j,m,n} mark paired := by
  have facts := middle_data mark packet temp middle D.factors.mid even odd
  have hP : X.std.P = Q.P := standard.trans (congrArg (fun A => A.P) C.model)
  exact { Y, ψ₁, hy, block, k₁, U, W, e, J, middle, Q, C, D, reflection, T₀, add, mod,
          q₀, Z, R, P, φ, pure, inner, comparison, products, opposite, flags, models
          jac := fun b => C.jacquet positive hP facts.1 (D.refined b).decomp (D.refined b).column paired
          residual := facts.2 }

end
end Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries
