import Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame

/-! # Transport of the frame and correction through the base field isomorphism -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Correspondence

universe u v a l g d

namespace PadicClassical

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {k : Kind} {n : ℕ} {L : Levi k n} {K : Type l} [Field K] [Algebra F.Carrier K]
  {G : Type g} [Group G] [TopologicalSpace G] {U : Frame k n K G} {D : Parabolic G}

private theorem base_neg : baseFieldUnitsEquiv F (-1) = -1 := by
  exact Units.map_neg_one (IntermediateField.botEquiv F.Carrier (AlgebraicClosure F.Carrier))

/-- Precompose each rational cocharacter with the canonical map on units. -/
theorem baseFrame (h : U.Realizes L D F.Carrier) :
    letI := baseAlgebra F K
    U.Realizes L D (baseExtension F).field := by
  let := baseAlgebra F K
  refine ⟨h.1, h.2.1, ?_⟩
  intro y
  have hc := Frame.represents_eval h y
  refine ⟨(Frame.eval h y).comp (baseFieldUnitsEquiv F).toMonoidHom,
    fun t => hc.1 (baseFieldUnitsEquiv F t), fun t => hc.2.1 (baseFieldUnitsEquiv F t), ?_⟩
  change Frame.eval h y (baseFieldUnitsEquiv F (-1)) ∈ Subgroup.center D.M
  rw [base_neg]
  exact hc.2.2

theorem base_eval (h : U.Realizes L D F.Carrier) (y : L.splitCenter)
    (t : (baseExtension F).fieldˣ) :
    letI := baseAlgebra F K
    Frame.eval (baseFrame F h) y t = Frame.eval h y (baseFieldUnitsEquiv F t) := by
  let := baseAlgebra F K
  apply Subtype.ext
  apply h.1.1
  exact ((Frame.represents_eval (baseFrame F h) y).1 t).trans
    ((Frame.represents_eval h y).1 (baseFieldUnitsEquiv F t)).symm

end PadicClassical

open PadicClassical

theorem padicBaseFrame : PadicBaseFrameStatement.{u,v,a,l,g,d} := by
  intro p _ F k n L K _ _ G _ _ U D h
  let := baseAlgebra F K
  have hn (y : L.splitCenter) : Frame.eval (baseFrame F h) y (-1) = Frame.eval h y (-1) :=
    (base_eval F h y (-1)).trans (congrArg (Frame.eval h y) (base_neg F))
  refine ⟨baseFrame F h, base_eval F h, hn, ?_, ?_⟩
  · intro τ V _ _ π
    have he : Units.map (algebraMap (baseExtension F).field K).toMonoidHom (-1) =
        Units.map (algebraMap F.Carrier K).toMonoidHom (-1) :=
      (Units.map_neg_one (algebraMap (baseExtension F).field K)).trans
        (Units.map_neg_one (algebraMap F.Carrier K)).symm
    unfold GLBlocks.Occurs
    rw [he]
  · intro D' D'' r s t a b q
    exact ⟨⟨q.x, q.sum_eq, q.p, q.inv_eq.trans (hn q.x).symm, q.square⟩, rfl, rfl⟩

end Langlands.Endoscopy.GenericIntertwining
