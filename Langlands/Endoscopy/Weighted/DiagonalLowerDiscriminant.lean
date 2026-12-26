import Langlands.Endoscopy.Weighted.DiagonalClosedFibre
import Langlands.Endoscopy.Weighted.DiagonalBranchEvaluation
import Langlands.Endoscopy.Weighted.DiagonalEquation

/-! # The discriminant on the quotient charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo InvariantCoordinates MvPolynomial DiagonalPencil
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {E : RootInduction ρ σ S M}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {r : ℕ} [NeZero r] (B : E.DiagonalModel π r)
    {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)

/-- The ambient discriminant evaluated on a tuple of sections, as a function on the
quotient chart. -/
def lowerDiscriminant (s : Bool) (hx : J.Sections m x) : B.twist.P.deckFixed s := by
  let y := fun i => B.twist.P.sectionComponent s (x i)
  let δ := E.endoscopicAction.comp B.twist.d
  refine ⟨aeval y (E.endoscopicChart.ambientDiscriminant B.data.T), ?_⟩
  intro ξ
  have h : (B.twist.P.rationalDeck s ξ).toAlgHom.comp (aeval y) =
      (aeval y).comp (action B.data.T δ ξ) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, AlgHom.comp_apply, B.data.linear.evaluate]
    change B.twist.P.rationalDeck s ξ (B.twist.P.sectionComponent s (x i)) = _
    rw [← B.twist.P.sectionComponent_deck, hx.compatible, map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  have he := DFunLike.congr_fun h (E.endoscopicChart.ambientDiscriminant B.data.T)
  have hd : E.endoscopicChart.MatchesAction (ρ.comp B.twist.d) δ :=
    fun g => E.endoscopic_matches (B.twist.d g)
  simp only [AlgHom.comp_apply, hd.ambientDiscriminant] at he
  exact he

variable {B}

theorem lowerDiscriminant_apply (s : Bool) :
    (B.lowerDiscriminant s hx).val = aeval (fun i => B.twist.P.sectionComponent s (x i))
      (E.endoscopicChart.ambientDiscriminant B.data.T) := rfl

theorem lowerDiscriminant_ne_zero (hl : B.Liftable J) : B.lowerDiscriminant true hx ≠ 0 := by
  obtain ⟨b, hb, _⟩ := hl.lift m x hx
  obtain ⟨Y, hy, hY⟩ := b.property.1
  have he := E.endoscopicChart.aeval_ambientDiscriminant_ne_zero B.data.T hY
  have hp := hb Y hy
  simp only [hp, DiagonalPencil.localPoint, point_generator] at he
  intro hz
  apply he
  have h := congrArg (fun z : B.twist.P.deckFixed true => B.twist.localChart true z.val) hz
  change B.twist.localChart true (B.lowerDiscriminant true hx).val = B.twist.localChart true 0 at h
  rw [lowerDiscriminant_apply, comp_aeval_apply, map_zero] at h
  exact h

theorem lowerDiscriminant_notMem_true (o : B.twist.P.FibrePoint true)
    (ho : o.basePlace ≠ (B.twist.P.markedPoint true).basePlace) :
    B.lowerDiscriminant true hx ∉ o.basePlace := by
  have hn : o ∉ (B.twist.P.markedPoint true).orbit := by
    rintro ⟨g, rfl⟩
    exact ho (FibrePoint.basePlace_move _ g)
  change o.residue (B.lowerDiscriminant true hx).val ≠ 0
  rw [lowerDiscriminant_apply, comp_aeval_apply]
  exact hx.open_true o hn

theorem lowerDiscriminant_notMem_false (o : B.twist.P.FibrePoint false) :
    B.lowerDiscriminant false hx ∉ o.basePlace := by
  change o.residue (B.lowerDiscriminant false hx).val ≠ 0
  rw [lowerDiscriminant_apply, comp_aeval_apply]
  exact hx.open_false o

theorem lowerDiscriminant_unit_on_fibre {s : Bool} {q : Ideal (B.twist.P.deckFixed s)}
    (hq : q ∈ B.twist.P.zeroFibre s)
    (ho : q ≠ (B.twist.P.markedPoint s).basePlace ∨ s = false) :
    B.lowerDiscriminant s hx ∉ q := by
  rw [zeroFibre_eq] at hq
  obtain ⟨o, rfl⟩ := hq
  cases s with
  | false => exact lowerDiscriminant_notMem_false hx o
  | true => exact lowerDiscriminant_notMem_true hx o (ho.resolve_right (by decide))

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
