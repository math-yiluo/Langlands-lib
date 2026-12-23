import Langlands.Representation.Aubert.TerminalPresentation
import Langlands.Representation.Aubert.CutTerminalEffectivity
import Langlands.Representation.Aubert.General.Terminal

/-! # Equivariant presentations of the two terminal objects -/

noncomputable section
namespace Langlands.Aubert

universe uI uG uV uX uF

namespace CutComplex.Diagram

variable {ι : Type uI} [LinearOrder ι] [Fintype ι] {G : Type uG} [Group G]
    (D : Diagram.{uI,uV} ι) (k : ℕ) {X : Type uX} [AddCommGroup X] [Module ℂ X]
    (ρ : ∀ s, Representation ℂ G (D.Obj s)) (τ : Representation ℂ G X)

/-- A terminal presentation whose projection intertwines the degree and quotient actions. -/
structure EquivariantPresentation extends D.Presentation k X where
  equivariant : ∀ g v, π (FiniteProduct.representation
    (fun s : {s : Finset ι // s.card = k} => ρ s.val) g v) = τ g (π v)

variable {D k ρ τ}

theorem EquivariantPresentation.gen_action (P : D.EquivariantPresentation k ρ τ)
    (s : Finset ι) (g : G) (v : D.Obj s) :
    P.gen s (ρ s g v) = τ g (P.gen s v) := by
  by_cases hs : s.card = k
  · let t : {s : Finset ι // s.card = k} := ⟨s, hs⟩
    rw [P.gen_single t, P.gen_single t, ← P.equivariant]
    apply congrArg P.π
    funext u
    rw [FiniteProduct.representation_apply]
    by_cases hu : u = t
    · subst u
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hu, map_zero]
  · rw [P.gen_zero hs, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end CutComplex.Diagram

namespace ActualCutComplex
open GeneralLinear

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData) {n : ℕ}

/-- The actual finite-length matrix quotient with its degree-zero convention. -/
def terminalPresentation :
    letI := T.topology
    ∀ (A : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier))
      (hA : A.HasFiniteLength) (k : ℕ),
      (diagram T A.representation).EquivariantPresentation k
        (fun s => Transition.term T (shape s) A.representation)
        (terminalObject.{uF,uV} F T A hA k).val.representation := by
  letI := T.topology
  intro A hA k
  cases k with
  | zero =>
    exact { π := LinearMap.id
            surj := Function.surjective_id
            ker := LinearMap.ker_id
            equivariant := fun _ _ => rfl }
  | succ k =>
    let S := LinearMap.range ((diagram T A.representation).degreeDifferential k)
    exact { π := S.mkQ
            surj := S.mkQ_surjective
            ker := S.ker_mkQ
            equivariant := fun _ _ => rfl }

end ActualCutComplex

namespace General.Complex

variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
    {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G]
    (P M U : Finset ι → Subgroup G)
    (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
    (hclosed : ∀ s, IsClosed (U s : Set G))
    (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
    (hP : Antitone P) (hU : Monotone U)

/-- The normalized complex uses its quotient projection also in degree zero. -/
def terminalPresentation (A : SmoothRep.{0, uG, max uG uV} ℂ G) (k : ℕ) :
    (diagram P M U h hclosed hδ hP hU A).EquivariantPresentation k
      (termRepresentation P M U h hclosed A)
      (terminalRepresentation P M U h hclosed hδ hP hU A k) where
  π := (terminalProjection P M U h hclosed hδ hP hU A k).toLinearMap
  surj := terminalProjection_surjective P M U h hclosed hδ hP hU A k
  ker := by
    refine (terminalProjection_ker P M U h hclosed hδ hP hU A k).trans ?_
    cases k <;> rfl
  equivariant _ _ := rfl

end General.Complex
end Langlands.Aubert
