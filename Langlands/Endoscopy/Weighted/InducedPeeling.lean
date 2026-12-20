import Langlands.Endoscopy.Weighted.RootSplitting
import Langlands.Endoscopy.Weighted.StandardLocal

/-! # Cancellation at the original endoscopic parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard CentralProjection Multiplicative

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {E : RootInduction ρ σ S M}

/-- The full expansion on the reachable rows, with multiplicity by lift. -/
def expansion (E : RootInduction ρ σ S M) (f : E.Row → ℂ) : ℂ :=
  (E.lifts.leviIndex : ℂ) * ∑ q : E.lifts.inducedElliptic,
    (E.lifts.ambientIndex q : ℂ)⁻¹ * E.tower.stable f (E.entry q)

private def atNodes (P : LiftCoset (DualTorus D)) (n : P.Lift → Node S)
    (h : P.fixedM.relIndex ((originalSystem D ρ).center S) ≠ 0) :
    EndoscopicLifts (DualTorus D) where
  toLiftCoset := P
  G := P.fixedG
  M := P.fixedM
  G_le_M := P.fixed_le
  fixedG_le := le_rfl
  fixedM_le := le_rfl
  M' := (originalSystem D ρ).center S
  levi_elliptic := h
  induced q := (originalSystem D ρ).center (n q).val

private theorem expansion_eq (E : RootInduction ρ σ S M)
    (P : LiftCoset (DualTorus D)) (n : P.Lift → Node S)
    (h : P.fixedM.relIndex ((originalSystem D ρ).center S) ≠ 0)
    [ft : Fintype (atNodes P n h).inducedElliptic] (hp : P = E.parameters)
    (hn : ∀ q, (n q).val = {i | (P.s * q.property.choose.val) (ofAdd (D.datum.coroot i)) = 1})
    (J : Node S → ℂ) :
    (atNodes P n h).expand (fun q => (rootTower ρ S).stable J (n q.val)) =
      E.expansion (fun i => J i.val) := by
  subst P
  have eq : n = E.node := funext fun q => Subtype.ext (hn q)
  subst n
  have eft : ft = E.fintype := Subsingleton.elim _ _
  subst ft
  change E.lifts.expand (fun q => (rootTower ρ S).stable J (E.node q.val)) = _
  unfold EndoscopicLifts.expand expansion
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hs : E.tower.stable (fun i => J i.val) (E.entry q) =
      (rootTower ρ S).stable J (E.node q.val) :=
    (rootTower ρ S).stable_below E.starts J (E.entry q)
  rw [hs, EndoscopicLifts.coefficient, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, div_eq_mul_inv, mul_assoc]

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : LeviSpaces ι V} {C : E.Cuts ι} {Place : Type*}

namespace Cuts.Centers
variable (H : C.Centers G)

theorem parameters_top : H.coset.parameters ⊤ = E.parameters := by
  change LiftCoset.mk E.κ (C.Z ⊤) ((originalSystem D σ).center M) (C.below ⊤) = _
  simp [parameters, Z, C.full]

/-- Identify the ambient value with the sum over the original inducing coset. -/
theorem endoscopic_top (J : Set Place → Node S → ℂ) (W : Set Place) :
    H.coset.endoscopic J W ⊤ = E.expansion (fun i => J W i.val) := by
  refine @expansion_eq _ _ _ _ _ _ _ E (H.coset.parameters ⊤) (H.coset.node ⊤)
    E.elliptic (H.coset.fintypeLifts ⊤) H.parameters_top ?_ (J W)
  intro q
  change {i | i ∈ C.roots ⊤ ∧ H.coset.rep ⊤ q (ofAdd (D.datum.coroot i)) = 1} =
    {i | H.coset.rep ⊤ q (ofAdd (D.datum.coroot i)) = 1}
  simp only [C.full, Set.mem_univ, true_and]

end Cuts.Centers

namespace LocalData
open _root_.AlgebraicGeometry GroupScheme

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {e : V ≃ₗ[ℝ] RealCocharacters D} {A : InducedDiagram E}
  (L : E.LocalData A π e) (b : RegularParameter π ρ S)

/-- Remove the second block, then identify the first with the local integrals.
Only the reachable induced rows of the kept block need to match the local model. -/
theorem equation_of_peeling [Fintype ι] (H : C.Centers G) (P : PlacePartition Place)
    (K : Set Place → ι → ℂ) (J : Set Place → Node S → ℂ)
    (hk : SplitsOn P G.d K) (hj : H.rows.Ordinary P J)
    (hw : ∀ i, K P.whole i = H.coset.endoscopic J P.whole i)
    (hr : ∀ i, K P.remove i = H.coset.endoscopic J P.remove i)
    (hn : K P.remove ⊥ ≠ 0)
    (ho : K P.keep ⊤ = L.U.family.value (E.image b) (L.character b))
    (hi : ∀ i : E.Row,
      J P.keep i.val = (L.Ui i).family.value ((A i).restrict.map b) (fun _ => 1)) :
    L.Equation b := by
  have h := H.coset.peel H.admitted P J hj K hk hw hr hn ⊤
  rw [ho, H.endoscopic_top, funext hi] at h
  exact h

end LocalData
end Langlands.Endoscopy.Weighted.RootInduction
