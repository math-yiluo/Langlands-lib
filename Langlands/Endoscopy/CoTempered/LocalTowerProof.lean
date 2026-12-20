import Langlands.Endoscopy.CoTempered.LocalTower
import Langlands.Endoscopy.CoTempered.MaximalReductionProof
import Langlands.Endoscopy.CoTempered.LocalHalvingProof

/-! # From the maximal reflection tests to the local scalar relation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a k n m

/-- Transport a scalar equation without identifying the domains of the two inclusions. -/
private theorem scalar_iff_of_range {X Y F G : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
    (T : X ≃ₗ[ℂ] Y) (e : F →ₗ[ℂ] X) (f : G →ₗ[ℂ] Y)
    (hr : LinearMap.range (T.toLinearMap.comp e) = LinearMap.range f)
    (A : X → X) (B : Y → Y) (hop : ∀ x, T (A x) = B (T x))
    {c d : ℂ} (hc : c = d) :
    (∀ v, A (e v) = c • e v) ↔ ∀ w, B (f w) = d • f w := by
  subst d
  constructor
  · intro h w
    have hw : f w ∈ LinearMap.range (T.toLinearMap.comp e) := hr.symm ▸ LinearMap.mem_range_self f w
    obtain ⟨v, hv⟩ := hw
    change T (e v) = f w at hv
    rw [← hv, ← hop, h v, map_smul]
  · intro h v
    have hv : T (e v) ∈ LinearMap.range f := by
      rw [← hr]
      exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hv
    apply T.injective
    rw [hop, map_smul, ← hw, h w]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {R : D.Operators} {x : Key K} {p : B.Presentation x} {N : p.Counts} {S : R.Splitting p N}
    {E : Blocks.{u,v,w}} {U V : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    {P : Presentation.{u,v,w,i,g,r,o,k,n,m} U V t}

/-- Lift the residual component to a representative on the local packet table. -/
theorem TowerModel.restriction (C : TowerModel R p N S P) (h : R.Realizes p N) :
    P.Restriction := by
  intro j b
  obtain ⟨d, rfl⟩ := C.residual.symm.surjective b
  obtain ⟨s, rfl⟩ := (B.P p.residual).family.centralRelations.mkQ_surjective d
  rw [C.upper, C.restrict, C.lower, C.residual.apply_symm_apply, ← C.inducing]
  exact h.2 (C.occ j) s

set_option maxHeartbeats 1000000 in
/-- The occurrence comparison identifies both the scalar and the subspace on which it acts. -/
theorem TowerModel.acts_iff (C : TowerModel R p N S P) (j : P.data.Occ) (z : p.Word) :
    P.Acts j (C.word z) ↔ R.OnSummand p N S z (C.occ j) := by
  obtain ⟨T, hr, hop⟩ := C.models j
  let c := (B.packet p.residual).toSupport (C.occ j).1
  have hc : P.character j (P.s (C.word z)) = B.sign x (N.matchOcc (C.occ j)) (p.component z) := by
    rw [C.upper, C.component]
    rfl
  exact scalar_iff_of_range T.toLinearEquiv (P.embed j).toLinearMap
    ((S c).inc (C.occ j).2).toLinearMap hr (P.op (P.source j) (C.word z))
    (R.selfMap p z c) (hop z) hc

variable {H : MaximalTests R}
    (test : ∀ {y : Key K} (q : B.Presentation y) (M : q.Counts) (T : R.Splitting q M),
      q.t = 1 → R.Realizes q M → H q M T → ∀ j, R.OnSummand q M T q.flipAll j)

include test in
/-- In a maximal stage the sole reflection is the image of the full flip. -/
theorem SingleStage.scalarLIR {A : Presentation.{u,v,w,i,g,r,o,k,n,m} U V 1}
    (h : SingleStage R H A) : A.ScalarLIR := by
  obtain ⟨gen, ⟨res⟩, trivial, y, q, M, T, C, real, flip, tests⟩ := h
  refine Presentation.of_generators gen res (C.restriction real) ?_ ?_
  · intro j σ
    rw [trivial σ]
    exact A.acts_one j
  · intro j i
    rw [Subsingleton.elim i 0, ← flip]
    exact (C.acts_iff j q.flipAll).mpr (test q M T C.length real tests (C.occ j))

include test in
/-- The tests occur at exactly the stages used by the maximal reduction. -/
theorem Tower.Covered.maximalLIR {A : Tower P} (h : A.Covered R H) : A.MaximalLIR := by
  induction A with
  | empty => exact True.intro
  | single => exact SingleStage.scalarLIR test h
  | more _ _ O _ _ _ _ _ inner ih =>
    change SingleStage R H O ∧ inner.Covered R H at h
    exact ⟨h.1.scalarLIR test, ih h.2⟩

/-- Transport along the tower model, then pass from reflection tests to all intertwiners. -/
theorem localTower : LocalTowerStatement.{u,v,w,i,g,r,o,a,k,n,m} := by
  intro W _ _ K B D R
  constructor
  · intro x p N S E U V t P C
    exact ⟨C.restriction, C.acts_iff⟩
  · intro H test x free compatible towers p
    obtain ⟨N, real⟩ := compatible p
    obtain ⟨S⟩ := real.1
    obtain ⟨E, U, V, P, A, ⟨C⟩, gl, covered⟩ := towers p N real S
    have scalar := maximalReduction P A gl (covered.maximalLIR test)
    refine ⟨N, real, (acts_iff_onSummand R p N S free).mpr ?_⟩
    intro z j
    obtain ⟨i, rfl⟩ := C.occ.surjective j
    exact (C.acts_iff i z).mp (scalar i (C.word z))

end Langlands.Endoscopy.CoTempered
