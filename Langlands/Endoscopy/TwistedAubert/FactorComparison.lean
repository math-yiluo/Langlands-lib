import Langlands.Endoscopy.TwistedAubert.GeometricTrace
import Langlands.Representation.Filtration.SubsingletonProof

/-! # Comparing twisted factors by linear relations on representatives -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.StableSeries
universe u v
variable {G : Type u} [Group G] {R S : Rep.{v} ℂ G}
    {T : Module.End ℂ R} {U : Module.End ℂ S}
    (F : StableSeries R T) (H : StableSeries S U)
    (i : Fin F.length) (j : Fin H.length)

/-- A linear relation projecting onto the two upper steps, with simultaneous
vanishing in the two successive quotients. -/
structure GradeRelation where
  graph : Submodule ℂ (R × S)
  left : ∀ x, x ∈ F.series.subrepresentation i.succ ↔ ∃ y, (x,y) ∈ graph
  right : ∀ y, y ∈ H.series.subrepresentation j.succ ↔ ∃ x, (x,y) ∈ graph
  lower : ∀ x y, (x,y) ∈ graph →
    (x ∈ F.series.subrepresentation i.castSucc ↔ y ∈ H.series.subrepresentation j.castSucc)
  action : ∀ g x y, (x,y) ∈ graph → (R.ρ g x,S.ρ g y) ∈ graph
  stable : ∀ x y, (x,y) ∈ graph → (T x,U y) ∈ graph

namespace GradeRelation
variable {F H i j} (L : F.GradeRelation H i j)

def fst : L.graph →ₗ[ℂ] F.piece i :=
  (F.series.gradedProjection i).hom.toLinearMap.comp
    (((LinearMap.fst ℂ R S).comp L.graph.subtype).codRestrict
      (F.series.subrepresentation i.succ).toSubmodule
        (fun z => (L.left _).mpr ⟨z.val.2,z.property⟩))

def snd : L.graph →ₗ[ℂ] H.piece j :=
  (H.series.gradedProjection j).hom.toLinearMap.comp
    (((LinearMap.snd ℂ R S).comp L.graph.subtype).codRestrict
      (H.series.subrepresentation j.succ).toSubmodule
        (fun z => (L.right _).mpr ⟨z.val.1,z.property⟩))

theorem fst_onto : Function.Surjective L.fst := by
  intro x
  obtain ⟨v,rfl⟩ := F.series.gradedProjection_surjective i x
  obtain ⟨w,hw⟩ := (L.left _).mp v.property
  exact ⟨⟨(v,w),hw⟩,rfl⟩

theorem snd_onto : Function.Surjective L.snd := by
  intro y
  obtain ⟨w,rfl⟩ := H.series.gradedProjection_surjective j y
  obtain ⟨v,hv⟩ := (L.right _).mp w.property
  exact ⟨⟨(v,w),hv⟩,rfl⟩

theorem vanishing (z : L.graph) : L.fst z = 0 ↔ L.snd z = 0 := by
  have h₁ := (L.left _).mpr ⟨z.val.2,z.property⟩
  have h₂ := (L.right _).mpr ⟨z.val.1,z.property⟩
  exact (F.series.gradedProjection_eq_zero_iff i ⟨z.val.1,h₁⟩).trans
    ((L.lower _ _ z.property).trans (H.series.gradedProjection_eq_zero_iff j ⟨z.val.2,h₂⟩).symm)

def descend : F.piece i →ₗ[ℂ] H.piece j :=
  L.fst.liftOfSurjective L.fst_onto ⟨L.snd,fun z hz => (L.vanishing z).mp hz⟩

theorem descend_apply (z : L.graph) : L.descend (L.fst z) = L.snd z :=
  LinearMap.equivOfSurjective_apply (f := L.fst) (g := L.snd) (m := z) L.fst_onto
    (fun x hx => (L.vanishing x).mp hx)

theorem bijective : Function.Bijective L.descend := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := L.fst_onto x
    rw [L.descend_apply] at hx
    exact (L.vanishing z).mpr hx
  · intro y
    obtain ⟨z,rfl⟩ := L.snd_onto y
    exact ⟨_,L.descend_apply z⟩

def equiv : (F.piece i).ρ.Equiv (H.piece j).ρ :=
  Representation.Equiv.mk (LinearEquiv.ofBijective L.descend L.bijective) fun g => by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := L.fst_onto x
    let v : L.graph := ⟨(R.ρ g z.val.1,S.ρ g z.val.2), L.action _ _ _ z.property⟩
    change L.descend (L.fst v) = (H.piece j).ρ g (L.descend (L.fst z))
    rw [L.descend_apply,L.descend_apply]
    rfl

theorem compatible : L.equiv.toLinearEquiv.conj (F.op i) = H.op j := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := L.equiv.toLinearEquiv.surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  obtain ⟨z,rfl⟩ := L.fst_onto x
  let v : L.graph := ⟨(T z.val.1,U z.val.2), L.stable _ _ z.property⟩
  change L.descend (L.fst v) = H.op j (L.descend (L.fst z))
  rw [L.descend_apply,L.descend_apply]
  rfl

end GradeRelation

/-- Comparisons may use different orders on the two series. -/
theorem common_of_relations (e : Fin F.length ≃ Fin H.length)
    (L : ∀ i, F.GradeRelation H i (e i)) : CommonFactors R T S U :=
  ⟨F,H,⟨⟨e,fun i => (L i).equiv,fun i => (L i).compatible⟩⟩⟩

end Langlands.Endoscopy.TwistedAubert.StableSeries
