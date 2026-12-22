import Langlands.Endoscopy.Weighted.InducedCutEquiv

/-! # Restriction and ordinary splitting on admitted subsystems -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection

universe a b c
variable {D : BasedDatum.{a,b,c}} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {R : Node S} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}

namespace RootInduction.Cuts
variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι] (C : E.Cuts ι)

/-- An elliptic cut below the ambient Levi of an admitted node is admitted there.
A proper parameter can become the identity after projection. -/
theorem admits_cut {A L : ι} (hal : A ≤ L) (hr : C.Admits L R) (hp : (C.face A).Present R) :
    C.Admits A ((C.face A).cut R) := by
  induction hr with
  | @initial R hi =>
    obtain ⟨_, z, hz⟩ := hi
    apply StableTower.Reachable.initial
    refine ⟨hp, z, ?_⟩
    change R.val ∩ C.roots A = _
    rw [hz]
    exact Set.ext fun i => ⟨fun hi => ⟨hi.2, hi.1.2⟩,
      fun hi => ⟨⟨C.mono hal hi.1, hi.2⟩, hi.1⟩⟩
  | @step R _ q ih =>
    let D' := originalSystem D ρ
    let B := C.face A
    let t := (B.projects R).project q.val.val
    obtain ⟨hp', ht⟩ := (B.present_child R q.val.val).mp hp
    specialize ih hp'
    refine (congrArg (C.Admits A) (B.cut_child R q.val.val)).mpr ?_
    by_cases h : t = (D'.parameters (B.cut R)).base
    · have hh := (congrArg (D'.child (B.cut R)) h).trans
        ((parameterTower.{a,c,0}.1 D' S).2 (B.cut R)).1
      exact (congrArg (C.Admits A) hh).mpr ih
    · exact ih.step ⟨⟨t, ht⟩, h⟩

end RootInduction.Cuts

namespace InvariantCut
variable (h : InvariantCut σ M) (he : InvariantFrame σ e)

include he in
theorem admits_unique {L A : h.Interval} (hr : (h.cuts E).Admits L R)
    (hr' : (h.cuts E).Admits A R) : L = A := by
  apply (h.spaces e).injective
  have heq {B : h.Interval} (hB : (h.cuts E).Admits B R) :
      (h.spaces e).flat B = fixedFlat e ρ R.val :=
    (he.center_index_iff (he.twist E) (M := B.roots) (S := R.val)
      ((h.cuts E).le_center hB)).mp ((h.cuts E).elliptic hB)
  exact (heq hr).trans (heq hr').symm

end InvariantCut

namespace InducedDatum
variable (F : InducedDatum ρ R) (h : InvariantCut σ M) {k : InvariantCut F.η F.T}
  (E : RootInduction ρ σ S M) (he : InvariantFrame σ e)

/-- A Levi of the induced group, indexed by its roots in the common torus. -/
def nodeAt (A : k.Interval) : Node S :=
  ⟨F.pushRoots A.roots, F.push_base.symm.subset.trans (Set.image_mono A.contains)⟩

@[simp] theorem nodeAt_top (k : InvariantCut F.η F.T) : F.nodeAt (⊤ : k.Interval) = R := by
  apply Subtype.ext
  have hh := F.push_pull Set.univ
  rw [Set.inter_univ] at hh
  exact hh

include he in
theorem cut_liftCut (A : k.Interval) :
    ((h.cuts E).face (F.liftCut h A)).cut R = F.nodeAt A := by
  apply Subtype.ext
  change R.val ∩ (F.liftCut h A).roots = F.pushRoots A.roots
  rw [← F.push_pull, F.pull_liftCut h E he]

include he in
theorem nodeAt_admits {L : h.Interval} (hr : (h.cuts E).Admits L R) (A : k.Interval) :
    (h.cuts E).Admits (F.liftCut h A) (F.nodeAt A) := by
  rw [← F.cut_liftCut h E he A]
  refine (h.cuts E).admits_cut ?_ hr (F.present_liftCut h E he A)
  rw [← F.liftCut_top h E he hr k, F.liftCut_le_iff h E he]
  exact le_top

include he in
private theorem sum_present (k : InvariantCut F.η F.T) (f : k.Interval → ℂ) (g : h.Interval → ℂ)
    (hz : ∀ A, ¬ ((h.cuts E).face A).Present R → g A = 0)
    (hf : ∀ A, f A = g (F.liftCut h A)) : ∑ A, f A = ∑ B, g B := by
  let φ := F.cutEquiv h k E he
  refine Fintype.sum_of_injective (fun A => (φ A).val)
    (Subtype.val_injective.comp φ.injective) f g ?_ hf
  intro B hB
  apply hz B
  exact fun hp => hB ⟨φ.symm ⟨B, hp⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨B, hp⟩)⟩

include he in
/-- Rewrite the entire sum over the induced Levi interval on the original interval,
using the prescribed zero extension outside the elliptic cuts. -/
theorem splitting_sum {L : h.Interval} (hr : (h.cuts E).Admits L R) (k : InvariantCut F.η F.T)
    (f g : Node S → ℂ) :
    (∑ A, ∑ B, ((k.spaces (F.frame e)).d ⊤ A B : ℂ) * f (F.nodeAt A) * g (F.nodeAt B)) =
      ∑ A, ∑ B, ((h.spaces e).d L A B : ℂ) *
        ((h.cuts E).face A).value f R * ((h.cuts E).face B).value g R := by
  refine F.sum_present h E he k _ _ ?_ fun A => F.sum_present h E he k _ _ ?_ ?_
  · intro A ha
    simp [LeviFace.value, ha]
  · intro B hb
    simp [LeviFace.value, hb]
  · intro B
    simp only [F.d_liftCut h E he hr, LeviFace.value, ite_eq_left (F.present_liftCut h E he _),
      F.cut_liftCut h E he]

end InducedDatum
end Langlands.Endoscopy.Weighted
