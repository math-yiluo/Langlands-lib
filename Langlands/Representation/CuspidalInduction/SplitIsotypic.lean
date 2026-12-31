import Langlands.Representation.CuspidalInduction.SplitCharacter
import Langlands.Representation.CuspidalInduction.Copies
import Langlands.Representation.CuspidalInduction.Occurrence

/-! A.4, p. 42. The fixed space for the split subgroup is exactly
the sum of all copies of the genuine character for the full preimage. -/
noncomputable section
namespace CuspidalInduction.Cover
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
variable {G E T V : Type*} [Group G] [Group E] [AddCommGroup V] [Module κ V]
    {π : Representation κ E V}

theorem character_copies {B : Subgroup E} (ρ : B →* κˣ) (v : V)
    (ev : ∀ e : B, π e.val v = (ρ e : κ) • v) :
    v ∈ copies π (characterRepresentation ρ) := by
  let f : (characterRepresentation ρ).IntertwiningMap (π.comp B.subtype) := {
    toLinearMap := LinearMap.toSpanSingleton κ V v
    isIntertwining' := fun e => by
      apply LinearMap.ext
      intro c
      change ((ρ e : κ)*c) • v = π e.val (c • v)
      rw [map_smul,ev,mul_comm,mul_smul] }
  exact (le_iSup (fun i : (characterRepresentation ρ).IntertwiningMap (π.comp B.subtype) =>
    i.toLinearMap.range) f) (show v ∈ f.toLinearMap.range from ⟨1,one_smul κ v⟩)

namespace SectionAt
variable [TopologicalSpace G] [TopologicalSpace E] {q : E →* G} {K : T → Subgroup G}
    (j : SectionAt q K) (ext : Extension q) {χ : q.ker →* κˣ}

theorem weight_fixed (gen : Genuine χ π) (x : T) (v : V) :
    v ∈ fixedVectors π (j.lift x).range ↔
      ∀ e : (K x).comap q, π e.val v = (j.weight ext χ x e : κ) • v := by
  constructor
  · intro fix e
    let a := down q (K x) e
    have h : π (j.lift x a) v = v := fix ⟨_,a,rfl⟩
    calc
      _ = π ((j.coordinate x e).val * j.lift x a) v := by unfold a; rw [j.recover]
      _ = _ := by rw [map_mul,Module.End.mul_apply,h,gen.2];rfl
  intro ev
  rintro ⟨_,a,rfl⟩
  let e : (K x).comap q := ⟨j.lift x a,by
    rw [Subgroup.mem_comap,j.proj]
    exact a.property⟩
  change π e.val v = v
  rw [ev e,j.weight_one ext χ e (j.image_lift a),Units.val_one,one_smul]

theorem weight_copies (gen : Genuine χ π) (x : T) :
    copies π (characterRepresentation (j.weight ext χ x)) =
      fixedVectors π (j.lift x).range := by
  refine le_antisymm (iSup_le fun f => ?_) ?_
  · rintro _ ⟨c,rfl⟩
    rw [j.weight_fixed ext gen]
    intro e
    change π.comp ((K x).comap q).subtype e (f c) = _ • f c
    rw [← f.isIntertwining _ _ e]
    exact map_smul f (j.weight ext χ x e : κ) c
  intro v hv
  exact character_copies _ v ((j.weight_fixed ext gen x v).mp hv)

theorem appears_copies (gen : Genuine χ π) :
    Appears j π ↔ ∃ x, copies π (characterRepresentation (j.weight ext χ x)) ≠ ⊥ := by
  rw [Appears.occurs]
  apply exists_congr
  intro x
  rw [j.weight_copies ext gen]
  exact ⟨fun ⟨v,ne,h⟩ e => ne ((Submodule.mem_bot κ).mp (e ▸ h)),fun h => by
    obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact ⟨v,ne,hv⟩⟩

end SectionAt
end CuspidalInduction.Cover
