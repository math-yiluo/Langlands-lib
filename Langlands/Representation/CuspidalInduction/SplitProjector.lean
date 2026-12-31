import Langlands.Representation.CuspidalInduction.SplitIsotypic
import Langlands.Representation.Compact.SmoothMaschke
import Langlands.Representation.Compact.NormalizedAverageLaws
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! Equality of the initial averaging operator and the full preimage projector.
Naturality on semisimple modules gives the comparison even for zero stalks. -/
noncomputable section
namespace CuspidalInduction
open Langlands Langlands.Compact Langlands.Compact.SmoothMaschke
open scoped MonoidAlgebra
variable {κ P V W : Type*} [Field κ] [Group P]
    [AddCommGroup V] [Module κ V] [AddCommGroup W] [Module κ W]

theorem eq_projector (ρ : Representation κ P V)
    [IsSemisimpleModule κ[P] ρ.asModule] (σ : Representation κ P W) [σ.IsIrreducible]
    (f : ρ.IntertwiningMap ρ) (idem : ∀ v, f (f v) = f v)
    (ran : LinearMap.range f.toLinearMap = (isotypic σ ρ).toSubmodule) :
    f = projector σ ρ := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have hv : f v ∈ isotypic σ ρ := by
    change f v ∈ (isotypic σ ρ).toSubmodule
    rw [← ran]
    exact ⟨v,rfl⟩
  have hm : projector σ ρ v ∈ LinearMap.range f.toLinearMap := by
    rw [ran, ← range_projector]
    exact ⟨v,rfl⟩
  have hf : f (projector σ ρ v) = projector σ ρ v := by
    obtain ⟨w,hw⟩ := hm
    rw [← hw]
    exact idem w
  exact (projector_of_mem σ ρ hv).symm.trans ((projector_natural σ f v).symm.trans hf)

namespace Cover.SectionAt
open Langlands.Cohomology
variable {G E T : Type*} [Group G] [Group E] [TopologicalSpace G] [TopologicalSpace E]
    {q : E →* G} {K : T → Subgroup G} (j : SectionAt q K)
    {χ : q.ker →* κˣ} {π : Representation κ E V}

theorem normalizes (x : T) (e : (K x).comap q) :
    e.val ∈ Subgroup.normalizer ((j.lift x).range : Set E) := by
  have move (u : (K x).comap q) (a : K x) :
      u.val * j.lift x a * u.val⁻¹ ∈ (j.lift x).range :=
    ⟨down q (K x) u * a * (down q (K x) u)⁻¹,j.equiv u.val x x a _ rfl⟩
  intro h
  constructor
  · rintro ⟨a,rfl⟩
    exact move e a
  · rintro ⟨a,ha⟩
    have hh := move e⁻¹ a
    rw [ha,Subgroup.coe_inv,inv_inv,mul_assoc e.val h,inv_mul_cancel_left,inv_mul_cancel_right] at hh
    exact hh

variable [IsTopologicalGroup E]
include j in
theorem preimage_compact (ext : Extension q) (x : T) [CompactSpace (K x)] :
    IsCompact ((K x).comap q : Set E) := by
  let _ : Finite q.ker := ext.finite
  let f : q.ker × K x → E := fun t => t.1.val * j.lift x t.2
  have cf : Continuous f := (continuous_subtype_val.comp continuous_fst).mul
    ((j.cont x).comp continuous_snd)
  have e : Set.range f = ((K x).comap q : Set E) := by
    ext a
    constructor
    · rintro ⟨⟨z,b⟩,rfl⟩
      change q (z.val * j.lift x b) ∈ K x
      rw [map_mul,MonoidHom.mem_ker.mp z.property,j.proj,one_mul]
      exact b.property
    · intro ha
      exact ⟨(j.coordinate x ⟨a,ha⟩,down q (K x) ⟨a,ha⟩),j.recover x ⟨a,ha⟩⟩
  exact e ▸ isCompact_range cf

variable [IsTopologicalGroup G] [T2Space G] {p : ℕ}

def fullProjector (ext : Extension q) (sm : IsSmooth π) (gen : Genuine χ π)
    (x : T) (pro : IsProPSubgroup p (K x)) (hp : (p : κ) ≠ 0) : Module.End κ V :=
  letI := pro.compactSpace
  letI : CompactSpace ((K x).comap q) := isCompact_iff_compactSpace.mp (j.preimage_compact ext x)
  letI := isSemisimpleModule (preimage_proOrder ext pro hp gen.1) (π.comp ((K x).comap q).subtype)
    (isSmooth_comp _ continuous_subtype_val sm)
  letI := j.weight_irred ext χ x
  (projector (characterRepresentation (j.weight ext χ x)) (π.comp ((K x).comap q).subtype)).toLinearMap

theorem average_eq_full (ext : Extension q) (sm : IsSmooth π) (gen : Genuine χ π)
    (x : T) (pro : IsProPSubgroup p (K x)) (hp : (p : κ) ≠ 0) :
    letI := pro.compactSpace
    normalizedAverage π sm (j.lift x).range (isCompact_range (j.cont x))
      (section_proOrder pro hp (j.lift x) (j.cont x)) = j.fullProjector ext sm gen x pro hp := by
  let _ := pro.compactSpace
  let _ : CompactSpace ((K x).comap q) := isCompact_iff_compactSpace.mp (j.preimage_compact ext x)
  let ρ : Representation κ ((K x).comap q) V := π.comp ((K x).comap q).subtype
  let _ := isSemisimpleModule (preimage_proOrder ext pro hp gen.1) ρ
    (isSmooth_comp _ continuous_subtype_val sm)
  let _ := j.weight_irred ext χ x
  let cp : IsCompact ((j.lift x).range : Set E) := isCompact_range (j.cont x)
  let un := section_proOrder pro hp (j.lift x) (j.cont x)
  let f : ρ.IntertwiningMap ρ :=
    { toLinearMap := normalizedAverage π sm (j.lift x).range cp un
      isIntertwining' := fun e => LinearMap.ext fun v =>
        (normalizedAverage_normalizer π sm _ cp un (j.normalizes x e) v).symm }
  have ran : LinearMap.range f.toLinearMap =
      (isotypic (characterRepresentation (j.weight ext χ x)) ρ).toSubmodule :=
    (normalizedAverage_range π sm _ cp un).trans
      ((j.weight_copies ext gen x).symm.trans (copies_eq_isotypic _))
  exact congrArg Representation.IntertwiningMap.toLinearMap
    (eq_projector ρ _ f (normalizedAverage_idempotent π sm _ cp un) ran)

end Cover.SectionAt
end CuspidalInduction
