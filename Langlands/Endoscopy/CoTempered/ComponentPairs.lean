import Langlands.Endoscopy.CoTempered.ComponentFiltration
import Langlands.Representation.Filtration.SubsingletonProof
import Langlands.Representation.Jacquet.LocalizationExactnessProof
import Langlands.Representation.Jacquet.CoinvariantSubrepresentationRelationsProof
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Exchanged pairs of support spaces in a Jacquet filtration -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler
universe g v

section Algebra
variable {G : Type g} [Group G] {A : Rep.{v} ℂ G}
    {n : ℕ} (s : ObjectRepFiltration A n) (T : Module.End ℂ A)
    (hT : ∀ i x, x ∈ s.subrepresentation i → T x ∈ s.subrepresentation i)

/-- Construct the equivariant idempotent by projection onto one of two
complementary invariant spaces. -/
theorem Exchanged.of_compl (S U : Submodule ℂ A) (hc : IsCompl S U)
    (hS : ∀ g x, x ∈ S → A.ρ g x ∈ S) (hU : ∀ g x, x ∈ U → A.ρ g x ∈ U)
    (hsu : ∀ x, x ∈ S → T x ∈ U) (hus : ∀ x, x ∈ U → T x ∈ S) :
    Exchanged A T := by
  let e := S.subtype ∘ₗ S.projectionOnto U hc
  have he (x) (hx : x ∈ S) : e x = x := by
    simp only [e, LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hc hx,
      Submodule.subtype_apply]
  have hu (x) (hx : x ∈ U) : e x = 0 := by
    change (S.projectionOnto U hc x : A) = 0
    rw [Submodule.projectionOnto_apply_right hc ⟨_, hx⟩]
    rfl
  have h (x : A) : x ∈ S ⊔ U := hc.codisjoint.eq_top ▸ Submodule.mem_top
  refine ⟨e, ?_, fun x => he _ (S.projectionOnto U hc x).property, ?_⟩
  · intro g
    apply LinearMap.ext
    intro x
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h x)
    simp only [LinearMap.comp_apply, map_add, he a ha, he _ (hS g a ha), hu b hb,
      hu _ (hU g b hb), map_zero]
  · intro x
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h x)
    rw [map_add, map_add, hu _ (hsu a ha), he _ (hus b hb), map_add e,
      he a ha, hu b hb, add_zero, zero_add, add_sub_cancel_left]

/-- Image of a space in the grade, taking the intersection with its upper
step before passing to the quotient. -/
def supportImage (i : Fin n) (S : Submodule ℂ A) : Submodule ℂ (s.gradedRepresentation i) :=
  (S.comap (s.subrepresentation i.succ).toSubmodule.subtype).map
    (s.gradedProjection i).hom.toLinearMap

private theorem supportImage_stable (i : Fin n) (S : Submodule ℂ A)
    (hS : ∀ g x, x ∈ S → A.ρ g x ∈ S) (g : G) (x : s.gradedRepresentation i)
    (hx : x ∈ supportImage s i S) : (s.gradedRepresentation i).ρ g x ∈ supportImage s i S := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨(s.subrepresentation i.succ).toRepresentation g v, hS g _ hv,
    Representation.IntertwiningMap.isIntertwining _ _ (s.gradedProjection i).hom g v⟩

private theorem supportImage_swap (i : Fin n) (S U : Submodule ℂ A)
    (hsu : ∀ x, x ∈ S → T x ∈ U) (x : s.gradedRepresentation i) (hx : x ∈ supportImage s i S) :
    s.gradedEndomorphism T hT i x ∈ supportImage s i U := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨s.stepEndomorphism T hT i.succ v, hsu _ hv, rfl⟩

/-- An upper step that is the sum of two invariant spaces exchanged by the
operator, meeting in the lower step, yields an exchanged grade. -/
theorem Exchanged.of_step (i : Fin n) (S U : Submodule ℂ A)
    (hlo : S ⊓ U = (s.subrepresentation i.castSucc).toSubmodule)
    (hhi : S ⊔ U = (s.subrepresentation i.succ).toSubmodule)
    (hS : ∀ g x, x ∈ S → A.ρ g x ∈ S) (hU : ∀ g x, x ∈ U → A.ρ g x ∈ U)
    (hsu : ∀ x, x ∈ S → T x ∈ U) (hus : ∀ x, x ∈ U → T x ∈ S) :
    Exchanged (s.gradedRepresentation i) (s.gradedEndomorphism T hT i) := by
  apply Exchanged.of_compl _ (supportImage s i S) (supportImage s i U) _
    (supportImage_stable s i S hS) (supportImage_stable s i U hU)
    (supportImage_swap s T hT i S U hsu) (supportImage_swap s T hT i U S hus)
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
    have hab : (b - a).val ∈ s.subrepresentation i.castSucc := by
      apply (s.gradedProjection_eq_zero_iff i _).mp
      rw [map_sub]
      exact sub_eq_zero.mpr h
    apply (s.gradedProjection_eq_zero_iff i a).mpr
    change a.val ∈ (s.subrepresentation i.castSucc).toSubmodule
    rw [← hlo]
    refine ⟨ha, ?_⟩
    have hu : b.val - a.val ∈ U := (show (b - a).val ∈ S ⊓ U from hlo.symm ▸ hab).2
    exact sub_sub_cancel b.val a.val ▸ U.sub_mem hb hu
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    obtain ⟨v, rfl⟩ := s.gradedProjection_surjective i x
    obtain ⟨a, ha, b, hb, h⟩ := Submodule.mem_sup.mp (show v.val ∈ S ⊔ U from hhi.symm ▸ v.property)
    let a' : (s.subrepresentation i.succ).toSubmodule := ⟨a, hhi ▸ Submodule.mem_sup_left ha⟩
    let b' : (s.subrepresentation i.succ).toSubmodule := ⟨b, hhi ▸ Submodule.mem_sup_right hb⟩
    rw [show v = a' + b' from Subtype.ext h.symm, map_add]
    exact Submodule.add_mem_sup ⟨a', ha, rfl⟩ ⟨b', hb, rfl⟩

end Algebra

section Jacquet
open Jacquet.Localization
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsSmooth ρ) (U : Subgroup G) (hU : IsLimitOfCompactSubgroups U)

include hρ hU in
/-- The images of two invariant support spaces in the coinvariants intersect
in the image of their intersection. -/
theorem jacquet_map_inf (S T : Submodule ℂ V)
    (hS : ∀ u : U, ∀ x, x ∈ S → ρ u x ∈ S)
    (hT : ∀ u : U, ∀ x, x ∈ T → ρ u x ∈ T) :
    (S ⊓ T).map (mk ρ U 1) = S.map (mk ρ U 1) ⊓ T.map (mk ρ U 1) := by
  classical
  apply le_antisymm (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
  rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, h⟩⟩
  obtain ⟨K, hK, hrel⟩ := (mem_relations_iff_compact U hU 1 ρ (b - a)).mp
    ((mk_eq_iff ρ U 1 b a).mp h)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let τ := (ρ.comp U.subtype).comp K.subtype
  have hτ : IsSmooth τ := isSmooth_comp K.subtype continuous_subtype_val
    (isSmooth_comp U.subtype continuous_subtype_val hρ)
  let L : OpenSubgroup K := ⊤
  have hL : IsCompact (L : Set K) := isCompact_univ
  let e := Compact.averageMap τ hτ L hL
  have hker (v : V) : e v = 0 ↔
      v ∈ relations (ρ.comp U.subtype) K ((1 : U →* ℂˣ).comp K.subtype) := by
    rw [Compact.averageMap_eq_zero_iff τ hτ L hL v, MonoidHom.one_comp, relations_one]
    change v ∈ Jacquet.relations τ ⊤ ↔ v ∈ Representation.Coinvariants.ker τ
    rw [Jacquet.relations_top_eq_ker]
  have hm (W : Submodule ℂ V) (hW : ∀ u : U, ∀ x, x ∈ W → ρ u x ∈ W)
      (v) (hv : v ∈ W) : e v ∈ W := by
    let π := τ.comp L.toSubgroup.subtype
    have : Finite (Compact.orbit π v) := Compact.finite_orbit_of_smooth τ hτ L hL v
    let _ := Fintype.ofFinite (Compact.orbit π v)
    change Compact.orbitMean π v ∈ W
    rw [Compact.orbitMean_eq_finiteMean, Compact.finiteMean]
    apply W.smul_mem
    apply W.sum_mem
    intro x _
    obtain ⟨k, hk⟩ := x.property
    rw [← hk]
    exact hW k.val.val v hv
  have he : e b = e a := sub_eq_zero.mp (by rw [← map_sub]; exact (hker _).mpr hrel)
  refine ⟨e a, ⟨hm S hS a ha, he ▸ hm T hT b hb⟩, ?_⟩
  apply (mk_eq_iff ρ U 1 _ _).mpr
  apply relations_comp_subgroup_le ρ U 1 K
  apply (hker _).mp
  rw [map_sub]
  exact sub_eq_zero.mpr (Compact.averageMap_id τ hτ L hL _
    (Compact.averageMap_mem_fixedVectors τ hτ L hL a))

end Jacquet
end Langlands.Endoscopy.CoTempered.ComponentEuler
