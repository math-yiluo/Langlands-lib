import Langlands.Representation.CuspidalInduction.Statement

/-! Reconstruction from a family of separated translates, using the actual compact
induction map and keeping the carrier universe independent of the group universe. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Induction
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type v} [MulAction G X]
  {V : Type w} [AddCommGroup V] [Module κ V]
  {π : Representation κ G V}

omit [IsTopologicalGroup G] in
theorem smooth_subspace (h : IsSmooth π) {H : Subgroup G}
    (W : Subrepresentation (π.comp H.subtype)) :
    IsSmooth W.toRepresentation := by
  intro v
  obtain ⟨K,hK⟩ := h v.val
  refine ⟨K.comap H.subtype continuous_subtype_val, ?_⟩
  intro k
  exact Subtype.ext (hK ⟨k.val.val, k.property⟩)

theorem inducedInclusion_surjective (hπ : IsSmooth π) (hirr : π.IsIrreducible)
    {H : Subgroup G} (hH : IsOpen (H : Set G))
    (W : Subrepresentation (π.comp H.subtype)) (hw : W.toSubmodule ≠ ⊥) :
    Function.Surjective (inducedInclusion π H hH W) := by
  let _ : π.IsIrreducible := hirr
  refine (Representation.IsIrreducible.surjective_or_eq_zero
    (inducedInclusion π H hH W)).resolve_right ?_
  intro h
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  have e := cosetSum_comp_unitMap H hH π W.toRepresentation
    (smooth_subspace hπ W) (inclusion π H W) ⟨v,hv⟩
  change inducedInclusion π H hH W _ = v at e
  rw [h] at e
  exact hv0 e.symm

/-- A linear operator at each orbit point is enough. No sum over an infinite
orbit and no choice of a global direct-sum splitting are needed. -/
structure Separates (π : Representation κ G V) (x : X) (U : Submodule κ V)
    (P : X → Module.End κ V) : Prop where
  fixes : ∀ (g : G) (v : V), v ∈ U → P (g • x) (π g v) = π g v
  kills : ∀ (y : X) (g : G) (v : V), v ∈ U → g • x ≠ y → P y (π g v) = 0

variable {x : X} {P : X → Module.End κ V}
local notation "Hₓ" => MulAction.stabilizer G x

theorem recover_value (hH : IsOpen (Hₓ : Set G))
    (W : Subrepresentation (π.comp (Hₓ).subtype))
    (sep : Separates π x W.toSubmodule P)
    (f : CompactFunctions Hₓ W.toRepresentation) (g : G) :
    P (g⁻¹ • x) (inducedInclusion π Hₓ hH W f) =
      π g⁻¹ (eval Hₓ W.toRepresentation f.1 g).val := by
  classical
  unfold inducedInclusion
  rw [cosetSum_apply, map_finsum _ (hasFiniteSupport_cosetTerm Hₓ hH π
    W.toRepresentation (inclusion π Hₓ W) f)]
  rw [finsum_eq_single _ (quotientMap Hₓ g)]
  · rw [cosetTerm_quotientMap]
    exact sep.fixes _ _ (eval Hₓ W.toRepresentation f.1 g).property
  · intro q hq
    obtain ⟨k, rfl⟩ := Quotient.exists_rep q
    change P (g⁻¹ • x) (π k⁻¹ (eval Hₓ W.toRepresentation f.1 k).val) = 0
    refine sep.kills _ k⁻¹ _ (eval Hₓ W.toRepresentation f.1 k).property ?_
    intro he
    apply hq
    exact (quotientMap_eq_iff Hₓ k g).mpr (MulAction.mem_stabilizer_iff.mpr
      (by rw [mul_smul,he,smul_inv_smul]))

theorem inducedInclusion_bijective (hπ : IsSmooth π) (hirr : π.IsIrreducible)
    (hH : IsOpen (Hₓ : Set G))
    (W : Subrepresentation (π.comp (Hₓ).subtype)) (hw : W.toSubmodule ≠ ⊥)
    (sep : Separates π x W.toSubmodule P) :
    Function.Bijective (inducedInclusion π Hₓ hH W) := by
  refine ⟨?_, inducedInclusion_surjective hπ hirr hH W hw⟩
  intro f f' e
  apply compactFunctions_ext Hₓ W.toRepresentation
  intro g
  have he := (recover_value hH W sep f g).symm.trans
    ((congrArg (P (g⁻¹ • x)) e).trans (recover_value hH W sep f' g))
  apply Subtype.ext
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply] using congrArg (π g) he

end CuspidalInduction
