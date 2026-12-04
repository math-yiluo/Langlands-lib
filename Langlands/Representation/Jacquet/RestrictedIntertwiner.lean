import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Category.FiniteIndexSemisimplicity
import Langlands.Representation.Jacquet.Coinvariants

/-! # Nonvanishing of coinvariants of a restricted intertwiner -/

noncomputable section

namespace Langlands.Jacquet

open Representation
open scoped MonoidAlgebra

universe uk uG uV uW

variable {k : Type uk} [Field k] {G : Type uG} [Group G] {V : Type uV} {W : Type uW}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V}
  {H U : Subgroup G} (hUH : U ≤ H)

/-- Take the actual coinvariant map of an intertwiner defined on a subgroup
containing the radical. -/
def restrictedCoinvariantMap {σ : Representation k H W}
    (f : IntertwiningMap (ρ.comp H.subtype) σ) :
    Coinvariants ρ U →ₗ[k] Representation.Coinvariants (σ.comp (Subgroup.inclusion hUH)) :=
  Representation.Coinvariants.map _ _
    ⟨f.toLinearMap, fun u => f.isIntertwining' (Subgroup.inclusion hUH u)⟩

/-- A nonzero restricted intertwiner out of an irreducible representation has
a nonzero map on radical coinvariants if the target is semisimple, the source
coinvariants are nonzero, and the radical normalizer contains representatives
of all cosets of the finite-index normal subgroup. -/
theorem restrictedCoinvariantMap_ne_zero_of_isIrreducible [H.Normal] [H.FiniteIndex]
    (hρ : ρ.IsIrreducible) {σ : Representation k H W} (hσ : σ.IsSemisimpleRepresentation)
    (hcoset : ∀ g : G, ∃ (n : Subgroup.normalizer U) (h : H), g = n.val * h.val)
    [Nontrivial (Coinvariants ρ U)]
    (f : IntertwiningMap (ρ.comp H.subtype) σ) (hf : f ≠ 0) :
    restrictedCoinvariantMap hUH f ≠ 0 := by
  let R : Representation k H V := ρ.comp H.subtype
  let : R.IsSemisimpleRepresentation := FiniteIndexRestriction.isSemisimpleRepresentation_comp ρ H hρ
  let : IsSemisimpleModule (MonoidAlgebra k H) σ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp hσ
  obtain ⟨S, hKS⟩ := exists_isCompl f.ker
  let i : IntertwiningMap S.toRepresentation R := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  let j := f.comp i
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    exact Submodule.disjoint_def.mp
      (FiniteIndexSemisimplicity.isCompl_toSubmodule hKS).disjoint x.val hx x.property
  let jM := IntertwiningMap.equivLinearMapAsModule _ _ j
  obtain ⟨pM, hpM⟩ := IsSemisimpleModule.extension_property jM hj
    (LinearMap.id : S.toRepresentation.asModule →ₗ[MonoidAlgebra k H] _)
  let p := (IntertwiningMap.equivLinearMapAsModule σ S.toRepresentation).symm pM
  have hp (x : S.toSubmodule) : p (j x) = x :=
    LinearMap.congr_fun hpM x
  intro hzero
  let SU : Representation k U S.toSubmodule := S.toRepresentation.comp (Subgroup.inclusion hUH)
  let σU : Representation k U W := σ.comp (Subgroup.inclusion hUH)
  let pU : IntertwiningMap σU SU :=
    ⟨p.toLinearMap, fun u => p.isIntertwining' (Subgroup.inclusion hUH u)⟩
  have hmkS (x : S.toSubmodule) : Representation.Coinvariants.mk SU x = 0 := by
    have h := congrArg (fun q : Coinvariants ρ U →ₗ[k] Representation.Coinvariants σU =>
      q (mk ρ U x.val)) hzero
    change Representation.Coinvariants.mk σU (j x) = 0 at h
    have h' := congrArg (Representation.Coinvariants.map σU SU pU) h
    change Representation.Coinvariants.mk SU (p (j x)) =
      Representation.Coinvariants.map σU SU pU 0 at h'
    rwa [hp, map_zero] at h'
  have hmem (x : S.toSubmodule) : x.val ∈ relations ρ U := by
    apply (mk_eq_zero ρ U x.val).mp
    let iU : IntertwiningMap SU (ρ.comp U.subtype) :=
      ⟨i.toLinearMap, fun u => i.isIntertwining' (Subgroup.inclusion hUH u)⟩
    have h' := congrArg (Representation.Coinvariants.map SU (ρ.comp U.subtype) iU) (hmkS x)
    exact h'.trans (map_zero _)
  obtain ⟨v, hv⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    apply hf
    ext x
    exact h x
  have htop : v ∈ f.ker.toSubmodule ⊔ S.toSubmodule :=
    (FiniteIndexSemisimplicity.isCompl_toSubmodule hKS).codisjoint.eq_top ▸ Submodule.mem_top
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp htop
  have hy₀ : y ≠ 0 := by
    rintro rfl
    exact hv (by rw [add_zero]; exact hx)
  have hspan : Submodule.span k (Set.range fun g => ρ g y) ≤ relations ρ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    obtain ⟨n, h, rfl⟩ := hcoset g
    change ρ (n.val * h.val) y ∈ relations ρ U
    rw [map_mul, Module.End.mul_apply]
    exact relations_stable ρ U (Subgroup.normalizer U) le_rfl n
      (hmem ⟨ρ h y, S.apply_mem_toSubmodule h hy⟩)
  rw [FiniteIndexRestriction.span_orbit_eq_top ρ hρ hy₀] at hspan
  obtain ⟨z, hz⟩ := exists_ne (0 : Coinvariants ρ U)
  obtain ⟨w, rfl⟩ := mk_surjective ρ U z
  exact hz ((mk_eq_zero ρ U w).mpr (hspan Submodule.mem_top))

end Langlands.Jacquet
