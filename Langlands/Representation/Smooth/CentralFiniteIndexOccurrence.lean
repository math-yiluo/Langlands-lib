import Langlands.Representation.Category.Subquotients
import Langlands.Representation.Compact.ProjectionProof
import Langlands.Representation.FiniteQuotientProjection
import Langlands.Representation.ScalarQuotientReduction
import Langlands.Representation.ScalarSubReduction
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-! # Irreducible subrepresentations and quotients for groups finite over their centre -/

noncomputable section

open CategoryTheory

namespace Langlands.CentralFiniteIndex

open Representation

universe uG uV uW

section Scalar

variable {G : Type uG} [Group G] {V : Type uV} {W : Type uW}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (χ : Subgroup.center G → ℂ)

/-- A linear map between two representations on which the centre acts through the same
scalars is equivariant for the centre. -/
def centralIntertwiningMap {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hρ : ∀ (z : Subgroup.center G) (v : V), ρ z v = χ z • v)
    (hσ : ∀ (z : Subgroup.center G) (w : W), σ z w = χ z • w) (f : V →ₗ[ℂ] W) :
    IntertwiningMap (ρ.comp (Subgroup.center G).subtype) (σ.comp (Subgroup.center G).subtype) :=
  f.intertwiningMap_of_isIntertwiningMap _ _ fun z v => by
    change f (ρ z v) = σ z (f v)
    rw [hρ, hσ, map_smul]

variable [Finite (G ⧸ Subgroup.center G)]

/-- If the centre has finite index and acts on two representations through the same scalars,
every surjective intertwiner has an intertwining section. -/
theorem exists_injective_of_surjective_of_central {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W}
    (hρ : ∀ (z : Subgroup.center G) (v : V), ρ z v = χ z • v)
    (hσ : ∀ (z : Subgroup.center G) (w : W), σ z w = χ z • w)
    (q : ρ.IntertwiningMap σ) (hq : Function.Surjective q) :
    ∃ f : σ.IntertwiningMap ρ, Function.Injective f := by
  classical
  let _ : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite _
  let _ : Invertible (Fintype.card (G ⧸ Subgroup.center G) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨s, hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  have hqs (w : W) : q (s w) = w := LinearMap.congr_fun hs w
  let f := FiniteQuotientAveraging.intertwinerAverage σ ρ (Subgroup.center G)
    (centralIntertwiningMap χ hσ hρ s)
  have key (w : W) : q (f w) = w := by
    rw [FiniteQuotientAveraging.intertwinerAverage_apply σ ρ _ _ Quotient.out
      (fun x => Quotient.out_eq x)]
    rw [map_smul, map_sum]
    have hterm (x : G ⧸ Subgroup.center G) :
        q (ρ x.out ((centralIntertwiningMap χ hσ hρ s) (σ x.out⁻¹ w))) = w := by
      rw [q.isIntertwining]
      change σ x.out (q (s (σ x.out⁻¹ w))) = w
      rw [hqs]
      exact Representation.self_inv_apply σ x.out w
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, invOf_mul_self, one_smul]
  exact ⟨f, fun w₁ w₂ h => by rw [← key w₁, ← key w₂, h]⟩

/-- If the centre has finite index and acts on `ρ` through scalars, every surjection from a
subrepresentation of `ρ` extends to a surjection from `ρ`. -/
theorem exists_surjective_of_central {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hρ : ∀ (z : Subgroup.center G) (v : V), ρ z v = χ z • v)
    (S : Subrepresentation ρ) (q : S.toRepresentation.IntertwiningMap σ)
    (hq : Function.Surjective q) :
    ∃ q' : ρ.IntertwiningMap σ, Function.Surjective q' := by
  classical
  let _ : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite _
  let _ : Invertible (Fintype.card (G ⧸ Subgroup.center G) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨p, hp⟩ := S.toSubmodule.subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hS (z : Subgroup.center G) (v : S.toSubmodule) :
      S.toRepresentation z v = χ z • v := Subtype.ext (hρ z v)
  let i : S.toRepresentation.IntertwiningMap ρ :=
    S.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl
  let p' := FiniteQuotientAveraging.intertwinerAverage ρ S.toRepresentation
    (Subgroup.center G) (centralIntertwiningMap χ hρ hS p)
  have hleft : Function.LeftInverse p' i :=
    FiniteQuotientAveraging.intertwinerAverage_leftInverse ρ S.toRepresentation
      (Subgroup.center G) (centralIntertwiningMap χ hρ hS p) i (fun v => LinearMap.congr_fun hp v)
  refine ⟨q.comp p', fun w => ?_⟩
  obtain ⟨v, rfl⟩ := hq w
  exact ⟨i v, by rw [IntertwiningMap.comp_apply, hleft v]⟩

end Scalar

section FiniteDimensional

variable {G : Type uG} [Group G] {V : Type uV} {W : Type uW}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Finite (G ⧸ Subgroup.center G)] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (hσi : σ.IsIrreducible)
  (χ : Subgroup.center G → ℂ) (hσ : ∀ (z : Subgroup.center G) (w : W), σ z w = χ z • w)

omit [Finite (G ⧸ Subgroup.center G)] in
/-- A finite-dimensional representation has finite length over the group algebra. -/
theorem isFiniteLength_of_finiteDimensional :
    IsFiniteLength (MonoidAlgebra ℂ G) ρ.asModule :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower ℂ inferInstance, isArtinian_of_tower ℂ inferInstance⟩

include hσi hσ

/-- An irreducible quotient of a finite-dimensional representation of a group finite over its
centre, with central scalars, is also a subrepresentation. -/
theorem exists_injective_of_surjective (q : ρ.IntertwiningMap σ) (hq : Function.Surjective q) :
    ∃ f : σ.IntertwiningMap ρ, Function.Injective f :=
  exists_injective_of_scalarCentralSubs ρ σ χ (isFiniteLength_of_finiteDimensional ρ) hσi hσ
    (fun _ _ _ hτ ⟨q', hq'⟩ => exists_injective_of_surjective_of_central χ hτ hσ q' hq')
    ⟨q, hq⟩

/-- An irreducible subrepresentation of a finite-dimensional representation of a group finite
over its centre, with central scalars, is also a quotient. -/
theorem exists_surjective_of_injective (f : σ.IntertwiningMap ρ) (hf : Function.Injective f) :
    ∃ q : ρ.IntertwiningMap σ, Function.Surjective q := by
  let e := LinearEquiv.ofInjective f.toLinearMap hf
  have he (w : W) : ((e w : LinearMap.range f.toLinearMap) : V) = f w := rfl
  let q : f.range.toRepresentation.IntertwiningMap σ :=
    e.symm.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun g x => by
      apply e.injective
      apply Subtype.ext
      rw [LinearEquiv.coe_coe, e.apply_symm_apply, he, f.isIntertwining]
      change ρ g x.val = ρ g (((e (e.symm x)) : LinearMap.range f.toLinearMap) : V)
      rw [e.apply_symm_apply]
  exact ⟨_, (quotientOfScalarCentralQuotients ρ σ χ (isFiniteLength_of_finiteDimensional ρ) hσi hσ
    (fun _ _ _ hτ ⟨S, q', hq'⟩ => exists_surjective_of_central χ hτ S q' hq')
    ⟨f.range, q, e.symm.surjective⟩).2⟩

end FiniteDimensional

section Smooth

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The vectors fixed by a central subgroup form a subrepresentation. -/
def centralFixedSubrepresentation (ρ : Representation ℂ G V) (K : Subgroup G)
    (hK : K ≤ Subgroup.center G) : Subrepresentation ρ where
  toSubmodule := fixedVectors ρ K
  apply_mem_toSubmodule g v hv k := by
    change ρ k (ρ g v) = ρ g v
    have hv' : ρ k v = v := hv k
    rw [← Module.End.mul_apply, ← map_mul, ← Subgroup.mem_center_iff.mp (hK k.2) g, map_mul,
      Module.End.mul_apply, hv']

/-- Averaging over a compact open central subgroup commutes with the whole group. -/
theorem averageMap_apply_of_le_center (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hKc : K.toSubgroup ≤ Subgroup.center G)
    (g : G) (v : V) :
    Compact.averageMap ρ hρ K hK (ρ g v) = ρ g (Compact.averageMap ρ hρ K hK v) := by
  let := Compact.finite_orbit_of_smooth ρ hρ K hK v
  let := Compact.finite_orbit_of_smooth ρ hρ K hK (ρ g v)
  refine (Compact.orbitMean_map (ρ.comp K.toSubgroup.subtype) (ρ.comp K.toSubgroup.subtype)
    (ρ g) (fun k w => ?_) v).symm
  change ρ g (ρ k w) = ρ k (ρ g w)
  rw [← Module.End.mul_apply, ← map_mul, Subgroup.mem_center_iff.mp (hKc k.2) g, map_mul,
    Module.End.mul_apply]

/-- Averaging over a compact open central subgroup, as an intertwiner onto the fixed vectors. -/
def centralAverage (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hKc : K.toSubgroup ≤ Subgroup.center G) :
    ρ.IntertwiningMap (centralFixedSubrepresentation ρ K.toSubgroup hKc).toRepresentation :=
  ((Compact.averageMap ρ hρ K hK).codRestrict (fixedVectors ρ K.toSubgroup)
    (Compact.averageMap_mem_fixedVectors ρ hρ K hK)).intertwiningMap_of_isIntertwiningMap _ _
    fun g v => Subtype.ext (averageMap_apply_of_le_center ρ hρ K hK hKc g v)

/-- Averaging over a compact open central subgroup maps onto its fixed vectors. -/
theorem centralAverage_surjective (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hKc : K.toSubgroup ≤ Subgroup.center G) :
    Function.Surjective (centralAverage ρ hρ K hK hKc) := fun x =>
  ⟨x.val, Subtype.ext (Compact.averageMap_id ρ hρ K hK x.val x.property)⟩

end Smooth

section Main

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Finite (G ⧸ Subgroup.center G)]
  {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

omit [TopologicalSpace G] [IsTopologicalGroup G] [Finite (G ⧸ Subgroup.center G)] in
/-- An irreducible representation over `ℂ` has a nonzero vector. -/
theorem exists_ne_zero_of_isIrreducible {σ : Representation ℂ G W} (hσi : σ.IsIrreducible) :
    ∃ w : W, w ≠ 0 := by
  by_contra h
  push Not at h
  exact (bot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤) (Subrepresentation.toSubmodule_injective
    (Submodule.ext fun w => by
      change w ∈ (⊥ : Submodule ℂ W) ↔ w ∈ (⊤ : Submodule ℂ W)
      simp [h w]))

/-- Let `G` be a topological group whose centre has finite index and in which every open
subgroup contains a compact open central subgroup. An irreducible representation `σ` of `G`
on which the centre acts by scalars is a subrepresentation of an admissible representation `ρ`
exactly when there is a nonzero intertwiner from `ρ` to `σ`. -/
theorem exists_injective_iff_exists_ne_zero
    (hK : ∀ H : OpenSubgroup G, ∃ K : OpenSubgroup G,
      IsCompact (K : Set G) ∧ K ≤ H ∧ K.toSubgroup ≤ Subgroup.center G)
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (σ : Representation ℂ G W)
    (hσi : σ.IsIrreducible) (χ : Subgroup.center G → ℂ)
    (hσ : ∀ (z : Subgroup.center G) (w : W), σ z w = χ z • w) :
    (∃ f : σ.IntertwiningMap ρ, Function.Injective f) ↔ ∃ f : ρ.IntertwiningMap σ, f ≠ 0 := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_ne_zero_of_isIrreducible hσi
  constructor
  · rintro ⟨ι, hι⟩
    obtain ⟨H, hH⟩ := hρ.1 (ι w₀)
    obtain ⟨K, hKc, hKH, hKz⟩ := hK H
    let S := centralFixedSubrepresentation ρ K.toSubgroup hKz
    have hχ (k : K.toSubgroup) : χ ⟨k, hKz k.2⟩ = 1 := by
      have h1 : σ k w₀ = w₀ :=
        hι ((Representation.IntertwiningMap.isIntertwining _ _ ι k w₀).trans (hH ⟨k, hKH k.2⟩))
      rw [hσ ⟨k, hKz k.2⟩ w₀] at h1
      exact smul_left_injective ℂ hw₀ (h1.trans (one_smul ℂ w₀).symm)
    have hmem (w : W) : ι w ∈ S.toSubmodule := fun k => by
      change ρ k (ι w) = ι w
      rw [← ι.isIntertwining]
      change ι (σ (⟨k, hKz k.2⟩ : Subgroup.center G) w) = ι w
      rw [hσ, hχ, one_smul]
    let ι' : σ.IntertwiningMap S.toRepresentation :=
      (ι.toLinearMap.codRestrict S.toSubmodule hmem).intertwiningMap_of_isIntertwiningMap _ _
        fun g w => Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ ι g w)
    have hι' : Function.Injective ι' := fun w₁ w₂ h => hι (congrArg Subtype.val h)
    have : FiniteDimensional ℂ S.toSubmodule := hρ.2 K
    obtain ⟨q, hq⟩ := exists_surjective_of_injective S.toRepresentation σ hσi χ hσ ι' hι'
    let f := q.comp (centralAverage ρ hρ.1 K hKc hKz)
    have hf : Function.Surjective f := hq.comp (centralAverage_surjective ρ hρ.1 K hKc hKz)
    obtain ⟨v, hv⟩ := hf w₀
    exact ⟨f, fun h => hw₀ (by rw [← hv, h]; rfl)⟩
  · rintro ⟨f, hf⟩
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (IntertwiningMap.ext (LinearMap.ext h))
    obtain ⟨H, hH⟩ := hρ.1 v
    obtain ⟨K, hKc, hKH, hKz⟩ := hK H
    let S := centralFixedSubrepresentation ρ K.toSubgroup hKz
    have hvS : v ∈ S.toSubmodule := fun k => hH ⟨k, hKH k.2⟩
    let i : S.toRepresentation.IntertwiningMap ρ :=
      S.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl
    let q := f.comp i
    have hq : Function.Surjective q := by
      have := hσi
      refine (IsIrreducible.surjective_or_eq_zero q).resolve_right fun h => hv ?_
      change q ⟨v, hvS⟩ = 0
      rw [h]
      rfl
    have : FiniteDimensional ℂ S.toSubmodule := hρ.2 K
    obtain ⟨ι, hι⟩ := exists_injective_of_surjective S.toRepresentation σ hσi χ hσ q hq
    exact ⟨i.comp ι, fun w₁ w₂ h => hι (Subtype.ext h)⟩

end Main

section Nonarchimedean

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [T2Space G] [Finite (G ⧸ Subgroup.center G)]

/-- In a locally compact Hausdorff nonarchimedean group whose centre has finite index, every
open subgroup contains a compact open subgroup of the centre. -/
theorem exists_compact_central_openSubgroup_le (H : OpenSubgroup G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ H ∧ K.toSubgroup ≤ Subgroup.center G := by
  have : (Subgroup.center G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hZ : IsOpen ((Subgroup.center G : Subgroup G) : Set G) := by
    refine (Subgroup.center G).isOpen_of_isClosed_of_finiteIndex ?_
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let Z : OpenSubgroup G := ⟨Subgroup.center G, hZ⟩
  obtain ⟨C, hCc, hC⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean _
    (Filter.inter_mem hC (H ⊓ Z).mem_nhds_one)
  exact ⟨V, hCc.of_isClosed_subset V.isClosed (hV.trans Set.inter_subset_left),
    fun x hx => (OpenSubgroup.mem_inf.mp (hV hx).2).1,
    fun x hx => (OpenSubgroup.mem_inf.mp (hV hx).2).2⟩

/-- For a locally compact Hausdorff nonarchimedean group whose centre has finite index, an
irreducible smooth representation `τ` on which the centre acts by scalars is a
subrepresentation of an admissible representation `J` exactly when there is a nonzero morphism
from `J` to `τ`. -/
theorem isSubrepresentation_iff_exists_ne_zero (J τ : SmoothRep.{0, uG, uV} ℂ G)
    (hJ : J.IsAdmissible) (hτ : τ.IsIrreducible) (χ : Subgroup.center G → ℂ)
    (hχ : ∀ (z : Subgroup.center G) (v : τ), τ.representation z v = χ z • v) :
    τ.IsSubrepresentation J ↔ ∃ f : J ⟶ τ, f ≠ 0 := by
  have key := exists_injective_iff_exists_ne_zero exists_compact_central_openSubgroup_le
    J.representation hJ τ.representation hτ χ hχ
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨q, hq⟩ := key.mp ⟨SmoothRep.hom f, hf⟩
    exact ⟨SmoothRep.ofHom q, fun h => hq (by rw [← SmoothRep.hom_ofHom q, h]; rfl)⟩
  · rintro ⟨f, hf⟩
    obtain ⟨ι, hι⟩ := key.mpr ⟨SmoothRep.hom f, fun h => hf (by
      rw [← SmoothRep.ofHom_hom f, h]; rfl)⟩
    exact ⟨SmoothRep.ofHom ι, hι⟩

end Nonarchimedean

end Langlands.CentralFiniteIndex
