import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGradeComparison
import Langlands.Covering.KazhdanPatterson.KPLeviOrbitIntersections

/-! # Conjugation of covered Levi induction by a minimal permutation

Let `g` lift the permutation matrix of a permutation `w` that conjugates the covered standard
Levi `M̃_A` onto `M̃_{A'}`. If `J ⊆ A` and `w` increases on the blocks of `J` while `w⁻¹`
increases on the blocks of `A'`, then the conjugate by `g` of the normalized induction from
`M̃_J` to `M̃_A` is the normalized induction from `M̃_{wJ}` to `M̃_{A'}` of the conjugate
representation, where `wJ = conjugateRoots J w`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (permutation)
open Geometric (IsMinimalRepresentative)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor conjugationEquiv normalizedInductionFunctor)

attribute [local instance] trivialCoefficientAction

universe u

section Linear

variable {r : ℕ} {J A : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)}

/-- The inverse of a minimal permutation carries the blocks of `conjugateRoots J w` back into
the blocks of `J`. -/
theorem blocksInto_inv_conjugateRoots
    (hw : IsMinimalRepresentative (kpRootShape r J) (kpRootShape r A) w)
    (hs : BlocksInto J A w) : BlocksInto (conjugateRoots J w) J w⁻¹ := fun a b h =>
  (kpBlock_conjugateRoots_iff hw hs a b).mp h

variable {R : Type*} [CommRing R]

/-- An element of `M_A` whose conjugate by `w⁻¹` lies in the radical `U_J` lies in the radical
with roots `conjugateRoots J w`. -/
theorem mem_unipotent_conjugateRoots_of_conj
    (hw : IsMinimalRepresentative (kpRootShape r J) (kpRootShape r A) w)
    (hs : BlocksInto J A w) {g : GeneralLinear r R}
    (hgA : g ∈ (kpRootShape r A).leviSubgroup R)
    (hg : (permutation r R w)⁻¹ * g * permutation r R w ∈
      (kpRootShape r J).unipotentSubgroup R) :
    g ∈ (kpRootShape r (conjugateRoots J w)).unipotentSubgroup R := by
  have hP : g ∈ (kpRootShape r (conjugateRoots J w)).parabolic R :=
    (conj_mem_parabolic_iff_of_levi hw hs hgA).mp (kpUnipotent_le_kpParabolic J hg)
  have hc : (permutation r R w⁻¹)⁻¹ * ((permutation r R w)⁻¹ * g * permutation r R w) *
      permutation r R w⁻¹ = g := by
    rw [map_inv, inv_inv]
    group
  have h := conj_mem_unipotent_of_unipotent (blocksInto_inv_conjugateRoots hw hs) hg
    (by rw [hc]; exact hP)
  rwa [hc] at h

end Linear

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {J A A' : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation by a lift of a minimal permutation identifies the covered Levi of
`conjugateRoots J w` with the conjugate of the covered Levi of `J`. -/
theorem mem_kpStandardLevi_conjugateRoots_iff
    (hw : IsMinimalRepresentative (kpRootShape r J) (kpRootShape r A') w)
    (hs : BlocksInto J A' w) {g : σ.Extension} (hg : projection σ g = permutation r F w)
    (x : σ.Extension) :
    x ∈ kpStandardLevi σ (conjugateRoots J w) ↔ g⁻¹ * x * g ∈ kpStandardLevi σ J := by
  rw [mem_kpStandardLevi, mem_kpStandardLevi, map_mul, map_mul, map_inv, hg]
  exact mem_conjugateRoots_levi_iff hw hs _

set_option maxHeartbeats 2400000 in
/-- Conjugation of covered Levi induction: for `J ⊆ A`, a lift `g` of a permutation `w`
conjugating `M̃_A` onto `M̃_{A'}`, increasing on the blocks of `J` and with `w⁻¹` increasing on
the blocks of `A'`, the conjugate by `g` of `i^A_J ρ` is `i^{A'}_{wJ}` of the conjugate of `ρ`. -/
def kpLeviInductionConjugationIso (hJA : J ⊆ A)
    (hw : IsMinimalRepresentative (kpRootShape r J) (kpRootShape r A') w)
    (hs : BlocksInto J A' w) (g : σ.Extension) (hg : projection σ g = permutation r F w)
    (hgA : ∀ x : σ.Extension, x ∈ kpStandardLevi σ A' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ A)
    (hgJ : ∀ x : σ.Extension,
      x ∈ kpStandardLevi σ (conjugateRoots J w) ↔ g⁻¹ * x * g ∈ kpStandardLevi σ J)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    (conjugationFunctor g hgA).obj ((kpLeviInduction.{u, u} σ D hn hJA).obj ρ) ≅
      (kpLeviInduction.{u, u} σ D hn (conjugateRoots_subset hs)).obj
        ((conjugationFunctor g hgJ).obj ρ) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have : LocallyCompactSpace (kpStandardLevi σ A) :=
    (kpStandardLevi_isClosed σ D hn A).locallyCompactSpace
  have : LocallyCompactSpace (kpStandardLevi σ A') :=
    (kpStandardLevi_isClosed σ D hn A').locallyCompactSpace
  let J' := conjugateRoots J w
  have hJ'A' : J' ⊆ A' := conjugateRoots_subset hs
  let d := kpStandard_isSemidirectDecomposition_of_subset σ D hn hJA
  let d' := kpStandard_isSemidirectDecomposition_of_subset σ D hn hJ'A'
  let e := conjugationEquiv g hgA
  have hP (x : kpStandardLevi σ A') :
      x ∈ (kpStandardParabolic σ J').subgroupOf (kpStandardLevi σ A') ↔
        e x ∈ (kpStandardParabolic σ J).subgroupOf (kpStandardLevi σ A) := by
    change projection σ x.val ∈ (kpRootShape r J').parabolic F ↔
      projection σ (g⁻¹ * x.val * g) ∈ (kpRootShape r J).parabolic F
    rw [map_mul, map_mul, map_inv, hg]
    exact (conj_mem_parabolic_iff_of_levi hw hs x.property).symm
  have hM (x : kpStandardLevi σ A') :
      x ∈ (kpStandardLevi σ J').subgroupOf (kpStandardLevi σ A') ↔
        e x ∈ (kpStandardLevi σ J).subgroupOf (kpStandardLevi σ A) :=
    hgJ x.val
  have hU (x : kpStandardLevi σ A') :
      x ∈ (kpStandardUnipotent σ D hn J').subgroupOf (kpStandardLevi σ A') ↔
        e x ∈ (kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ A) := by
    change x.val ∈ kpStandardUnipotent σ D hn J' ↔
      g⁻¹ * x.val * g ∈ kpStandardUnipotent σ D hn J
    have hxA : projection σ x.val ∈ (kpRootShape r A').leviSubgroup F := x.property
    constructor
    · intro hx
      have h := conj_mem_kpStandardUnipotent σ hn D (x := g⁻¹) hx (by
        rw [map_inv, inv_inv, hg]
        exact conj_mem_unipotent_of_conjugateRoots hw hs
          (projection_mem_kpUnipotent σ D hn hx) hxA)
      rwa [inv_inv] at h
    · intro hx
      have h := conj_mem_kpStandardUnipotent σ hn D (x := g) hx (by
        have hu := projection_mem_kpUnipotent σ D hn hx
        rw [map_mul, map_mul, map_inv, hg] at hu
        have hc : permutation r F w * ((permutation r F w)⁻¹ * projection σ x.val *
            permutation r F w) * (permutation r F w)⁻¹ = projection σ x.val := by
          group
        rw [map_mul, map_mul, map_inv, hg, hc]
        exact mem_unipotent_conjugateRoots_of_conj hw hs hxA hu)
      have hc : g * (g⁻¹ * x.val * g) * g⁻¹ = x.val := by group
      rwa [hc] at h
  have hUc : IsClosed ((kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ A) :
      Set (kpStandardLevi σ A)) :=
    (kpStandardUnipotent_isClosed σ D hn J).preimage continuous_subtype_val
  have hUc' : IsClosed ((kpStandardUnipotent σ D hn J').subgroupOf (kpStandardLevi σ A') :
      Set (kpStandardLevi σ A')) :=
    (kpStandardUnipotent_isClosed σ D hn J').preimage continuous_subtype_val
  refine Aubert.General.GroupTransport.inductionIsoApp d d' e hP hM hU hUc hUc' _ ≪≫
    (normalizedInductionFunctor d' hUc').mapIso ?_
  refine SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ ρ) ?_)
  intro x
  apply LinearMap.ext
  intro v
  rfl

end Cover

end Langlands.KazhdanPatterson
