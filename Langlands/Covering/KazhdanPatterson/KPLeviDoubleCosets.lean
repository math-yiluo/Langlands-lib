import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.KPLeviWeylIntersections
import Langlands.Representation.Geometric.ClosedSubgroupOrbitOrdering
import Langlands.Representation.Geometric.OrbitRepresentatives
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Topology.Nonarchimedean.Subgroup

/-! # Double cosets of covered standard parabolics inside a covered standard Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open Geometric (IsMinimalRepresentative)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

section Cover

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The kernel of the projection of the cover by the `n`-th roots of unity, `n ≠ 0`, is
finite. -/
theorem ker_projection_finite (hn : n ≠ 0) :
    ((projection σ).ker : Set σ.Extension).Finite := by
  have : NeZero n := ⟨hn⟩
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection, MonoidHom.coe_range]
  exact Set.finite_range _

end Cover

section DoubleCosets

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The minimal representatives of `W_J \ W / W_I` lying in the Weyl group `W_K` of the
standard Levi with roots `K`. -/
def KPLeviMinimalReps (I J K : Finset (Fin (r - 1))) : Type :=
  {w : Equiv.Perm (Fin r) // IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w ∧
    w ∈ Geometric.blockWeyl (kpRootShape r K)}

instance (I J K : Finset (Fin (r - 1))) : Finite (KPLeviMinimalReps I J K) :=
  Subtype.finite

theorem kpPermutationLift_mem_levi {K : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)}
    (hw : w ∈ Geometric.blockWeyl (kpRootShape r K)) :
    kpPermutationLift σ w ∈ kpStandardLevi σ K := by
  rw [mem_kpStandardLevi, projection_kpPermutationLift]
  exact permutation_mem_kpLevi_of_mem_blockWeyl K hw

/-- The lift in `M̃_K` of the permutation matrix of a minimal representative. -/
def kpLeviRepresentative (I J K : Finset (Fin (r - 1))) (w : KPLeviMinimalReps I J K) :
    kpStandardLevi σ K :=
  ⟨kpPermutationLift σ w.val, kpPermutationLift_mem_levi σ w.property.2⟩

/-- Bruhat decomposition of the cover inside `M̃_K`: the inverse lifts of the minimal
permutations in `W_K` represent the double cosets `(P̃_I ∩ M̃_K) \ M̃_K / (P̃_J ∩ M̃_K)`
bijectively. -/
theorem kpLevi_doubleCoset_bijective {I J K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (hJK : J ⊆ K) :
    Function.Bijective (fun w : KPLeviMinimalReps I J K =>
      DoubleCoset.mk ((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ K))
        ((kpStandardParabolic σ J).subgroupOf (kpStandardLevi σ K))
        (kpLeviRepresentative σ I J K w)⁻¹) := by
  constructor
  · rintro ⟨v, hv, hvK⟩ ⟨w, hw, hwK⟩ h
    obtain ⟨p, hp, q, hq, hpq⟩ := DoubleCoset.eq.mp h
    have e := congrArg (fun x : kpStandardLevi σ K => projection σ (x : σ.Extension)) hpq
    simp only [kpLeviRepresentative, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
      projection_kpPermutationLift] at e
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      exact Subtype.ext (Subsingleton.elim _ _)
    have hinj := (AllField.Geometric.padicParabolicBruhat F r hr (kpRootShape r I)
      (kpRootShape r J)).1 (a₁ := ⟨v, hv⟩) (a₂ := ⟨w, hw⟩)
      (DoubleCoset.eq.mpr ⟨_, hp, _, hq, e⟩)
    exact Subtype.ext (congrArg
      (fun z : Geometric.MinimalRepresentatives (kpRootShape r I) (kpRootShape r J) => z.val) hinj)
  · intro z
    induction z using Quotient.inductionOn with
    | h x =>
      obtain ⟨w, hw, hwK, p, ⟨hpI, hpK⟩, q, ⟨hqJ, hqK⟩, hx⟩ :=
        exists_minimal_doubleCoset_in_levi (F := F) hIK hJK
          ((mem_kpStandardLevi σ K x).mp x.property)
      obtain ⟨p', rfl⟩ := projection_surjective σ p
      obtain ⟨q', rfl⟩ := projection_surjective σ q
      have hwK' : w ∈ Geometric.blockWeyl (kpRootShape r K) :=
        (permutation_mem_kpLevi_iff (R := F) K w).mp hwK
      let W : KPLeviMinimalReps I J K := ⟨w, hw, hwK'⟩
      refine ⟨W, ?_⟩
      apply (DoubleCoset.eq (a := (kpLeviRepresentative σ I J K W)⁻¹) (b := x)).mpr
      let z : σ.Extension := (p' * (kpPermutationLift σ w)⁻¹ * q')⁻¹ * x
      have hz : z ∈ (projection σ).ker := by
        rw [MonoidHom.mem_ker]
        simp only [z, map_mul, map_inv, projection_kpPermutationLift, hx]
        group
      have hzc : z ∈ Subgroup.center σ.Extension := σ.ker_projection_le_center hz
      have hp'K : p' ∈ kpStandardLevi σ K := hpK
      have hq'K : q' * z ∈ kpStandardLevi σ K := by
        rw [mem_kpStandardLevi, map_mul, (MonoidHom.mem_ker).mp hz, mul_one]
        exact hqK
      refine ⟨⟨p', hp'K⟩, hpI, ⟨q' * z, hq'K⟩, ?_, ?_⟩
      · change projection σ (q' * z) ∈ (kpRootShape r J).parabolic F
        rw [map_mul, (MonoidHom.mem_ker).mp hz, mul_one]
        exact hqJ
      · apply Subtype.ext
        change (x : σ.Extension) = p' * (kpPermutationLift σ w)⁻¹ *
          (q' * ((p' * (kpPermutationLift σ w)⁻¹ * q')⁻¹ * x))
        group

end DoubleCosets

section Ordering

/-- A classification of the double cosets `P \ G / Q` of two closed subgroups of a
nonarchimedean, locally compact, Hausdorff, σ-compact group by a finite family of inverse
representatives yields an ordered orbit cover of `P \ G` whose representatives are the given
ones. -/
theorem exists_orderedDoubleCosets_of_bijective {G : Type u} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    {P Q : Subgroup G} (hP : IsClosed (P : Set G)) (hQ : IsClosed (Q : Set G))
    {A : Type} [Finite A] (rep : A → G)
    (h : Function.Bijective (fun a => DoubleCoset.mk P Q (rep a)⁻¹)) :
    ∃ (m : ℕ) (e : Fin m ≃ A) (t : Geometric.OrderedDoubleCosets P Q m),
      ∀ i, t.representative i = rep (e i) := by
  have hfin : Finite (DoubleCoset.Quotient (P : Set G) (Q : Set G)) :=
    Finite.of_surjective _ h.2
  obtain ⟨m, ⟨s⟩⟩ := Geometric.closedSubgroupOrbitOrdering.{u} G P Q hP hQ hfin
  obtain ⟨e, t, ht⟩ := s.classifiedRepresentatives rep h
  exact ⟨m, e, t, ht⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

include hn

/-- The topological properties of a covered standard Levi `M̃_K` used by the support
filtration: it is a nonarchimedean, locally compact, Hausdorff, σ-compact group. -/
theorem kpStandardLevi_topology (K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    NonarchimedeanGroup (kpStandardLevi σ K) ∧ LocallyCompactSpace (kpStandardLevi σ K) ∧
      T2Space (kpStandardLevi σ K) ∧ SigmaCompactSpace (kpStandardLevi σ K) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  have : T2Space σ.Extension := D.t2Space
  have : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have : SigmaCompactSpace σ.Extension := kpExtension_sigmaCompactSpace σ D hn
  have hK := kpStandardLevi_isClosed σ D hn K
  exact ⟨inferInstance, hK.locallyCompactSpace, inferInstance, hK.sigmaCompactSpace⟩

/-- `P̃_I ∩ M̃_K` is closed in `M̃_K`. -/
theorem kpStandardParabolic_subgroupOf_isClosed (I K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsClosed (((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ K) :
      Subgroup (kpStandardLevi σ K)) : Set (kpStandardLevi σ K)) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact (kpStandardParabolic_isClosed σ D hn I).preimage continuous_subtype_val

/-- An ordered orbit cover of `(P̃_I ∩ M̃_K) \ M̃_K` under `P̃_J ∩ M̃_K` whose representatives
are the lifts in `M̃_K` of the minimal permutations of `W_J \ W / W_I` lying in `W_K`. -/
theorem exists_kpLevi_orderedDoubleCosets {I J K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (hJK : J ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ (m : ℕ) (e : Fin m ≃ KPLeviMinimalReps I J K)
      (t : Geometric.OrderedDoubleCosets
        ((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ K))
        ((kpStandardParabolic σ J).subgroupOf (kpStandardLevi σ K)) m),
      ∀ i, t.representative i = kpLeviRepresentative σ I J K (e i) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨h1, h2, h3, h4⟩ := kpStandardLevi_topology σ D hn K
  exact exists_orderedDoubleCosets_of_bijective
    (kpStandardParabolic_subgroupOf_isClosed σ D hn I K)
    (kpStandardParabolic_subgroupOf_isClosed σ D hn J K) _
    (kpLevi_doubleCoset_bijective σ hIK hJK)

end Ordering

end Langlands.KazhdanPatterson
