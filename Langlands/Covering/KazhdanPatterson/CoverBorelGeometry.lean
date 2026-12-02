import Langlands.AllField.Representation.Parabolic.QuotientCompactProof
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.LocalSplitCompactness
import Langlands.Group.GL.LocalFieldUpperUnipotentCompactSubgroup
import Langlands.Group.GL.SingletonBlocks
import Langlands.Representation.Aubert.General.RestrictedLeviTopology
import Langlands.Representation.FiniteGeneralLinear.ParabolicDoubleCosets
import Langlands.Representation.Geometric.ClosedSubgroupOrbitOrdering
import Langlands.Representation.Geometric.OrbitRepresentatives

/-!
# The geometry of the lifted standard parabolics of a cover of `GL_r`

For a cover `σ.Extension → GL_r(F)` by the `n`-th roots of unity, with the topology of an open
local splitting, and a lifted standard parabolic `P~ = M~ U~`:

* the projection `P~ → M~` is continuous;
* the cover is σ-compact and `P~ \ σ.Extension` is compact;
* for the lifted upper triangular parabolic, the radical is a limit of compact subgroups and
  hence unimodular;
* the double cosets `P~ \ σ.Extension / P~` of the lifted upper triangular parabolic are
  enumerated, in an order with open initial unions, by lifts of the permutation matrices.
-/

noncomputable section

namespace Langlands

namespace ClosedSemidirect.Triple

variable {G : Type*} [Group G] [TopologicalSpace G] (T : Triple G)

/-- If `u⁻¹ p ∈ M` for some `u ∈ U`, then the projection of `p` is `u⁻¹ p`. -/
theorem projection_eq_of_inv_mul_mem (p : T.P) (u : T.U) (h : (u : G)⁻¹ * p ∈ T.M) :
    T.projection p = ⟨(u : G)⁻¹ * p, h⟩ := by
  rw [projection_apply, T.decomposition_unique p u ⟨_, h⟩ (mul_inv_cancel_left _ _)]

/-- The projection of a closed Levi decomposition is continuous as soon as a continuous choice
of `U`-factor is given. -/
theorem continuous_projection_of [IsTopologicalGroup G] {f : T.P → T.U} (hf : Continuous f)
    (hfM : ∀ p, ((f p : T.U) : G)⁻¹ * p ∈ T.M) : Continuous T.projection := by
  have h : (T.projection : T.P → T.M) = fun p => ⟨((f p : T.U) : G)⁻¹ * p, hfM p⟩ :=
    funext fun p => T.projection_eq_of_inv_mul_mem p (f p) (hfM p)
  rw [h]
  exact ((continuous_subtype_val.comp hf).inv.mul continuous_subtype_val).subtype_mk _

end ClosedSemidirect.Triple

namespace Jacquet.Localization

/-- Being a limit of compact subgroups is invariant under topological group isomorphisms. -/
theorem IsLimitOfCompactSubgroups.of_continuousMulEquiv {G H : Type*} [Group G]
    [TopologicalSpace G] [Group H] [TopologicalSpace H] {U : Subgroup G} {V : Subgroup H}
    (e : U ≃ₜ* V) (hU : IsLimitOfCompactSubgroups U) : IsLimitOfCompactSubgroups V := by
  intro C hC
  obtain ⟨K, hK, hCK⟩ := hU (e.symm '' C) (hC.image e.symm.continuous)
  refine ⟨K.map e.toMonoidHom, hK.image e.continuous, fun x hx => ?_⟩
  exact ⟨e.symm x, hCK ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩

end Jacquet.Localization

namespace KazhdanPatterson

open GeneralLinear (BlockShape)
open ClosedSemidirect (Triple)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

attribute [local instance] trivialCoefficientAction

section Linear

variable {F : Type*} [Field F] {r : ℕ} (B : BlockShape r)

/-- The factor `u` of the factorization `g = u m` of a block parabolic matrix, as an element of
the ambient block unipotent subgroup. -/
def blockUnipotentFactor (g : B.parabolic F) : B.unipotentSubgroup F :=
  ⟨((B.unipotentPart F g : B.parabolic F) : GeneralLinear r F),
    ⟨_, (B.unipotentPart F g).property, rfl⟩⟩

theorem blockUnipotentFactor_val (g : B.parabolic F) :
    (blockUnipotentFactor B g : GeneralLinear r F) =
      (g : GeneralLinear r F) *
        ((B.leviInParabolic F (B.leviProjection F g) : B.parabolic F) : GeneralLinear r F)⁻¹ :=
  rfl

/-- Removing the unipotent factor leaves a block diagonal matrix. -/
theorem blockUnipotentFactor_inv_mul_mem (g : B.parabolic F) :
    (blockUnipotentFactor B g : GeneralLinear r F)⁻¹ * g ∈ B.leviSubgroup F := by
  refine ⟨B.leviProjection F g, ?_⟩
  rw [blockUnipotentFactor_val, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  rfl

variable [TopologicalSpace F] [IsTopologicalRing F]

theorem continuous_blockUnipotentFactor : Continuous (blockUnipotentFactor (F := F) B) := by
  refine continuous_induced_rng.mpr ?_
  exact continuous_subtype_val.mul (continuous_subtype_val.comp
    ((B.leviInParabolicContinuous F).continuous.comp
      (B.leviProjectionContinuous F).continuous)).inv

end Linear

section Cover

universe uF

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

/-- The unique homomorphic section of the projection over a standard block unipotent radical. -/
def kpRadicalSection : B.unipotentSubgroup F →* σ.Extension :=
  (blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpRadicalSection (u : B.unipotentSubgroup F) :
    projection σ (kpRadicalSection σ hn B u) = u :=
  (blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.property u

theorem continuous_kpRadicalSection :
    @Continuous (B.unipotentSubgroup F) σ.Extension _ D.topology (kpRadicalSection σ hn B) :=
  continuous_blockUnipotentSplitting n hn D (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) B

theorem kpParabolicTriple_U :
    letI : TopologicalSpace σ.Extension := D.topology
    (kpParabolicTriple σ D hn B).U = (kpRadicalSection σ hn B).range :=
  rfl

include hn in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The kernel of the projection of the cover is finite. -/
theorem finiteSet_ker_projection : ((projection σ).ker : Set σ.Extension).Finite := by
  have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
  exact Set.finite_range _

/-- The `U~`-factor of an element of the lifted parabolic: the section applied to the unipotent
factor of its projection. -/
def kpRadicalFactor :
    letI : TopologicalSpace σ.Extension := D.topology
    (kpParabolicTriple σ D hn B).P → (kpParabolicTriple σ D hn B).U := fun p =>
  ⟨kpRadicalSection σ hn B (blockUnipotentFactor B ⟨projection σ p, p.property⟩), _, rfl⟩

theorem kpRadicalFactor_inv_mul_mem :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ p : (kpParabolicTriple σ D hn B).P, ((kpRadicalFactor σ D hn B p : (kpParabolicTriple σ D hn B).U) : σ.Extension)⁻¹ * p ∈
      (kpParabolicTriple σ D hn B).M := by
  intro p
  change projection σ ((kpRadicalSection σ hn B
    (blockUnipotentFactor B ⟨projection σ p, p.property⟩))⁻¹ * p) ∈ B.leviSubgroup F
  rw [map_mul, map_inv, projection_kpRadicalSection]
  exact blockUnipotentFactor_inv_mul_mem B _

/-- The projection of the lifted parabolic onto its Levi factor is continuous. -/
theorem continuous_kpParabolicTriple_projection :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (kpParabolicTriple σ D hn B).projection := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  refine (kpParabolicTriple σ D hn B).continuous_projection_of
    (f := kpRadicalFactor σ D hn B) ?_ (kpRadicalFactor_inv_mul_mem σ D hn B)
  refine Continuous.subtype_mk ?_ _
  exact (continuous_kpRadicalSection σ D hn B).comp ((continuous_blockUnipotentFactor B).comp
    ((D.continuous_projection.comp continuous_subtype_val).subtype_mk _))

include hn in
/-- The cover is σ-compact. -/
theorem kpExtension_sigmaCompactSpace : @SigmaCompactSpace σ.Extension D.topology := by
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : SigmaCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_sigmaCompactSpace F r
  exact D.sigmaCompactSpace_of_finite_kernel (projection_surjective σ) (finiteSet_ker_projection σ hn)

/-- The quotient `P~ \ σ.Extension` by a lifted standard parabolic is compact. -/
theorem kpParabolic_compactSpace :
    letI : TopologicalSpace σ.Extension := D.topology
    CompactSpace (Induction.LeftQuotient (kpParabolicTriple σ D hn B).P) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  exact D.compactSpace_leftQuotient_comap (projection_surjective σ) (finiteSet_ker_projection σ hn)
    (B.parabolic F) (AllField.Parabolic.isCompact_integralRange (LocalFieldData.ofInstances F) r)
    (AllField.Parabolic.quotientMap_image_integralRange (LocalFieldData.ofInstances F) B)

/-- The lifted upper unipotent radical is a limit of compact subgroups. -/
theorem kpBorelRadical_isLimitOfCompactSubgroups :
    letI : TopologicalSpace σ.Extension := D.topology
    Jacquet.Localization.IsLimitOfCompactSubgroups
      (kpParabolicTriple σ D hn (BlockShape.singletons r)).U := by
  let : TopologicalSpace σ.Extension := D.topology
  have h := GeneralLinear.localField_upperUnipotent_isLimitOfCompactSubgroups F r
  rw [← BlockShape.singletons_unipotentSubgroup] at h
  exact h.of_continuousMulEquiv ((blockParabolicTriple (BlockShape.singletons r)).radicalLiftContinuousEquiv
    (projection σ) (kpRadicalSection σ hn (BlockShape.singletons r))
    (projection_kpRadicalSection σ hn (BlockShape.singletons r)) D.continuous_projection
    (continuous_kpRadicalSection σ D hn (BlockShape.singletons r)))

/-- The lifted upper unipotent radical, inside the lifted Borel subgroup, is a limit of compact
subgroups. -/
theorem kpBorelRadical_subgroupOf_isLimitOfCompactSubgroups :
    letI : TopologicalSpace σ.Extension := D.topology
    Jacquet.Localization.IsLimitOfCompactSubgroups
      ((kpParabolicTriple σ D hn (BlockShape.singletons r)).U.subgroupOf
        (kpParabolicTriple σ D hn (BlockShape.singletons r)).P) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _
    (kpParabolicTriple σ D hn (BlockShape.singletons r)).closed_P
    (kpBorelRadical_isLimitOfCompactSubgroups σ D hn)

/-- The lifted upper unipotent radical is unimodular. -/
theorem kpBorelRadical_isUnimodularModulus :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    Aubert.General.IsUnimodularModulus (kpParabolicTriple σ D hn (BlockShape.singletons r)).U
      (kpParabolicTriple σ D hn (BlockShape.singletons r)).closed_U := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _
    (kpBorelRadical_isLimitOfCompactSubgroups σ D hn)

/-- Every permutation is a minimal representative for the upper triangular parabolic on both
sides. -/
theorem isMinimalRepresentative_singletons (w : Equiv.Perm (Fin r)) :
    Geometric.IsMinimalRepresentative (BlockShape.singletons r) (BlockShape.singletons r) w :=
  ⟨fun _ => Subsingleton.strictMono _, fun _ => Subsingleton.strictMono _⟩

/-- A chosen lift to the cover of the permutation matrix of `w`. -/
def kpPermutationLift (w : Equiv.Perm (Fin r)) : σ.Extension :=
  (projection_surjective σ (GeneralLinear.permutation r F w)).choose

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpPermutationLift (w : Equiv.Perm (Fin r)) :
    projection σ (kpPermutationLift σ w) = GeneralLinear.permutation r F w :=
  (projection_surjective σ (GeneralLinear.permutation r F w)).choose_spec

/-- The lifted permutation matrices represent the double cosets of the lifted upper triangular
parabolic, each exactly once. -/
theorem kpBorelDoubleCoset_bijective :
    letI : TopologicalSpace σ.Extension := D.topology
    Function.Bijective (fun w : Equiv.Perm (Fin r) =>
      DoubleCoset.mk (kpParabolicTriple σ D hn (BlockShape.singletons r)).P
        (kpParabolicTriple σ D hn (BlockShape.singletons r)).P (kpPermutationLift σ w)⁻¹) := by
  have hlin : Function.Bijective (fun w : Equiv.Perm (Fin r) =>
      DoubleCoset.mk ((BlockShape.singletons r).parabolic F)
        ((BlockShape.singletons r).parabolic F) (GeneralLinear.permutation r F w)⁻¹) :=
    (FiniteGeneralLinear.parabolicDoubleCoset_bijective (k := F) (BlockShape.singletons r)
      (BlockShape.singletons r)).comp
        (Equiv.subtypeUnivEquiv isMinimalRepresentative_singletons).symm.bijective
  exact doubleCoset_comap_bijective (projection_surjective σ) _ _ _ _
    (projection_kpPermutationLift σ) hlin

/-- An ordering of the double cosets of the lifted upper triangular parabolic, with open initial
unions, whose representatives lift the permutation matrices. -/
theorem exists_kpBorelOrderedDoubleCosets :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ (m : ℕ) (s : Geometric.OrderedDoubleCosets
        (kpParabolicTriple σ D hn (BlockShape.singletons r)).P
        (kpParabolicTriple σ D hn (BlockShape.singletons r)).P m)
      (e : Fin m ≃ Equiv.Perm (Fin r)),
      ∀ i, projection σ (s.representative i) = GeneralLinear.permutation r F (e i) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : SigmaCompactSpace σ.Extension := kpExtension_sigmaCompactSpace σ D hn
  let T := kpParabolicTriple σ D hn (BlockShape.singletons r)
  have hbij := kpBorelDoubleCoset_bijective σ D hn
  have : Finite (DoubleCoset.Quotient (T.P : Set σ.Extension) (T.P : Set σ.Extension)) :=
    Finite.of_surjective _ hbij.2
  obtain ⟨m, ⟨s₀⟩⟩ := Geometric.closedSubgroupOrbitOrdering σ.Extension T.P T.P T.closed_P
    T.closed_P inferInstance
  obtain ⟨e, s, hs⟩ := s₀.classifiedRepresentatives (kpPermutationLift σ) hbij
  exact ⟨m, s, e, fun i => by rw [hs, projection_kpPermutationLift]⟩

end Cover

end KazhdanPatterson

end Langlands
