import Langlands.Endoscopy.Cover.OrbitSign
import Langlands.GroupScheme.AffinePointFiniteCoordinates
import Langlands.GroupScheme.Torus.Geometry

/-! # Exactness and topology of the double cover of a signed set -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Topology
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v

private theorem locallyCompact_of_cover {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] {f : X → Y} (h : IsCoveringMap f) :
    LocallyCompactSpace X := by
  constructor
  intro x U hu
  obtain ⟨e, hx, _⟩ := h.isLocalHomeomorph x
  have he := e.map_source hx
  have hU : e.symm ⁻¹' U ∈ 𝓝 (e x) := e.symm.continuousAt he |>.preimage_mem_nhds
    (by rwa [e.left_inv hx])
  obtain ⟨C, hC, hsub, hcom⟩ := local_compact_nhds (Filter.inter_mem (e.open_target.mem_nhds he) hU)
  refine ⟨e.symm '' C, ?_, Set.image_subset_iff.mpr (hsub.trans Set.inter_subset_right),
    hcom.image_of_continuousOn (e.symm.continuousOn.mono (hsub.trans Set.inter_subset_left))⟩
  simpa only [e.left_inv hx] using e.symm.image_mem_nhds he hC

namespace CoverDatum

variable {F K : Type u} [NontriviallyNormedField F] [NormedField K] [NormedAlgebra F K]
  [FiniteDimensional F K] [CharZero F] [LocallyCompactSpace F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R)

private abbrev signedProjection : D.SignedLift →* Lie.AffinePoints T.toGrp F :=
  D.forgetLift.comp (MonoidHom.snd _ _)

omit [FiniteDimensional F K] [CharZero F] [LocallyCompactSpace F] in
private theorem vertical_pair (p : D.signedProjection.ker) (O : D.Orbit) :
    p.val.2.val.2 O ∈ D.pairUnits O.out := by
  have h := vertical_lift_coordinate (D := D) (x := p.val.2) p.property O
  by_cases ho : D.Symmetric O.out
  · exact h.1 ho
  · rw [h.2 ho]
    exact (D.pairUnits O.out).one_mem

private theorem vertical_sign : ∃ β : D.signedProjection.ker →* ℂˣ, Continuous β ∧
    ∀ p, β p = (p.val.1 : ℂˣ) * D.orbitProduct D.normSign p.val.2 := by
  choose ψ hc he using D.exists_pair_sign
  let coord (O : D.Orbit) : D.signedProjection.ker →* D.pairUnits O.out := {
    toFun p := ⟨p.val.2.val.2 O, D.vertical_pair p O⟩
    map_one' := Subtype.ext rfl
    map_mul' _ _ := Subtype.ext rfl }
  have hcoord (O : D.Orbit) : Continuous (coord O) :=
    IsInducing.subtypeVal.continuous_iff.mpr ((continuous_apply O).comp (continuous_snd.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))
  let sign := (rootsOfUnity 2 ℂ).subtype.comp
    ((MonoidHom.fst _ _).comp D.signedProjection.ker.subtype)
  let β := sign * ∏ O ∈ D.orbitFinset, (ψ O.out).comp (coord O)
  have hb (p : D.signedProjection.ker) :
      β p = (p.val.1 : ℂˣ) * ∏ O ∈ D.orbitFinset, ψ O.out (coord O p) := by
    simp only [β, MonoidHom.mul_apply, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
    rfl
  refine ⟨β, ?_, fun p => ?_⟩
  · rw [show ⇑β = _ from funext hb]
    exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
      (continuous_finsetProd _ fun O _ => (hc O.out).comp (hcoord O))
  · rw [hb]
    simp only [he]
    rfl

private theorem relations_test [T2Space (Lie.AffinePoints T.toGrp F)] :
    IsClosed (D.relations : Set D.SignedLift) ∧
    (∀ p, D.toCover p = 1 ↔ D.TrivialLift p) ∧ D.orbitProduct D.normSign 1 = 1 := by
  obtain ⟨β, hc, he⟩ := D.vertical_sign
  let P := D.signedProjection.ker
  let N := β.ker.map P.subtype
  have hm (p : D.SignedLift) : p ∈ N ↔ D.TrivialLift p := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, (he q).symm.trans hq⟩
    · rintro ⟨hp, heq⟩
      exact ⟨⟨p, hp⟩, (he _).trans heq, rfl⟩
  have hr : D.relations = N := le_antisymm
    ((Subgroup.closure_le _).mpr fun x h => (hm x).mpr h)
    (fun x h => Subgroup.subset_closure ((hm x).mp h))
  refine ⟨?_, fun p => (QuotientGroup.eq_one_iff p).trans (hr ▸ hm p), ?_⟩
  · have hp : IsClosed (P : Set D.SignedLift) := isClosed_eq
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
    rw [hr]
    exact hp.isClosedMap_subtype_val _ (isClosed_eq hc continuous_const)
  · have hh : (1 : ℂˣ) * D.orbitProduct D.normSign 1 = 1 :=
      (he 1).symm.trans (map_one β)
    simpa only [one_mul] using hh

omit [FiniteDimensional F K] [CharZero F] [LocallyCompactSpace F] in
private theorem orbit_sign_sq (p : D.lifts) : D.orbitProduct D.normSign p ^ 2 = 1 := by
  rw [orbitProduct, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro O _
  unfold normSign
  split_ifs <;> simp

omit [FiniteDimensional F K] [CharZero F] [LocallyCompactSpace F] in
private theorem exact_sign (ht : ∀ p, D.toCover p = 1 ↔ D.TrivialLift p)
    (hone : D.orbitProduct D.normSign 1 = 1) :
    Function.Injective D.inl ∧ D.projection.ker = D.inl.range := by
  constructor
  · apply (injective_iff_map_eq_one D.inl).mpr
    intro z hz
    have h : (z : ℂˣ) * D.orbitProduct D.normSign 1 = 1 := ((ht (z, 1)).mp hz).2
    apply Subtype.ext
    rwa [hone, mul_one] at h
  · ext x
    obtain ⟨⟨z, p⟩, rfl⟩ := QuotientGroup.mk'_surjective D.relations x
    constructor
    · intro hx
      let w : rootsOfUnity 2 ℂ := ⟨D.orbitProduct D.normSign p, D.orbit_sign_sq p⟩
      refine ⟨z * w, ?_⟩
      change D.toCover (z * w, 1) = D.toCover (z, p)
      symm
      have hrel : D.toCover ((z, p) / (z * w, 1)) = 1 := by
        apply (ht _).mpr
        refine ⟨?_, ?_⟩
        · change D.forgetLift (p / 1) = 1
          rw [div_one]
          exact hx
        · change (z : ℂˣ) / (z * w : rootsOfUnity 2 ℂ).val * D.orbitProduct D.normSign (p / 1) = 1
          rw [div_one]
          change (z : ℂˣ) / ((z : ℂˣ) * w.val) * w.val = 1
          rw [div_mul_eq_mul_div]
          exact div_eq_one.mpr rfl
      exact (congrArg D.toCover (div_mul_cancel (z, p) (z * w, 1))).symm.trans
        ((map_mul D.toCover _ _).trans (by rw [hrel]; exact one_mul (D.toCover (z * w, 1))))
    · rintro ⟨a, ha⟩
      rw [← ha]
      exact map_one D.forgetLift

private theorem double_cover_of_open [T2Space (Lie.AffinePoints T.toGrp F)]
    [LocallyCompactSpace (Lie.AffinePoints T.toGrp F)] [IsTopologicalGroup (Lie.AffinePoints T.toGrp F)]
    (ho : IsOpenQuotientMap D.forgetLift) : D.IsDoubleCover := by
  obtain ⟨hclosed, ht, hone⟩ := D.relations_test
  obtain ⟨hi, hk⟩ := D.exact_sign ht hone
  have hT : T2Space D.DoubleCover := inferInstance
  have hq := QuotientGroup.isOpenQuotientMap_mk (N := D.relations)
  have hproj : IsOpenQuotientMap D.projection :=
    hq.of_comp_iff.mp (ho.comp isOpenQuotientMap_snd)
  have hinl : Continuous D.inl := hq.continuous.comp (continuous_id.prodMk continuous_const)
  have hd : IsDiscrete (D.projection.ker : Set D.DoubleCover) := by
    rw [hk]
    exact (Set.finite_range D.inl).isDiscrete
  have hcover := (hproj.isQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hd).isCoveringMap
  exact ⟨ho, ht, inferInstance, hT, locallyCompact_of_cover hcover,
    ⟨hinl.isClosedEmbedding hi, hproj, MonoidHom.mulExact_iff.mpr hk⟩, hcover⟩

end CoverDatum

/-- The signed orbit quotient is a topological double cover, including for the empty set. -/
theorem doubleCover : DoubleCoverStatement.{u,v} := by
  intro k L _ _ _ _ _ _ _ S hS _ A _ B
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS
  have : Smooth S.toGrp.X.hom := IsTorus.smooth hS
  have : T2Space (Lie.AffinePoints S.toGrp k) :=
    affinePointsT2Space S.toGrp (CommAlgCat.of k k)
  have : LocallyCompactSpace (Lie.AffinePoints S.toGrp k) :=
    affinePointsLocallyCompactSpace S.toGrp (CommAlgCat.of k k)
  have : IsTopologicalGroup (Lie.AffinePoints S.toGrp k) :=
    affinePointsIsTopologicalGroup S.toGrp (CommAlgCat.of k k)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact B.double_cover_of_open B.isOpenQuotientMap_forgetLift

end Langlands.Endoscopy.Cover
