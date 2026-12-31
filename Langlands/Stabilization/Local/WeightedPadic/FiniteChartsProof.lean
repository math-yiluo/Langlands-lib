import Langlands.Stabilization.Local.WeightedPadic.FiniteChartGeometry
import Langlands.GroupScheme.Rational.SemistandardSpectralFinitenessProof
import Langlands.Representation.Exponents.DynamicLeviNormalizer
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer

/-! # Finitely many measured parabolic charts for twisted inducing families -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {C D : Chart X}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G}

namespace Chart

private def fiber (p : SemistandardSpectralIndex i) : Set (Chart X) :=
  {C | Positioned i C ∧ SubgroupFunctor.range C.incl = p.levi ∧
    SubgroupFunctor.range (C.Q.L.radical ≫ C.Q.L.incl) = p.radical}

private theorem mem_fiber (h : Positioned i C) :
    ∃ p : SemistandardSpectralIndex i, C ∈ fiber p := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨SubgroupFunctor.range C.Q.L.incl, SubgroupFunctor.range C.incl,
    SubgroupFunctor.range (C.Q.L.radical ≫ C.Q.L.incl), ?_, ?_⟩, ⟨f, hf⟩, rfl, rfl⟩
  · intro Y y hy
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    exact SubgroupFunctor.mem_range.mpr ⟨x ≫ f.hom.hom, by
      rw [Category.assoc, ← Grp.comp_hom_hom, hf]⟩
  · obtain ⟨ψ, hP, hM⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
      parabolicDynamic dynamicGeometricUnipotentRadical X.D.reductive
      C.Q.L.parabolic C.Q.L.rational
    have hU := Dynamic.range_comp_radical_eq_unipotent_of_reductive X.D.reductive ψ
      C.Q.L.incl ⟨C.Q.L.parabolic.isClosedSubgroup.mono_overHom, hP⟩
      C.Q.L.radical C.Q.L.unipotent.1
    rw [incl, hP, hM, hU]
    exact Dynamic.isParabolicWithLeviAndRadical_of_structural parabolicDynamic
      dynamicCentralizerReductive dynamicGeometricUnipotentRadical X.D.reductive ψ

private theorem represents (C : Chart X) :
    (SubgroupFunctor.range C.incl).IsRepresentedBy C.incl :=
  ⟨(C.Q.L.rational.isClosedSubgroup.comp C.Q.L.parabolic.isClosedSubgroup).mono_overHom, rfl⟩

private theorem identify (h : SubgroupFunctor.range C.incl = SubgroupFunctor.range D.incl) :
    ∃ e : D.N.G ≅ C.N.G, e.hom ≫ C.incl = D.incl := by
  have hd : (SubgroupFunctor.range C.incl).IsRepresentedBy D.incl := h.symm ▸ D.represents
  exact ⟨hd.isoOfIsRepresentedBy C.represents, hd.isoOfIsRepresentedBy_hom_comp C.represents⟩

private theorem square (C : Chart X) :
    C.N.α.hom ≫ C.incl = C.incl ≫ (adjointAt X.α C.Q.L.z).hom := C.Q.L.twist

/-- Ratios of origins for a fixed Levi belong to its scheme-theoretic normalizer. -/
private theorem normalizes (h : SubgroupFunctor.range C.incl = SubgroupFunctor.range D.incl) :
    ∃ φ : C.N.G ≅ C.N.G,
      φ.hom ≫ C.incl = C.incl ≫ (X.G.innerIso (C.Q.L.z * D.Q.L.z⁻¹)).hom := by
  obtain ⟨e, he⟩ := identify h
  have hi : D.N.α.inv ≫ D.incl = D.incl ≫ (adjointAt X.α D.Q.L.z).inv := by
    apply (cancel_epi D.N.α.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, D.square, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  refine ⟨e.symm ≪≫ D.N.α.symm ≪≫ e ≪≫ C.N.α, ?_⟩
  have he' : e.inv ≫ D.incl = C.incl := by rw [← he, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc e.inv _ C.incl, Category.assoc D.N.α.inv _ C.incl,
    Category.assoc e.hom C.N.α.hom, C.square, ← Category.assoc e.hom C.incl, he,
    ← Category.assoc D.N.α.inv D.incl, hi, Category.assoc D.incl,
    ← Category.assoc e.inv D.incl, he']
  simp only [adjointAt, Iso.trans_hom, Iso.trans_inv, innerIso_mul_hom,
    innerIso_inv_hom, Category.assoc, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 600000 in
private theorem sameOriginClass (h : SubgroupFunctor.range C.incl = SubgroupFunctor.range D.incl)
    (hU : SubgroupFunctor.range (C.Q.L.radical ≫ C.Q.L.incl) =
      SubgroupFunctor.range (D.Q.L.radical ≫ D.Q.L.incl))
    (hz : D.Q.L.z * C.Q.L.z⁻¹ ∈ (rationalPoints.map C.incl).range) :
    Nonempty (ChartMove C D) := by
  obtain ⟨e, he⟩ := identify h
  obtain ⟨b, hb⟩ := hz
  have hz' : D.Q.L.z = rationalPoints.map C.incl b * C.Q.L.z := by
    rw [hb, inv_mul_cancel_right]
  have hu : C.Q.L.chart.U = D.Q.L.chart.U := by
    rw [C.Q.L.range, D.Q.L.range]
    exact congrArg (fun H : SubgroupFunctor X.G => H.carrier (Over.mk (𝟙 _))) hU
  refine ⟨⟨e, 1, b, ?_, ?_, ?_, ?_⟩⟩
  · intro m
    rw [one_mul, inv_one, mul_one, C.Q.L.points, D.Q.L.points]
    change rationalPoints.map C.incl (rationalPoints.map e.hom m) = rationalPoints.map D.incl m
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, he]
  · intro u
    rw [one_mul, inv_one, mul_one, hu]
  · rw [C.Q.L.origin, C.Q.L.points, map_one, one_mul, inv_one, mul_one, hz']
  · apply C.represents.hom_ext
    have htw : (adjointAt C.N.α b).hom ≫ C.incl =
        C.incl ≫ (adjointAt X.α D.Q.L.z).hom := by
      change (C.N.α.hom ≫ (C.N.G.innerIso b).hom) ≫ C.incl = _
      rw [Category.assoc, innerIso_hom_comp, ← Category.assoc C.N.α.hom C.incl,
        C.square, hz']
      simp only [adjointAt, Iso.trans_hom, rationalPoints.map_apply, innerIso_mul_hom,
        Category.assoc]
    rw [Category.assoc, he, D.square, Category.assoc e.hom, htw,
      ← Category.assoc e.hom C.incl, he]

/-- A finite choice of positioned representatives covering a set of charts by moves. -/
private def Covered (i : T.toGrp ⟶ X.G) (s : Set (Chart X)) : Prop :=
  ∃ t : Set (Chart X), t.Finite ∧ (∀ D ∈ t, Positioned i D) ∧
    ∀ C ∈ s, ∃ D ∈ t, Nonempty (ChartMove C D)

private theorem covered_empty {s : Set (Chart X)} (hs : ¬ s.Nonempty) : Covered i s :=
  ⟨∅, Set.finite_empty, fun _ h => False.elim h, fun C h => False.elim (hs ⟨C, h⟩)⟩

private theorem covered_union {s : Set (Chart X)} {J : Type*} [Finite J]
    (f : J → Set (Chart X)) (hs : ∀ C ∈ s, ∃ j, C ∈ f j)
    (hf : ∀ j, Covered i (f j)) : Covered i s := by
  unfold Covered at hf
  choose t ht hp hm using hf
  refine ⟨⋃ j, t j, Set.finite_iUnion ht, ?_, ?_⟩
  · intro D hD
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hD
    exact hp j D hj
  · intro C hC
    obtain ⟨j, hj⟩ := hs C hC
    obtain ⟨D, hD, h⟩ := hm j C hj
    exact ⟨D, Set.mem_iUnion.mpr ⟨j, hD⟩, h⟩

private def originClass (p : SemistandardSpectralIndex i) (E : Chart X)
    (g : rationalPoints X.G) : Set (Chart X) :=
  {C | C ∈ fiber p ∧ ∃ m, E.Q.L.z * C.Q.L.z⁻¹ = g * rationalPoints.map E.incl m}

private theorem covered_class (p : SemistandardSpectralIndex i) (E : Chart X)
    (hE : E ∈ fiber p) (g : rationalPoints X.G) : Covered i (originClass p E g) := by
  by_cases hs : (originClass p E g).Nonempty
  · obtain ⟨D, hD, d, hd⟩ := hs
    refine ⟨{D}, Set.finite_singleton _, ?_, ?_⟩
    · rintro _ rfl
      exact hD.1
    · rintro C ⟨hC, c, hc⟩
      refine ⟨D, Set.mem_singleton _, sameOriginClass (hC.2.1.trans hD.2.1.symm)
        (hC.2.2.trans hD.2.2.symm) ?_⟩
      have hr : (rationalPoints.map C.incl).range = (rationalPoints.map E.incl).range :=
        congrArg (fun H : SubgroupFunctor X.G => H.carrier (Over.mk (𝟙 _)))
          (hC.2.1.trans hE.2.1.symm)
      rw [hr]
      refine ⟨d⁻¹ * c, ?_⟩
      calc
        _ = (g * rationalPoints.map E.incl d)⁻¹ * (g * rationalPoints.map E.incl c) := by
          rw [map_mul, map_inv]; group
        _ = D.Q.L.z * C.Q.L.z⁻¹ := by rw [← hd, ← hc]; group
  · exact covered_empty hs

set_option maxHeartbeats 600000 in
private theorem covered_fiber (p : SemistandardSpectralIndex i) : Covered i (fiber p) := by
  by_cases hs : (fiber p).Nonempty
  · obtain ⟨E, hE⟩ := hs
    obtain ⟨ψ, _, _, hp⟩ := E.Q.L.exists_invariantCocharacter
    obtain ⟨n, t, _, ht⟩ := E.Q.L.rational.exists_finite_normalizer_representatives_of_dynamicParabolic
      X.D.reductive E.Q.L.parabolic (ψ ≫ E.incl) hp
    refine covered_union (fun j => originClass p E (t j)) ?_ (fun j => covered_class p E hE (t j))
    intro C hC
    obtain ⟨φ, hφ⟩ := normalizes (hE.2.1.trans hC.2.1.symm)
    obtain ⟨j, m, hm⟩ := ht (E.Q.L.z * C.Q.L.z⁻¹) φ hφ
    exact ⟨j, hC, m, hm⟩
  · exact covered_empty hs

private theorem covered_positioned (hi : IsMaximalSplitTorus i) :
    Covered i {C | Positioned i C} := by
  let : Finite (SemistandardSpectralIndex i) :=
    semistandardSpectralFiniteness F X.G X.D.reductive T i hi
  exact covered_union (fiber (i := i)) (fun _ h => mem_fiber h) covered_fiber

end Chart

/-- A single finite list of charts suffices, uniformly in all the inducing series. -/
theorem finiteCharts : FiniteCharts.{u} := by
  intro F _ _ _ _ _ X hX
  obtain ⟨T, i, hi⟩ := exists_maximalSplitTorus X.G
  obtain ⟨s, hs, hp, hm⟩ := Chart.covered_positioned hi
  let := hs.fintype
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, fun j => (e.symm j).val,
    ⟨T, i, hi, fun j => hp _ (e.symm j).property⟩, ?_⟩
  intro C S
  obtain ⟨E, hE, ⟨a⟩⟩ := C.position hi
  obtain ⟨D, hD, ⟨d⟩⟩ := hm E hE
  refine ⟨e ⟨D, hD⟩, ?_⟩
  have m : ChartMove C (e.symm (e ⟨D, hD⟩)).val := by
    rw [e.symm_apply_apply]
    exact a.after d
  obtain ⟨R, hR⟩ := m.transport S hX
  exact ⟨R, m.dimension, hR⟩

end Langlands.Stabilization.Local.WeightedPadic.Generation
