import Langlands.Endoscopy.CoTempered.RationalRealization

/-! # Normalized functors on a concrete group in a rational chart -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Pointwise
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep

universe u v w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

namespace RationalRealization

section Equivalence
variable {H : Type u} [Group H] [TopologicalSpace H]

/-- Transport a semidirect decomposition by taking inverse images. -/
theorem comap_decomposition {P M U : Subgroup H} (h : IsSemidirectDecomposition P M U)
    (e : G ≃ₜ* H) : IsSemidirectDecomposition (P.comap e.toMonoidHom)
      (M.comap e.toMonoidHom) (U.comap e.toMonoidHom) := by
  refine ⟨Subgroup.comap_mono h.levi_le, Subgroup.comap_mono h.unipotent_le,
    (Subgroup.comap_mono h.le_normalizer).trans (U.le_normalizer_comap _),
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · rw [Subgroup.disjoint_def]
    intro y hm hu
    have hy : (⟨e y.val, y.property⟩ : P) = 1 :=
      Subgroup.disjoint_def.mp h.isComplement'.disjoint hm hu
    apply Subtype.ext
    apply e.injective
    exact (congrArg Subtype.val hy).trans (map_one e).symm
  · refine Set.eq_univ_of_forall fun y => ?_
    let m := h.projection ⟨e y.val, y.property⟩
    have hm : e.symm m.val ∈ M.comap e.toMonoidHom := by
      change e (e.symm m.val) ∈ M
      rw [e.apply_symm_apply]
      exact m.property
    have hu : (e.symm m.val)⁻¹ * y.val ∈ U.comap e.toMonoidHom := by
      change e ((e.symm m.val)⁻¹ * y.val) ∈ U
      rw [map_mul, map_inv, e.apply_symm_apply]
      exact h.projection_inv_mul_mem ⟨e y.val, y.property⟩
    refine Set.mem_mul.mpr ⟨⟨_, Subgroup.comap_mono h.levi_le hm⟩, hm,
      ⟨_, Subgroup.comap_mono h.unipotent_le hu⟩, hu, ?_⟩
    exact Subtype.ext (mul_inv_cancel_left _ _)

/-- The inverse of the conjugating action removes an inner change of chart. -/
def innerIso (e : H ≃ₜ* G) (e' : H ≃ₜ* G) (x : H)
    (hx : ∀ y, e' y = e (x * y * x⁻¹)) (π : SmoothRep.{0,u,v} ℂ G) :
    pullback e' π ≅ pullback e π :=
  mkIso {
    toLinearMap := π.representation (e x⁻¹)
    isIntertwining' := fun y => by
      change π.representation (e x⁻¹) * π.representation (e' y) =
        π.representation (e y) * π.representation (e x⁻¹)
      rw [hx, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_left]
    invFun := π.representation (e x)
    left_inv := fun v => by
      have h : π.representation (e x) * π.representation (e x⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
      exact LinearMap.congr_fun h v
    right_inv := fun v => by
      have h : π.representation (e x⁻¹) * π.representation (e x) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
      exact LinearMap.congr_fun h v }

/-- Exactness and length can be checked after pullback along the output isomorphism. -/
private theorem reflect {K : Type u} [Group K] [TopologicalSpace K]
    (Φ : SmoothRep.{0,u,v} ℂ K ⥤ SmoothRep.{0,u,w} ℂ G) (e : H ≃ₜ* G)
    (h : PreservesFiniteLength (Φ ⋙ pullbackFunctor e))
    (h' : PreservesFiniteLengthShortExact (Φ ⋙ pullbackFunctor e)) :
    PreservesFiniteLength Φ ∧ PreservesFiniteLengthShortExact Φ := by
  refine ⟨fun A hA => (FiniteLengthAssembly.finiteLength_comp_surjective_iff
    (Φ.obj A).representation e.toMonoidHom e.surjective).mpr (h A hA), ?_⟩
  intro A B C f g ha hb hc hex
  exact h' f g ha hb hc hex

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace H] [NonarchimedeanGroup H]

/-- Transfer both finite-length and exactness properties along the natural isomorphisms. -/
theorem finite_of_equiv {P M U : Subgroup G} {Q N V : Subgroup H}
    (h : IsSemidirectDecomposition P M U) (h' : IsSemidirectDecomposition Q N V)
    (e : H ≃ₜ* G) (hp : ∀ y, y ∈ Q ↔ e y ∈ P) (hm : ∀ y, y ∈ N ↔ e y ∈ M)
    (hu : ∀ y, y ∈ V ↔ e y ∈ U) (hc : IsClosed (U : Set G)) (hc' : IsClosed (V : Set H))
    (hfl : ParabolicFiniteLength.{u,v} h' hc') : ParabolicFiniteLength.{u,v} h hc := by
  let eM := GroupTransport.subgroupEquiv e hm
  have i := GroupTransport.inductionIso.{u,v} h h' e hp hm hu hc hc'
  have j := GroupTransport.jacquetIso.{u,v} h h' e hm hu hc hc'
  have hi := reflect _ e ((pullbackFunctor_preservesFiniteLength eM).comp hfl.1 |>.of_iso i.symm)
    ((PreservesFiniteLengthShortExact.comp (pullbackFunctor_preservesFiniteLength eM)
      (pullbackFunctor_preservesShortExact eM) hfl.2.1).of_iso i.symm)
  have hj := reflect _ eM ((pullbackFunctor_preservesFiniteLength e).comp hfl.2.2.1 |>.of_iso j.symm)
    ((PreservesFiniteLengthShortExact.comp (pullbackFunctor_preservesFiniteLength e)
      (pullbackFunctor_preservesShortExact e) hfl.2.2.2).of_iso j.symm)
  exact ⟨hi.1, hi.2, hj⟩
end Equivalence

variable (D : RationalRealization F G)

abbrev standardP (I : Finset D.chart.Roots) :=
  (parabolic D.chart.i D.chart.ν I).comap D.equiv.symm.toMonoidHom
abbrev standardM (I : Finset D.chart.Roots) :=
  (levi D.chart.i D.chart.ν I).comap D.equiv.symm.toMonoidHom
abbrev standardU (I : Finset D.chart.Roots) :=
  (unipotent D.chart.i D.chart.ν I).comap D.equiv.symm.toMonoidHom

abbrev rationalDecomp (I : Finset D.chart.Roots) :=
  isSemidirectDecomposition_of_standardCocharacterStatement D.chart.i D.chart.ν
    standardCocharacter D.chart.reductive D.chart.maximal D.chart.generic I
abbrev rationalClosed (I : Finset D.chart.Roots) :=
  canonicalStandardUnipotent_isClosed D.chart.reductive D.chart.i D.chart.ν
    D.chart.maximal D.chart.generic I

theorem standardDecomp (I : Finset D.chart.Roots) :
    IsSemidirectDecomposition (D.standardP I) (D.standardM I) (D.standardU I) :=
  comap_decomposition (D.rationalDecomp I) D.equiv.symm

theorem standardClosed (I : Finset D.chart.Roots) : IsClosed (D.standardU I : Set G) :=
  (D.rationalClosed I).preimage D.equiv.symm.continuous

theorem mem_standard (S : Subgroup D.chart.X) (y : D.chart.X) :
    y ∈ S ↔ D.equiv y ∈ S.comap D.equiv.symm.toMonoidHom := by
  change y ∈ S ↔ D.equiv.symm (D.equiv y) ∈ S
  rw [D.equiv.symm_apply_apply]

abbrev leviEquiv (I : Finset D.chart.Roots) :=
  GroupTransport.subgroupEquiv D.equiv (D.mem_standard (levi D.chart.i D.chart.ν I))

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

theorem standardFinite (I : Finset D.chart.Roots) :
    ParabolicFiniteLength.{u,max (u+1) v} (D.standardDecomp I) (D.standardClosed I) :=
  finite_of_equiv (D.standardDecomp I) (D.rationalDecomp I) D.equiv
    (D.mem_standard _) (D.mem_standard _) (D.mem_standard _) (D.standardClosed I)
    (D.rationalClosed I) (canonicalStandardParabolicFiniteLength.{u,v} D.chart.reductive
      D.chart.i D.chart.ν D.chart.maximal D.chart.generic dynamicInductionFiniteLength
      dynamicJacquetFiniteLength I)

/-- The alternating operator on the concrete group, computed by its actual standard triples. -/
abbrev concreteOp := alternatingOperator.{u,u,max (u+1) v} D.standardP D.standardM D.standardU
  D.standardDecomp D.standardClosed D.standardFinite

/-- The natural isomorphism on arbitrary standard Jacquet functors. -/
def jacquetIso (I : Finset D.chart.Roots) :=
  GroupTransport.jacquetIso.{u,v} (D.standardDecomp I) (D.rationalDecomp I) D.equiv
    (D.mem_standard _) (D.mem_standard _) (D.standardClosed I) (D.rationalClosed I)

/-- The natural isomorphism on arbitrary standard induction functors. -/
def inductionIso (I : Finset D.chart.Roots) :=
  GroupTransport.inductionIso.{u,v} (D.standardDecomp I) (D.rationalDecomp I) D.equiv
    (D.mem_standard _) (D.mem_standard _) (D.mem_standard _) (D.standardClosed I) (D.rationalClosed I)

end RationalRealization
end Langlands.Endoscopy.CoTempered
