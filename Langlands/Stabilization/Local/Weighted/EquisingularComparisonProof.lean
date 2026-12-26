import Langlands.Stabilization.Local.Weighted.EquisingularComparisonStatement
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof
import Langlands.Endoscopy.GeometricTransfer.CentralTranslation
import Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter

/-! # Detection by central perturbation and extension to equisingular classes -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private genericRegular goodParameter uncountableParameters from
  Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation
open private shiftReps from Langlands.Endoscopy.SimultaneousTransfer.StableSeparation

namespace Equisingular

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}

open private row_eq from
  Langlands.Stabilization.Local.Weighted.SourceStabilityProof

private theorem same_sum (R : StableSource M) (p : Regular M.α)
    (T : StableRepresentatives M.α p) (f : SchwartzBruhat (rationalPoints M.G)) :
    ∑ t ∈ (R.classes p).reps, M.tests.orbital t f = ∑ r ∈ T.reps, M.tests.orbital r f := by
  let A := R.classes p
  let B := rationalTwist M.α
  choose r hr x hx using fun t ht => T.covers _ (A.stable t ht)
  refine Finset.sum_bij r hr ?_ ?_ ?_
  · intro t ht u hu he
    apply A.unique _ ht _ hu ((x t ht)⁻¹ * x u hu)
    have rev : B.conj (x t ht)⁻¹ t.val = (r t ht).val := by
      rw [← hx t ht, ← B.conj_mul, mul_inv_cancel]
      exact (B.centralizer _).one_mem
    rw [TwistedSpace.conj_mul, rev, he, hx u hu]
  · intro s hs
    obtain ⟨t, ht, y, hy⟩ := A.covers _ (T.stable s hs)
    refine ⟨t, ht, T.unique _ (hr t ht) _ hs (x t ht * y) ?_⟩
    rw [TwistedSpace.conj_mul, hx, hy]
  · intro t ht
    have h := (Source.index_normalized_conj R.coherent orbitalCharacter M.d _ _ _ (hx t ht)).2
    simp only [R.trivial, MonoidHom.one_apply, inv_one, Units.val_one, one_smul] at h
    exact LinearMap.congr_fun h f

private theorem subgroup_id {G : Type*} [Group G] [TopologicalSpace G]
    {H K : Subgroup G} (h : H = K) : ∃ e : H ≃ₜ* K, ∀ a, (e a).val = a.val := by
  subst K
  exact ⟨ContinuousMulEquiv.refl _, fun _ => rfl⟩

private theorem central_measures (R : StableSource M) (z : centralPoints M.G) :
    CentralTranslation.Measures M z := by
  intro p
  let q := CentralTranslation.regular M.α z p
  have he := (M.D.model q).represents
  change (endomorphismFixedSubgroup (adjointAt M.α (z.val * p.val)).hom).IsRepresentedBy
    (M.D.model q).i at he
  rw [adjointAt_mul_of_mem_center M.α z.property] at he
  obtain ⟨e, h⟩ := subgroup_id (neutralPoints_eq_of_isRepresentedBy (M.D.model p).represents he)
  exact ⟨e, h, R.tori p q e 1 fun a => by rw [h, inv_one, one_mul, mul_one]⟩

private theorem shift_row (R : StableSource M) (p : Regular M.α) (z : centralPoints M.G)
    (f : SchwartzBruhat (rationalPoints M.G)) (hf : ∀ x, f (z.val * x) = f x) :
    stableRow M.tests (sourceRows M R) (CentralTranslation.regular M.α z p) (M.tests.classOf f) =
    stableRow M.tests (sourceRows M R) p (M.tests.classOf f) := by
  have h : CentralTranslation.source M z f = f := Subtype.ext (funext hf)
  let q := CentralTranslation.regular M.α z p
  erw [row_eq, row_eq, LinearMap.sum_apply, LinearMap.sum_apply]
  change ∑ r ∈ (R.classes q).reps, M.tests.orbital r f = ∑ r ∈ (R.classes p).reps, M.tests.orbital r f
  rw [same_sum R q (shiftReps z.property (R.classes p)) f]
  change ∑ r ∈ (R.classes p).reps.map (CentralTranslation.regular M.α z), M.tests.orbital r f = _
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [CentralTranslation.source_orbital (central_measures R z), h]

variable [CharZero F]

/-- A central perturbation may be chosen to preserve the test and place
its regular stable orbital sum on the ambient-regular locus. -/
theorem stable_detect (L : SourceLevi X M) (R : StableSource M) (f : M.tests.Q)
    (hf : ∀ p ∈ L.L.regular, stableRow M.tests (sourceRows M R) p f = 0) :
    f ∈ stableKernel M.tests (sourceRows M R) := by
  obtain ⟨a, rfl⟩ := M.tests.kernel.mkQ_surjective f
  let b : SchwartzBruhat (rationalPoints M.G) := a
  rw [stableKernel, Submodule.mem_iInf]
  intro p
  change stableRow M.tests (sourceRows M R) p (M.tests.classOf b) = 0
  obtain ⟨ψ, hc, hg⟩ := genericRegular L.L p
  obtain ⟨t, ht, hv⟩ := goodParameter uncountableParameters (rationalPoints.map ψ) b hg
  let z : centralPoints M.G := ⟨rationalPoints.map ψ t, hc _ t⟩
  exact (shift_row R p z b hv).symm.trans (hf _ ht)

theorem stable_regular (L : SourceLevi X M) (R : StableSource M) (p : Regular M.α)
    (hp : p ∈ L.L.regular) : stableRow M.tests (sourceRows M R) p ∈
      regularGeom L ⊓ stableDual M.tests (sourceRows M R) := by
  refine ⟨?_, ((sourceStabilityLaws M M).2.1 R p).1.2⟩
  rw [row_eq]
  apply Submodule.sum_mem
  intro r hr
  have h : r ∈ L.L.regular :=
    ((L.L.corresponds_regular ⟨p, hp⟩).image r.val ⟨r.property, (R.classes p).stable r hr⟩).1
  exact ((sourceStabilityLaws M X).1 L).2 ⟨r, h⟩

variable {O : Set (rationalPoints M.G)} {st : Bool}

private def meet (U V : RowNeighborhood M O st) : RowNeighborhood M O st where
  carrier := U.carrier ∩ V.carrier
  clopen := U.clopen.inter V.clopen
  saturated x p := and_congr (U.saturated x p) (V.saturated x p)
  contains := Set.subset_inter U.contains V.contains
  stable h p q e := and_congr (U.stable h p q e) (V.stable h p q e)

omit [CharZero F] in
private theorem cut_support (U : RowNeighborhood M O st) (f : M.tests.Q) {T : Dist M.tests}
    (h : T ∈ sourceOver M O) : T (U.toOrbitCut.project M.d f) = T f := by
  obtain ⟨a, rfl⟩ := M.tests.kernel.mkQ_surjective f
  let b : SchwartzBruhat (rationalPoints M.G) := a
  change T (M.tests.classOf (U.toOrbitCut.cut b)) = T (M.tests.classOf b)
  erw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply h.2
  intro x hx
  change U.carrier.indicator b x - b x = 0
  exact sub_eq_zero.mpr (Set.indicator_of_mem (U.contains hx) b)

omit [CharZero F] in
private theorem cut_row (U : RowNeighborhood M O true) (R : StableSource M)
    (p : Regular M.α) (f : M.tests.Q) :
    stableRow M.tests (sourceRows M R) p (U.toOrbitCut.project M.d f) =
      if p.val ∈ U.carrier then stableRow M.tests (sourceRows M R) p f else 0 := by
  erw [row_eq, LinearMap.sum_apply, LinearMap.sum_apply]
  split
  · next hp =>
    refine Finset.sum_congr rfl fun r hr => ?_
    exact (U.toOrbitCut.eval M.d r f).trans (ite_eq_left ((U.stable rfl p r
      ((R.classes p).stable r hr)).mp hp))
  · next hp =>
    apply Finset.sum_eq_zero
    intro r hr
    exact (U.toOrbitCut.eval M.d r f).trans (ite_eq_right (mt (U.stable rfl p r
      ((R.classes p).stable r hr)).mpr hp))

private theorem cut_invariant_zero (L : SourceLevi X M) (U : RowNeighborhood M O false)
    (f : M.tests.Q) (h : ∀ p ∈ L.L.regular, p.val ∈ U.carrier → M.tests.eval p f = 0) :
    U.toOrbitCut.project M.d f = 0 := by
  obtain ⟨a, ha⟩ := M.tests.kernel.mkQ_surjective (U.toOrbitCut.project M.d f)
  rw [← ha]
  change M.tests.classOf a = 0
  apply (LinearMap.mem_ker (f := M.tests.classOf)).mp
  rw [Tests.ker_classOf]
  refine leviSeparation X.G M.G X.α M.α L.L M.D M.d a ?_
  intro p
  change M.tests.eval p.val (M.tests.kernel.mkQ a) = 0
  rw [ha]
  refine (U.toOrbitCut.eval M.d p.val f).trans ?_
  split
  · next hp => exact h p.val p.property hp
  · rfl

omit [CharZero F] in
private theorem lift_rows (L : SourceLevi X M) {r : Regular M.α → Dist M.tests}
    {g : Dist M.tests →ₗ[ℂ] Dist M.tests} (hg : OrdinaryOnRows L st O r g)
    (U : RowNeighborhood M O st) (T : Dist M.tests)
    (h : ∀ V : RowNeighborhood M O st, ∀ f : M.tests.Q,
      (∀ p ∈ L.L.regular, p.val ∈ V.carrier → r p f = 0) → T f = 0) :
    T ∈ (nearbySpan L r U).map g := by
  let H := (nearbySpan L r U).map g
  let : FiniteDimensional ℂ (LinearMap.range g) := hg.2.1
  let : FiniteDimensional ℂ H := Submodule.finiteDimensional_of_le
    (show H ≤ LinearMap.range g from LinearMap.map_le_range)
  apply (Subspace.dualCoannihilator_dualAnnihilator_eq (W := H)).le
  apply (Submodule.mem_dualAnnihilator T).mpr
  intro f hf
  obtain ⟨V, hv⟩ := hg.2.2 f
  apply h (meet U V) f
  intro p hp hUV
  rw [← hv p hp hUV.2]
  exact (Submodule.mem_dualCoannihilator f).mp hf _
    ⟨r p, Submodule.subset_span ⟨p, ⟨hp, hUV.1⟩, rfl⟩, rfl⟩

theorem lift_invariant (L : SourceLevi X M) {g : Dist M.tests →ₗ[ℂ] Dist M.tests}
    (hg : OrdinaryOnRows L false O M.tests.eval g) (U : RowNeighborhood M O false) :
    sourceOver M O ≤ (nearbySpan L M.tests.eval U).map g := by
  intro T hT
  apply lift_rows L hg U
  intro V f h
  rw [← cut_support V f hT, cut_invariant_zero L V f h, map_zero]

theorem lift_stable (L : SourceLevi X M) (R : StableSource M)
    {g : Dist M.tests →ₗ[ℂ] Dist M.tests}
    (hg : OrdinaryOnRows L true O (stableRow M.tests (sourceRows M R)) g)
    (U : RowNeighborhood M O true) : sourceOver M O ⊓ stableDual M.tests (sourceRows M R) ≤
      (nearbySpan L (stableRow M.tests (sourceRows M R)) U).map g := by
  intro T hT
  apply lift_rows L hg U
  intro V f h
  rw [← cut_support V f hT.1]
  apply (Submodule.mem_dualAnnihilator T).mp hT.2
  apply stable_detect L R
  intro p hp
  rw [cut_row]
  split
  · next hu => exact h p hp hu
  · rfl

omit [CharZero F] in
private theorem on_span (L : SourceLevi X M) (r : Regular M.α → Dist M.tests)
    (U : RowNeighborhood M O st) (g : Dist M.tests →ₗ[ℂ] Dist M.tests)
    (I : Dist M.tests →ₗ[ℂ] Dist X.tests) (f : X.tests.Q)
    (h : ∀ p ∈ L.L.regular, p.val ∈ U.carrier → I (g (r p)) f = 0) :
    ∀ T ∈ (nearbySpan L r U).map g, I T f = 0 := by
  let E := (Module.Dual.eval ℂ X.tests.Q f).comp (I.comp g)
  have hle : nearbySpan L r U ≤ LinearMap.ker E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, ⟨hp, hu⟩, rfl⟩
    exact h p hp hu
  rintro _ ⟨T, hT, rfl⟩
  exact hle hT

private theorem compare (L : SourceLevi X M) (I J : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (hex : EquisingularExpansion L false M.tests.eval {I, J})
    (h : MeasuredAgreement M X (regularGeom L) I J) (ho : EquisingularClass L false O) :
    MeasuredAgreement M X (sourceOver M O) I J := by
  obtain ⟨g, hg, hrows⟩ := hex O ho
  rw [((sourceStabilityLaws M X).2.2 _ _).1] at h ⊢
  intro T hT
  apply LinearMap.ext
  intro f
  obtain ⟨U, hu⟩ := hrows I (Set.mem_insert _ _) f
  obtain ⟨V, hv⟩ := hrows J (Set.mem_insert_of_mem _ (Set.mem_singleton J)) f
  apply sub_eq_zero.mp
  refine on_span L M.tests.eval (meet U V) g (I - J) f ?_ T
    (lift_invariant L hg (meet U V) hT)
  intro p hp hpUV
  change I (g (M.tests.eval p)) f - J (g (M.tests.eval p)) f = 0
  rw [← hu p hp hpUV.1, ← hv p hp hpUV.2,
    h _ (((sourceStabilityLaws M X).1 L).2 ⟨p, hp⟩), sub_self]

private theorem stable (L : SourceLevi X M) (R : StableSource M) (A : StableSource X)
    (I : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (hex : EquisingularExpansion L true (stableRow M.tests (sourceRows M R)) {I})
    (h : MeasuredStability M X A (regularGeom L ⊓ stableDual M.tests (sourceRows M R)) I)
    (ho : EquisingularClass L true O) :
    MeasuredStability M X A (sourceOver M O ⊓ stableDual M.tests (sourceRows M R)) I := by
  obtain ⟨g, hg, hrows⟩ := hex O ho
  rw [((sourceStabilityLaws M X).2.2 _ _).2] at h ⊢
  intro T hT
  apply (Submodule.mem_dualAnnihilator (I T)).mpr
  intro f hf
  obtain ⟨U, hu⟩ := hrows I (Set.mem_singleton I) f
  refine on_span L _ U g I f ?_ T (lift_stable L R hg U hT)
  intro p hp hpU
  rw [← hu p hp hpU]
  exact (Submodule.mem_dualAnnihilator _).mp (h _ (stable_regular L R p hp)) f hf

end Equisingular

open Equisingular in
theorem equisingularComparisonLaws : EquisingularComparisonLaws := by
  intro F _ _ _ _ _ X M L
  refine ⟨stable_detect L, fun O g => ⟨lift_invariant L, fun R => lift_stable L R⟩,
    fun t => ⟨?_, ?_⟩⟩
  · intro C hex h O ho
    exact Equisingular.compare L _ _ hex h ho
  · intro S B hex h O ho
    exact Equisingular.stable L S.levi S.ambient _ hex h ho

end Langlands.Stabilization.Local.Weighted
