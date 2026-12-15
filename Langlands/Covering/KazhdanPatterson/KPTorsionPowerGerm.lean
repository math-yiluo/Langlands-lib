import Langlands.Covering.KazhdanPatterson.KPCoverPowerTransfer

/-! # Transfer germs at roots of the identity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Set Filter _root_.Topology HarmonicAnalysis UnitConjugation
open NormalizedTwoCocycle.Extension (projection)
open _root_.Algebra Module _root_.Polynomial

attribute [local instance] trivialCoefficientAction

/-- At a root of unity the centralizer is cut out directly by the cyclic
projectors. This descent needs no degree bound on the algebra. -/
theorem kpTorsionCentralizer_induction {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {n : ℕ} {ζ : F} (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0)
    {s : R} (hs : s ^ n = 1) (P : Subalgebra F R → Prop)
    (base : P (Subalgebra.centralizer F ({s ^ n} : Set R)))
    (step : ∀ (T : Subalgebra F R) (a : T), IsIdempotentElem a → P T →
      P (kpCentralizerStep T a)) : P (Subalgebra.centralizer F ({s} : Set R)) := by
  let S := Subalgebra.centralizer F ({s ^ n} : Set R)
  let e := fun i : Fin n => kpCyclicProjector ζ s i
  obtain ⟨_,hi,ho,hiff⟩ := kpCyclicProjector_spec hζ hn hs
  have he (i) : e i ∈ S := by
    unfold S
    rw [mem_centralizer_singleton_iff, hs, one_mul, mul_one]
  have hc (i j) : Commute (e i) (e j) := by
    by_cases h : i = j
    · subst j; exact Commute.refl _
    exact (ho i j h).trans (ho j i (Ne.symm h)).symm
  have h : Subalgebra.centralizer F ({s} : Set R) = S ⊓ Subalgebra.centralizer F (range e) := by
    ext b
    change b ∈ Subalgebra.centralizer F ({s} : Set R) ↔ b ∈ S ∧ b ∈ Subalgebra.centralizer F (range e)
    unfold S
    rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff, hs, one_mul, mul_one,
      and_iff_right rfl, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
    simpa only [e, Commute, SemiconjBy, eq_comm] using hiff b
  rw [h]
  exact kpJointCentralizer_induction S e he hi hc P base step

/-- Simultaneous orbital transfer near an `n`th root of one for a lift that
has a limit over the identity along the regular power locus. -/
def KPTorsionPowerGermStatement : Prop :=
  ∀ {F R A : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Ring R] [Algebra F R] [FiniteDimensional F R]
    [TopologicalSpace R] [IsModuleTopology F R] [IsTopologicalRing R] [Nontrivial R]
    [IsSemisimpleRing R] [MeasurableSpace Rˣ] [BorelSpace Rˣ] [CommGroup A]
    {τ : CentralTwoCocycle Rˣ A} (D : LocalSplitData (projection τ))
    {n : ℕ} {ζ : F}, IsPrimitiveRoot ζ n → (n : F) ≠ 0 →
    (∀ a : A, a ^ n = 1) → ∀ s : Rˣ, s ^ n = 1 →
    letI := D.topology
    ∀ (μ : Measure Rˣ) [μ.IsHaarMeasure] (p : Rˣ → τ.Extension),
    (∀ z, projection τ (p z) = z ^ n) →
    (∃ y, projection τ y = 1 ∧ Tendsto p (𝓝[{z : Rˣ | z.val ^ n ∈ regularSet F R}] s) (𝓝 y)) →
    ∀ φ : SchwartzBruhat τ.Extension, ∃ f : SchwartzBruhat R,
      ∀ᶠ x in 𝓝 s.val, KPCoverPowerMatch F (D := D) n p μ φ x f

set_option maxHeartbeats 800000 in
theorem kpTorsionPowerGerm : KPTorsionPowerGermStatement := by
  intro F R A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ D n ζ hζ hn hA s hs
  let := D.topology
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space R := t2Space_of_finiteDimensional F R
  intro μ _ p hπ hp φ
  obtain ⟨y,hy,ht⟩ := hp
  have hs' : s.val ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hs, Units.val_one]
  have hS : (_root_.Algebra.lmul F R s.val).IsSemisimple := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero (separable_X_pow_sub_C 1 hn one_ne_zero).squarefree
    rw [map_sub, map_pow, aeval_X, aeval_C, ← map_pow, hs', map_one, map_one, sub_self]
  have : IsSemisimpleRing (Subalgebra.centralizer F ({s.val ^ n} : Set R)) := by
    apply isSemisimpleRing_centralizer_of_isSemisimple
    rw [map_pow]
    exact hS.pow n
  have hd := kpTorsionCentralizer_induction hζ hn hs' (KPEmbeddedDescent _)
    (KPEmbeddedDescent.refl _) (fun _ a ha h => h.step a ha)
  obtain ⟨L,hL⟩ := kpInvariantSection_one F τ D hn hA
  have hv := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)
  obtain ⟨g,hg⟩ := L.exists_test hv φ y (by rwa [hy, Units.val_one])
  obtain ⟨f,hf⟩ := kpPowerSliceGerm_of_descent (by exact_mod_cast hn : n ≠ 0) s hS hd μ g
  refine ⟨f, ?_⟩
  have ha := eventually_nhdsWithin_iff.mp (ht.eventually hg)
  filter_upwards [hv.isOpenMap.image_mem_nhds (show _ ∈ 𝓝 s from ha), hf.ambient hS] with x hx hmatch
  obtain ⟨w,hw,rfl⟩ := hx
  intro z hz _ hreg
  obtain rfl : z = w := Units.ext hz
  refine ⟨g, ?_, (hmatch hreg).2⟩
  have h := hw hreg
  rwa [hπ, Units.val_pow_eq_pow_val] at h

#check KPTorsionPowerGermStatement
end Langlands.KazhdanPatterson
