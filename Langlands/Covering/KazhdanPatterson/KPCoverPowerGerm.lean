import Langlands.Covering.KazhdanPatterson.KPSectionTest
import Langlands.Covering.KazhdanPatterson.KPPowerOrbitalGerm

/-! # Local orbital transfer from a continuous lift of the power map -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory Filter _root_.Topology HarmonicAnalysis UnitConjugation
open NormalizedTwoCocycle.Extension (projection)
open _root_.Algebra Module _root_.Polynomial

attribute [local instance] trivialCoefficientAction

variable {F R M : Type*} [Field F] [Ring R] [Algebra F R]
  [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  {n r : ℕ} {c : ℤ} {ζ : F}

local notation "C(" F "," S ")" => Subalgebra.centralizer F {S}

/-- Centralizer induction in any coordinates on a split simple algebra. -/
theorem kpSplitCentralizer_induction (e : R ≃ₐ[F] End F M)
    (h : KPMezoAssumptionOne n r c) (hr : finrank F M ≤ r)
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (s : Rˣ)
    (hs : (e s.val ^ n).IsSemisimple) (P : Subalgebra F R → Prop)
    (base : P (C(F, s.val ^ n)))
    (step : ∀ (T : Subalgebra F R) (a : T), IsIdempotentElem a → P T →
      P (kpCentralizerStep T a)) : P (C(F, s.val)) := by
  let Q : Subalgebra F (End F M) → Prop := fun S => P (S.comap e.toAlgHom)
  have he (x : R) : (C(F, e x)).comap e.toAlgHom = C(F, x) := by
    ext y
    change e y ∈ C(F, e x) ↔ y ∈ C(F, x)
    simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
      ← map_mul, e.injective.eq_iff]
  have hbase : Q (C(F, e s.val ^ n)) := by
    unfold Q
    rwa [← map_pow, he]
  suffices Q (C(F, e s.val)) by
    unfold Q at this
    rwa [he] at this
  refine kpPowerCentralizer_induction h hr hζ hn (Units.map e.toMonoidHom s) hs Q hbase ?_
  intro T a ha ht
  let b : T.comap e.toAlgHom := ⟨e.symm a.val, show e (e.symm a.val) ∈ T by
    rw [e.apply_symm_apply]; exact a.property⟩
  have hb : IsIdempotentElem b := Subtype.ext (show e.symm a.val * e.symm a.val = e.symm a.val by
    rw [← map_mul, show a.val * a.val = a.val from congrArg Subtype.val ha])
  have hc : (kpCentralizerStep T a).comap e.toAlgHom = kpCentralizerStep (T.comap e.toAlgHom) b := by
    have hx := he (e.symm a.val)
    rw [e.apply_symm_apply] at hx
    exact congrArg (fun U => T.comap e.toAlgHom ⊓ U) hx
  unfold Q
  rw [hc]
  exact step _ b hb ht

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [FiniteDimensional F R] [TopologicalSpace R] [IsModuleTopology F R] [IsTopologicalRing R]
  [MeasurableSpace Rˣ] [BorelSpace Rˣ] [Nontrivial R]
  {A : Type*} [CommGroup A]

/-- An algebra test on the power orbit agrees with the covering test on all
conjugates of the chosen lift. A second algebra test matches the first on the
root orbit with the Lie discriminant normalization. -/
def KPCoverPowerGerm (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra F R] [FiniteDimensional F R]
    {τ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection τ)}
    (n : ℕ) (p : Rˣ → τ.Extension) (s : Rˣ) (μ : Measure Rˣ)
    (φ : @SchwartzBruhat τ.Extension D.topology) (g f : SchwartzBruhat R) : Prop :=
  ∀ᶠ z in 𝓝 s, (∀ u : τ.Extension,
    g (conjugationHomeomorph (projection τ u) (z.val ^ n)) = φ (u * p z * u⁻¹)) ∧
    (z.val ^ n ∈ regularSet F R → z.val ∈ regularSet F R ∧
      KPOrbitalMatchVia (AlgHom.id F R) μ μ g f z.val (z.val ^ n))

variable {τ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection τ)}

set_option maxHeartbeats 800000 in
/-- Near any semisimple root, even one with singular power, a continuous lift
of the power map admits a simultaneous local comparison for every covering test. -/
theorem kpCoverPowerGerm (e : R ≃ₐ[F] End F M)
    (h : KPMezoAssumptionOne n r c) (hr : finrank F M ≤ r)
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (s : Rˣ)
    (hs : (e s.val).IsSemisimple) (μ : Measure Rˣ) [μ.IsHaarMeasure]
    (hA : ∀ a : A, a ^ n = 1) (p : Rˣ → τ.Extension)
    (hp : @ContinuousAt Rˣ τ.Extension _ D.topology p s)
    (hπ : ∀ z, projection τ (p z) = z ^ n) (φ : @SchwartzBruhat τ.Extension D.topology) :
    ∃ g f, KPCoverPowerGerm F (D := D) n p s μ φ g f := by
  let := D.topology
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space R := t2Space_of_finiteDimensional F R
  have : IsSemisimpleRing (End F M) := IsSemisimpleRing.moduleEnd F M
  have : IsSemisimpleRing R := e.symm.toRingEquiv.isSemisimpleRing
  have hn' : n ≠ 0 := by exact_mod_cast hn
  have heval (x : R) (q : F[X]) : e (aeval x q) = aeval (e x) q :=
    (aeval_algHom_apply e.toAlgHom x q).symm
  have hS : (_root_.Algebra.lmul F R s.val).IsSemisimple := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero hs.minpoly_squarefree
    rw [aeval_algHom_apply, show aeval s.val (minpoly F (e s.val)) = 0 by
      apply e.injective
      rw [heval, minpoly.aeval, map_zero], map_zero]
  let t := Units.map e.toMonoidHom s ^ n
  have ht : t.val = e s.val ^ n := Units.val_pow_eq_pow_val _ _
  have hrts : (kpPolynomialRoots F n t.val).Nonempty := by
    rw [ht]
    exact kpPolynomialRoots_nonempty h hr _ (hs.pow n)
  obtain ⟨q, hq⟩ := kpInversePolynomialRoot hn' hrts
  rw [ht] at hq
  obtain ⟨L, hL⟩ := kpInvariantSection_one F τ D hn hA
  let S := L.powerTranslate q hn' hA
  have hy : (projection τ (p s) : R) ∈ S.domain := by
    rw [hπ, Units.val_pow_eq_pow_val]
    change aeval (s.val ^ n) q ^ n * s.val ^ n ∈ L.domain
    have heq : aeval (s.val ^ n) q ^ n * s.val ^ n = 1 := by
      apply e.injective
      rw [map_mul, map_pow, heval, map_one]
      change aeval (e (s.val ^ n)) q ^ n * e (s.val ^ n) = 1
      rwa [map_pow]
    rwa [heq]
  obtain ⟨g, hg⟩ := S.exists_test (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := F) (A := R)) φ (p s) hy
  have hpow : (_root_.Algebra.lmul F R (s.val ^ n)).IsSemisimple := by
    rw [map_pow]
    exact hS.pow n
  have : IsSemisimpleRing (C(F, s.val ^ n)) := isSemisimpleRing_centralizer_of_isSemisimple hpow
  have hd := kpSplitCentralizer_induction e h hr hζ hn s (hs.pow n) (KPEmbeddedDescent _)
    (KPEmbeddedDescent.refl _) (fun _ a ha ht => ht.step a ha)
  obtain ⟨f, hf⟩ := kpPowerSliceGerm_of_descent hn' s hS hd μ g
  refine ⟨g, f, ?_⟩
  filter_upwards [hp.eventually hg, Units.continuous_val.continuousAt.eventually (hf.ambient hS)]
    with z hz hz'
  refine ⟨?_, hz'⟩
  rwa [hπ, Units.val_pow_eq_pow_val] at hz

end Langlands.KazhdanPatterson
