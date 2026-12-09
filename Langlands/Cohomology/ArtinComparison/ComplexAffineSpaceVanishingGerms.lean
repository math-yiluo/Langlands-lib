import Langlands.Cohomology.ArtinComparison.ClosedImmersionVanishingGerms
import Langlands.Cohomology.ArtinComparison.ComplexAffineSpaceGerms
import Langlands.AlgebraicGeometry.PointTopology.AffineWeilRestrictionMaps
import Langlands.AlgebraicGeometry.PointTopology.ConnectedComplexAffinePoints

/-! # Vanishing germs and polynomial ideals on complex affine space -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Set Topology
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointManifold (localValue_zero)
open Langlands.AlgebraicGeometry.PointManifold.Analytic (regularEvaluation)
open Langlands.Analysis

namespace Langlands.Cohomology.ArtinComparison

/-- The nonvanishing locus of a nonzero element of a finite-type complex domain is dense
in the topology of complex points. -/
theorem dense_algPoint_eval_ne_zero {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] {b : B} (hb : b ≠ 0) : Dense {q : AlgPoint ℂ B ℂ | q b ≠ 0} := by
  obtain ⟨r, F, hF, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ B
  let R := MvPolynomial (Fin r) ℂ
  let : Algebra R B := F.toRingHom.toAlgebra
  have : IsScalarTower ℂ R B := IsScalarTower.of_algebraMap_eq fun c => (F.commutes c).symm
  have : Module.Finite R B := hfin
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hF
  let d := (minpoly R b).coeff 0
  have hd : d ≠ 0 := by
    intro hd
    obtain ⟨p, hp⟩ := Polynomial.X_dvd_iff.mpr hd
    have hmonic := hp ▸ minpoly.monic (Algebra.IsIntegral.isIntegral (R := R) b)
    have hpm := Polynomial.monic_X.of_mul_monic_left hmonic
    have hev := minpoly.aeval R b
    rw [hp, map_mul, Polynomial.aeval_X, mul_eq_zero] at hev
    have hdeg := Polynomial.natDegree_le_natDegree (minpoly.min R b hpm (hev.resolve_left hb))
    rw [hp, Polynomial.natDegree_X_mul hpm.ne_zero] at hdeg
    omega
  have hnonempty : ∃ t : Fin r → ℂ, d.eval t ≠ 0 := by
    by_contra! h
    exact hd (MvPolynomial.funext fun t => (h t).trans (map_zero _).symm)
  let π := fun q : AlgPoint ℂ B ℂ => fun j : Fin r => q (algebraMap R B (MvPolynomial.X j))
  have hπ : IsOpenMap π := AlgPoint.isOpenMap_finiteAffineProjection
  refine ((dense_polynomialNonvanishing d hnonempty).preimage hπ).mono ?_
  intro q hq hzero
  have he := (AlgPoint.toMinpolyRootLocus (n := r) b q).property
  have heq : (AlgPoint.toMinpolyRootLocus (n := r) b q).val.1 = π q :=
    funext (AlgPoint.toMinpolyRootLocus_fst b q)
  change (specializeComplexPolynomial (minpoly R b) _).IsRoot _ at he
  rw [heq, AlgPoint.toMinpolyRootLocus_snd, hzero] at he
  apply hq
  simpa [Polynomial.IsRoot, specializeComplexPolynomial, Polynomial.eval_zero,
    Polynomial.coeff_zero_eq_eval_zero, d] using he

variable {n : ℕ}

local notation "A" => MvPolynomial (Fin n) ℂ

/-- The affine coordinates of a complex point of a polynomial quotient. -/
def polynomialQuotientPoint (I : Ideal A) (q : AlgPoint ℂ (A ⧸ I) ℂ) : Fin n → ℂ :=
  fun j => q (Ideal.Quotient.mk I (MvPolynomial.X j))

theorem continuous_polynomialQuotientPoint (I : Ideal A) : Continuous (polynomialQuotientPoint I) :=
  continuous_pi fun _ => AlgPoint.continuous_eval _

theorem aeval_polynomialQuotientPoint (I : Ideal A) (q : AlgPoint ℂ (A ⧸ I) ℂ) (P : A) :
    MvPolynomial.aeval (polynomialQuotientPoint I q) P = q (Ideal.Quotient.mk I P) := by
  have h : MvPolynomial.aeval (polynomialQuotientPoint I q) =
      q.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    rfl
  exact DFunLike.congr_fun h P

/-- The points of the polynomial quotient are exactly the common zeros of the ideal. -/
theorem mem_range_polynomialQuotientPoint (I : Ideal A) (z : Fin n → ℂ) :
    z ∈ range (polynomialQuotientPoint I) ↔ ∀ P ∈ I, MvPolynomial.aeval z P = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ P hP
    rw [aeval_polynomialQuotientPoint, Ideal.Quotient.eq_zero_iff_mem.mpr hP]
    exact map_zero q.toAlgHom
  · intro hz
    let q := AlgPoint.ofAlgHom (Ideal.Quotient.liftₐ I (MvPolynomial.aeval z) hz)
    exact ⟨q, funext fun j => by simp [polynomialQuotientPoint, q]⟩

private theorem affineRingPointEquiv_complexAffineSpacePointEquiv (z : Fin n → ℂ) :
    affineRingPointEquiv ℂ A ℂ (complexAffineSpacePointEquiv n z) = MvPolynomial.aeval z := by
  apply AlgHom.ext
  intro P
  have h := regularEvaluation_polynomialPointEquiv n z P
  change affineSchemePointEquiv ℂ (ringTest ℂ A) ℂ (polynomialPointEquiv n z)
    ((spectrumCoordinateAlgEquiv ℂ A).symm P) = _ at h
  rw [affineSchemePointEquiv_spectrum] at h
  change affineRingPointEquiv ℂ A ℂ (polynomialPointEquiv n z)
    (spectrumCoordinateAlgEquiv ℂ A ((spectrumCoordinateAlgEquiv ℂ A).symm P)) = _ at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h

private abbrev quotientImmersion (I : Ideal A) :
    ringTest ℂ (A ⧸ I) ⟶ complexAffineSpace n :=
  ringTestMap ℂ (Ideal.Quotient.mkₐ ℂ I)

private theorem mem_range_quotientImmersion (I : Ideal A) (z : Fin n → ℂ) :
    complexAffineSpacePointEquiv n z ∈ range (complexPointMap (quotientImmersion I)) ↔
      z ∈ range (polynomialQuotientPoint I) := by
  have h (q : AlgPoint ℂ (A ⧸ I) ℂ) :
      complexPointMap (quotientImmersion I) ((affineRingPointEquiv ℂ (A ⧸ I) ℂ).symm q.toAlgHom) =
        complexAffineSpacePointEquiv n (polynomialQuotientPoint I q) := by
    change (affineRingPointEquiv ℂ (A ⧸ I) ℂ).symm q.toAlgHom ≫ quotientImmersion I =
      (show RingPoint ℂ (ringTest ℂ A) ℂ from
        complexAffineSpacePointEquiv n (polynomialQuotientPoint I q))
    apply (affineRingPointEquiv ℂ A ℂ).injective
    erw [affineRingPointEquiv_postcomp_ringTestMap, Equiv.apply_symm_apply,
      affineRingPointEquiv_complexAffineSpacePointEquiv]
    exact AlgHom.ext fun P => (aeval_polynomialQuotientPoint I q P).symm
  constructor
  · rintro ⟨p, hp⟩
    let q := AlgPoint.ofAlgHom (affineRingPointEquiv ℂ (A ⧸ I) ℂ p)
    have hq : (affineRingPointEquiv ℂ (A ⧸ I) ℂ).symm q.toAlgHom = p :=
      (affineRingPointEquiv ℂ (A ⧸ I) ℂ).symm_apply_apply p
    refine ⟨q, (complexAffineSpacePointEquiv n).injective ?_⟩
    refine (h q).symm.trans ?_
    exact congrArg (complexPointMap (quotientImmersion I)) hq |>.trans hp
  · rintro ⟨q, rfl⟩
    exact ⟨(affineRingPointEquiv ℂ (A ⧸ I) ℂ).symm q.toAlgHom, h q⟩

/-- The analytic Nullstellensatz for closed immersions gives polynomial generators for a
vanishing holomorphic germ at a complex point of a prime polynomial quotient. -/
theorem exists_polynomial_expression_of_vanishing_germ
    (hNS : ClosedImmersionVanishingGermsStatement) (I : Ideal A) [I.IsPrime]
    {z : Fin n → ℂ} (hz : z ∈ range (polynomialQuotientPoint I)) {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f z)
    (hvan : ∀ᶠ w in 𝓝 z, w ∈ range (polynomialQuotientPoint I) → f w = 0) :
    ∃ (m : ℕ) (P : Fin m → A) (g : Fin m → (Fin n → ℂ) → ℂ),
      (∀ j, P j ∈ I) ∧ (∀ j, AnalyticAt ℂ (g j) z) ∧
        f =ᶠ[𝓝 z] fun w => ∑ j, g j w * MvPolynomial.aeval w (P j) := by
  let X := ringTest ℂ (A ⧸ I)
  let Y := complexAffineSpace n
  let i := quotientImmersion I
  let e := complexAffineSpacePointEquiv n
  have : IsReduced X.left := inferInstanceAs (IsReduced (Spec (.of (A ⧸ I))))
  have hi : IsClosedImmersion i.left :=
    IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  have he : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    have ht : Tendsto e.symm (𝓝 (e z)) (𝓝 (e.symm (e z))) := e.symm.continuous.continuousAt
    simpa only [e.symm_apply_apply] using ht
  have hf' : IsComplexAnalyticAt (f ∘ e.symm) (e z) := by
    apply isComplexAnalyticAt_complexAffineSpace_iff.mpr
    change AnalyticAt ℂ (fun w => f (e.symm (e w))) z
    simpa only [e.symm_apply_apply] using hf
  have hvan' : ∀ᶠ w in 𝓝 (e z), w ∈ range (complexPointMap i) → (f ∘ e.symm) w = 0 := by
    filter_upwards [he.eventually hvan] with w hw hw'
    apply hw
    apply (mem_range_quotientImmersion I (e.symm w)).mp
    rwa [e.apply_symm_apply]
  obtain ⟨U, hU, m, s, g, hs, hg, heq⟩ := hNS X Y i hi (f ∘ e.symm) (e z) hf' hvan'
  choose P Q hQ hPQ using fun j => complexLocalValue_complexAffineSpace_eventuallyEq_div (s j) hU
  let G := fun j w => g j (e w) / MvPolynomial.aeval w (Q j)
  obtain ⟨q₀, hq₀⟩ := hz
  have hT : Tendsto (polynomialQuotientPoint I) (𝓝 q₀) (𝓝 z) := hq₀ ▸
    (continuous_polynomialQuotientPoint I).continuousAt
  refine ⟨m, P, G, ?_, ?_, ?_⟩
  · intro j
    have hQ' : ∀ᶠ w in 𝓝 z, MvPolynomial.aeval w (Q j) ≠ 0 :=
      (analyticAt_aeval_complex (P := Q j)).continuousAt.eventually (eventually_ne_nhds (hQ j))
    have hP' : ∀ᶠ q in 𝓝 q₀, q (Ideal.Quotient.mk I (P j)) = 0 := by
      filter_upwards [hT.eventually (hPQ j), hT.eventually hQ'] with q hq hQq
      let w := polynomialQuotientPoint I q
      obtain ⟨p, hp⟩ := (mem_range_quotientImmersion I w).mpr ⟨q, rfl⟩
      have hsj : complexLocalValue Y U (s j) (e w) = 0 := by
        rw [← hp, complexLocalValue_map, hs j]
        exact localValue_zero _ _
      change complexLocalValue Y U (s j) (e w) =
        MvPolynomial.aeval w (P j) / MvPolynomial.aeval w (Q j) at hq
      rw [hsj, eq_comm, div_eq_zero_iff] at hq
      exact (aeval_polynomialQuotientPoint I q (P j)).symm.trans (hq.resolve_right hQq)
    by_contra hp
    have hPne : Ideal.Quotient.mk I (P j) ≠ 0 :=
      fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    obtain ⟨q, hq, hq'⟩ := (dense_algPoint_eval_ne_zero hPne).inter_nhds_nonempty hP'
    exact hq hq'
  · intro j
    exact ((isComplexAnalyticAt_complexAffineSpace_iff.mp (hg j)).div
      (analyticAt_aeval_complex (P := Q j)) (hQ j))
  · filter_upwards [e.continuous.continuousAt.eventually heq, Filter.eventually_all.mpr hPQ]
      with w hw hw'
    change f (e.symm (e w)) = ∑ j, g j (e w) * complexLocalValue Y U (s j) (e w) at hw
    rw [e.symm_apply_apply] at hw
    rw [hw]
    apply Finset.sum_congr rfl
    intro j _
    rw [hw' j]
    dsimp [G]
    ring

end Langlands.Cohomology.ArtinComparison
