import Langlands.Endoscopy.EllipticSL2.TraceCompatibility
import Langlands.Endoscopy.EllipticSL2.PadicRegular
import Langlands.Endoscopy.EllipticSL2.RealInversion
import Langlands.GaloisCohomology.Local.Arithmetic.Powers

/-! # Simultaneous transfer for arbitrary families of elliptic SL₂ tori -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

section Classes

variable {K : Type} [Field K]

/-- Square class of a nonsquare quadratic parameter. -/
def ellipticSquareClass (d : K) [Fact (¬ IsSquare d)] :
    Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range :=
  QuotientGroup.mk (Units.mk0 d (fun h => (Fact.out : ¬ IsSquare d) (h.symm ▸ IsSquare.zero)))

theorem ellipticSquareClass_eq_iff {d e : K} [Fact (¬ IsSquare d)] [Fact (¬ IsSquare e)] :
    ellipticSquareClass d = ellipticSquareClass e ↔ IsSquare (d * e) := by
  rw [ellipticSquareClass, ellipticSquareClass, QuotientGroup.eq_iff_div_mem, sameSquareClass_iff]
  constructor
  · rintro ⟨r,hr⟩
    replace hr := div_eq_iff_eq_mul.mp hr.symm
    refine ⟨r, ?_⟩
    simpa [mul_comm] using congrArg Units.val hr
  · rintro ⟨r,hr⟩
    refine ⟨r, (div_eq_iff_eq_mul.mpr ?_).symm⟩
    apply Units.ext
    simpa [mul_comm] using hr

theorem exists_finite_squareClass_representatives [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {ι : Type*} (d : ι → K)
    [∀ i, Fact (¬ IsSquare (d i))] :
    ∃ (J : Type) (_ : Finite J) (r : J → ι),
      (Pairwise fun j k => ¬ IsSquare (d (r j) * d (r k))) ∧
      ∀ i, ∃ j, IsSquare (d i * d (r j)) := by
  have : Finite (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) :=
    GaloisCohomology.Local.finite_quotient_range_powMonoidHom (K := K) (n := 2) (by norm_num)
  let q := fun i => ellipticSquareClass (d i)
  let r := fun j : Set.range q => j.property.choose
  have hr (j : Set.range q) : q (r j) = j.val := j.property.choose_spec
  refine ⟨Set.range q, inferInstance, r, ?_, ?_⟩
  · intro j k hjk h
    exact hjk (Subtype.ext ((hr j).symm.trans ((ellipticSquareClass_eq_iff.mpr h).trans (hr k))))
  · intro i
    let j : Set.range q := ⟨q i,i,rfl⟩
    exact ⟨j, ellipticSquareClass_eq_iff.mp (hr j).symm⟩

end Classes

section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)

omit [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] in
private theorem real_nonzero (a : ℝˣ) : realLambda a ≠ 0 := by
  intro h
  simpa [h] using realLambda_sq a

omit [∀ i, BorelSpace (Torus (d i))] in
theorem traceCompatible_realTransfer (f : groupTests) :
    TraceCompatible d dt (fun i => realLambda (a i)) t
      (fun i => (realTransfer (a i) μ (dt i) (t i) f).val) := by
  apply traceCompatible_of_regularTransfer _ _ _ _ (fun i => real_nonzero (a i)) μ f.val
    AbsoluteValue.abs (fun i => (localStatement.2.1 (d i)).1)
  intro i
  exact ⟨-1, neg_one_not_norm _, fun z hz => testTransfer_regular μ (dt i) _ _ f hz⟩

/-- The simultaneous real image with arbitrary repetitions and independent normalizations. -/
theorem exists_realTransfers_iff_traceCompatible (f₀ : groupTests) (g : ∀ i, torusTests (d i)) :
    (∃ f, SameRealRegularIntegrals μ f f₀ ∧
      ∀ i, AllRealTransfers (a i) μ (dt i) (t i) f (g i)) ↔
      TraceCompatible d dt (fun i => realLambda (a i)) t (fun i => (g i).val) := by
  simp_rw [allRealTransfers_iff]
  constructor
  · rintro ⟨f,_,hf⟩
    simp_rw [hf]
    exact traceCompatible_realTransfer μ d dt a t f
  · intro h
    have hc (i : ι) := test_continuous (coords_continuous (d i)) (g i)
    have hL := fun i => real_nonzero (a i)
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨f₀, ⟨by intros; rfl, by intros; rfl⟩, fun i => isEmptyElim i⟩
    obtain ⟨j⟩ := hι
    obtain ⟨f,hf,hj⟩ := (exists_realTransfer_fixed_regular_iff μ (a j) (dt j) (t j) f₀ (g j)).mpr
      (h.inv hL hc j)
    have he := h.eq_of_representatives hL (traceCompatible_realTransfer μ d dt a t f) hc
      (fun i => test_continuous (coords_continuous (d i)) _) fun i =>
        ⟨j, Real.isSquare_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (negative (d i)).le
          (negative (d j)).le), congrArg Subtype.val hj.symm⟩
    exact ⟨f,hf,fun i => Subtype.ext (congrFun he i)⟩

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance traceImageTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance traceImageValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance traceImageLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance traceImageCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField

private local instance traceImageProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)

omit [∀ i, BorelSpace (Torus (d i))] in
theorem traceCompatible_padicTransfer (f : SchwartzBruhat (SL(2, F.Carrier))) :
    TraceCompatible d dt (fun i => padicLambda (d i) (ψ i)) t
      (fun i => padicTransfer (d i) (ψ i) μ (dt i) (t i) f) := by
  apply traceCompatible_of_regularTransfer _ _ _ _ (fun i => padicLambda_ne_zero (d i) (ψ i)) μ f
    (residueNormalizedAbsoluteValue F.Carrier) (fun i => (localStatement.1 F.Carrier (d i)).1)
  intro i
  obtain ⟨u,hu⟩ := exists_nonNorm (localStatement.1 F.Carrier (d i)).1
  exact ⟨u,hu,fun z hz => nonarchimedeanTransfer_apply μ (dt i) _ _ hu f hz⟩

/-- The simultaneous p-adic image for any index type, with one test on the group. -/
theorem exists_padicTransfers_iff_traceCompatible (f₀ : SchwartzBruhat (SL(2, F.Carrier)))
    (g : ∀ i, SchwartzBruhat (Torus (d i))) :
    (∃ f, SameRegularStableIntegrals μ f f₀ ∧
      ∀ i, AllPadicTransfers μ (dt i) (ψ i) (t i) f (g i)) ↔
      TraceCompatible d dt (fun i => padicLambda (d i) (ψ i)) t (fun i => g i) := by
  simp_rw [allPadicTransfers_iff]
  constructor
  · rintro ⟨f,_,hf⟩
    simp_rw [hf]
    exact traceCompatible_padicTransfer μ d dt ψ t f
  · intro h
    have hc := fun i => (g i).continuous
    have hL := fun i => padicLambda_ne_zero (d i) (ψ i)
    obtain ⟨J,hJ,r,hd,hr⟩ := exists_finite_squareClass_representatives d
    obtain ⟨f,hf,he⟩ := (exists_padicTransfers_fixed_regular_iff μ (fun j => d (r j))
      (fun j => dt (r j)) (fun j => ψ (r j)) (fun j => t (r j)) hd f₀ (fun j => g (r j))).mpr
        (fun j => h.inv hL hc (r j))
    have hrep (i : ι) : ∃ k, IsSquare (d i * d k) ∧ (g k : Torus (d k) → ℂ) =
        padicTransfer (d k) (ψ k) μ (dt k) (t k) f := by
      obtain ⟨j,hj⟩ := hr i
      refine ⟨r j,hj,?_⟩
      rw [(allPadicTransfers_iff _ _ _ _ _ _).mp (he j)]
    have eq := h.eq_of_representatives hL (traceCompatible_padicTransfer μ d dt ψ t f) hc
      (fun i => (padicTransfer (d i) (ψ i) μ (dt i) (t i) f).continuous) hrep
    exact ⟨f,hf,fun i => Subtype.ext (congrFun eq i)⟩

end Padic

end Langlands.Endoscopy.EllipticSL2
