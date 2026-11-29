import Langlands.Analysis.Local.PolynomialZeroSet
import Langlands.Analysis.Local.UnitsHaarNull
import Langlands.Group.GL.LocalFieldTopology
import Langlands.JacquetLanglands.TransferInputs.EllipticNormCentralCharacter

/-! # Conull regular locus of a local division algebra and its central quotient -/

noncomputable section

open MeasureTheory Set Polynomial
open scoped TensorProduct

namespace Langlands.JacquetLanglands

open CentralSimple

universe u

section Polynomial

variable {F D : Type u} [Field F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D]

/-- A coordinate polynomial detects separability of the reduced characteristic polynomial. -/
private theorem exists_separabilityPolynomial {m : ℕ} (b : Module.Basis (Fin m) F D) :
    ∃ p : MvPolynomial (Fin m) F, ∀ a : D,
      MvPolynomial.eval (b.equivFun a) p ≠ 0 ↔ (reducedCharpoly F D a).Separable := by
  let R := MvPolynomial (Fin m) F
  let f : F →+* R[X] := Polynomial.C.comp MvPolynomial.C
  let coord (i : Fin m) : R[X] :=
    X * Polynomial.C (MvPolynomial.C (b.repr 1 i)) - Polynomial.C (MvPolynomial.X i)
  let P : R[X] := MvPolynomial.eval₂ f coord (reducedNormPolynomial F D b)
  let n := reducedDegree F D
  have hP (a : D) : P.map (MvPolynomial.eval (b.equivFun a)) = reducedCharpoly F D a := by
    change Polynomial.mapRingHom (MvPolynomial.eval (b.equivFun a))
      (MvPolynomial.eval₂ f coord (reducedNormPolynomial F D b)) = _
    rw [MvPolynomial.eval₂_comp_left, reducedCharpoly, reducedNorm_eq_polynomialValue F D b,
      ReducedNorm.polynomialValue]
    congr 1
    · apply RingHom.ext
      intro c
      simp only [RingHom.comp_apply, f, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.algebraMap_eq]
      exact congrArg Polynomial.C (MvPolynomial.eval_C c)
    · funext i
      simp only [Function.comp_apply, coord, Polynomial.coe_mapRingHom, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, MvPolynomial.eval_C,
        MvPolynomial.eval_X, map_sub, Finsupp.coe_sub, Pi.sub_apply,
        Module.Basis.baseChange_repr_tmul, Algebra.smul_def, Polynomial.algebraMap_eq,
        Module.Basis.equivFun_apply, mul_one, mul_comm X]
  refine ⟨P.resultant P.derivative n (n - 1), fun a => ?_⟩
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map, hP]
  let q := reducedCharpoly F D a
  have hq : q.natDegree = n := reducedCharpoly_natDegree F D a
  have hd : q.derivative.natDegree = n - 1 := by rw [Polynomial.natDegree_derivative, hq]
  change q.resultant q.derivative n (n - 1) ≠ 0 ↔ q.Separable
  simpa only [hq, hd, isUnit_iff_ne_zero, Polynomial.separable_def] using
    (Polynomial.isUnit_resultant_iff_isCoprime
      (f := q) (g := q.derivative) (reducedCharpoly_monic F D a))

end Polynomial

section QuotientMeasure

variable {G H : Type*} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [LocallyCompactSpace G] [SecondCountableTopology G] [SecondCountableTopology H]
  [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
  (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ]
  (ν : Measure H) [ν.IsMulLeftInvariant] [SigmaFinite ν]

/-- A set with Haar null preimage under a continuous surjective homomorphism
is null for a left invariant σ-finite measure on the image group. -/
private theorem measure_eq_zero_of_preimage (f : G →* H) (hf : Continuous f)
    (hsurj : Function.Surjective f) {S : Set H} (hS : MeasurableSet S)
    (h : μ (f ⁻¹' S) = 0) : ν S = 0 := by
  have hm : MeasurableSet {x : G × H | f x.1 * x.2 ∉ S} :=
    ((hf.comp continuous_fst).mul continuous_snd).measurable hS.compl
  have hsection (y : H) : ∀ᵐ g ∂μ, f g * y ∉ S := by
    obtain ⟨a, rfl⟩ := hsurj y
    have hn : (μ.map (· * a)) (f ⁻¹' S) = 0 :=
      Measure.absolutelyContinuous_isHaarMeasure (μ.map (· * a)) μ h
    rw [Measure.map_apply (measurable_mul_const _) (hf.measurable hS)] at hn
    exact ae_iff.mpr (by simpa only [not_not, preimage, mem_ofPred_eq, map_mul] using hn)
  have hp : ∀ᵐ g ∂μ, ∀ᵐ y ∂ν, f g * y ∉ S :=
    (Measure.ae_ae_comm (μ := μ) (ν := ν) hm).mpr (Filter.Eventually.of_forall hsection)
  obtain ⟨g, hg⟩ := hp.exists
  have htranslated : ν ((f g * ·) ⁻¹' S) = 0 := by
    simpa only [not_not, preimage, mem_ofPred_eq] using ae_iff.mp hg
  rwa [measure_preimage_mul] at htranslated

end QuotientMeasure

section Division

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  (D : Type u) [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]

/-- The division unit group has an open regular locus with Haar null complement. -/
theorem divisionRegularOpenConull :
    IsOpen {g : Dˣ | IsRegular F D g} ∧
      letI : MeasurableSpace Dˣ := borel _
      ∀ (μ : Measure Dˣ) [μ.IsHaarMeasure], ∀ᵐ g ∂μ, IsRegular F D g := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.secondCountableTopology F
  have := localField_nhdsNE_neBot F (0 : F)
  have := isTopologicalRing F D
  have := t2Space F D
  have := locallyCompactSpace F D
  have := units_isTopologicalGroup F D
  have := units_locallyCompactSpace F D
  let m := Module.finrank F D
  let b : Module.Basis (Fin m) F D := Module.finBasis F D
  let e : D ≃L[F] (Fin m → F) :=
    { toLinearEquiv := b.equivFun
      continuous_toFun := (coordinateHomeomorph F D b).continuous
      continuous_invFun := (coordinateHomeomorph F D b).symm.continuous }
  have : SecondCountableTopology D :=
    (coordinateHomeomorph F D b).isEmbedding.secondCountableTopology
  have : SecondCountableTopology Dˣ :=
    (isOpenEmbedding_units_val F D).isEmbedding.secondCountableTopology
  obtain ⟨p, hp⟩ := exists_separabilityPolynomial b
  obtain ⟨g, _, hg⟩ := exists_isRegular_mem F D isOpen_univ (mem_univ (1 : Dˣ))
  have hp0 : p ≠ 0 := fun h => (hp (g : D)).2 hg (by simp [h])
  let Z : Set D := {a | MvPolynomial.eval (e a) p = 0}
  have hZ : IsClosed Z :=
    isClosed_eq ((MvPolynomial.continuous_eval p).comp e.continuous) continuous_const
  have hreg (x : Dˣ) : IsRegular F D x ↔ (x : D) ∉ Z := (hp (x : D)).symm
  have hO : {x : Dˣ | IsRegular F D x} = (Units.val : Dˣ → D) ⁻¹' Zᶜ :=
    Set.ext hreg
  refine ⟨hO ▸ hZ.isOpen_compl.preimage Units.continuous_val, ?_⟩
  let : MeasurableSpace F := borel _
  let : MeasurableSpace D := borel _
  have : BorelSpace F := ⟨rfl⟩
  have : BorelSpace D := ⟨rfl⟩
  let _: MeasurableSpace Dˣ := borel _
  have : BorelSpace Dˣ := ⟨rfl⟩
  intro μ hμ
  let νF : Measure F := Measure.addHaar
  let νcoords : Measure (Fin m → F) := Measure.pi fun _ => νF
  have : νcoords.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  let ν : Measure D := νcoords.map e.symm
  have : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map νcoords
  have hnull : ν Z = 0 := by
    rw [Measure.map_apply e.symm.continuous.measurable hZ.measurableSet]
    have he : e.symm ⁻¹' Z = {a | MvPolynomial.eval a p = 0} := by
      ext a
      change MvPolynomial.eval (e (e.symm a)) p = 0 ↔ MvPolynomial.eval a p = 0
      rw [e.apply_symm_apply]
    rw [he]
    simpa only [not_not] using ae_iff.mp (Analysis.ae_eval_ne_zero νF m p hp0)
  have hzero := Analysis.measure_preimage_unitsVal_eq_zero ν μ
    (isOpenEmbedding_units_val F D).isOpen_range hZ.measurableSet hnull
  have hset : {x : Dˣ | ¬IsRegular F D x} = (Units.val : Dˣ → D) ⁻¹' Z :=
    Set.ext fun x => (not_congr (hreg x)).trans not_not
  exact ae_iff.mpr (hset ▸ hzero)

/-- Regularity is well-defined on the centre quotient of the division group.
Its image is open and has full measure for every Borel Haar measure. -/
theorem divisionRegularQuotientOpenConull :
    haveI := units_isTopologicalGroup F D
    letI : MeasurableSpace (Dˣ ⧸ Subgroup.center Dˣ) := borel _
    ∃ U : Set (Dˣ ⧸ Subgroup.center Dˣ), IsOpen U ∧
      (∀ g : Dˣ, QuotientGroup.mk g ∈ U ↔ IsRegular F D g) ∧
      ∀ (ν : Measure (Dˣ ⧸ Subgroup.center Dˣ)) [ν.IsHaarMeasure], ν Uᶜ = 0 := by
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := LocalFieldTopology.secondCountableTopology F
  have : SecondCountableTopology D :=
    (coordinateHomeomorph F D (Module.finBasis F D)).isEmbedding.secondCountableTopology
  have : SecondCountableTopology Dˣ :=
    (isOpenEmbedding_units_val F D).isEmbedding.secondCountableTopology
  let q := QuotientGroup.mk' (Subgroup.center Dˣ)
  let R : Set Dˣ := {g | IsRegular F D g}
  let U := q '' R
  have hU : IsOpen U := QuotientGroup.isOpenMap_coe _ (divisionRegularOpenConull F D).1
  have hq (g : Dˣ) : q g ∈ U ↔ IsRegular F D g := by
    constructor
    · rintro ⟨g', hg', he⟩
      have hz : g'⁻¹ * g ∈ Subgroup.center Dˣ := QuotientGroup.eq.mp he
      obtain ⟨z, hz'⟩ := divisionScalarToCenter_surjective F D ⟨g'⁻¹ * g, hz⟩
      have heq : Units.map (algebraMap F D : F →* D) z = g'⁻¹ * g := congrArg Subtype.val hz'
      have hmul : Units.map (algebraMap F D : F →* D) z * g' = g := by
        rw [heq, ← Subgroup.mem_center_iff.mp hz g', mul_inv_cancel_left]
      change (reducedCharpoly F D (g : D)).Separable
      rw [← hmul, Units.val_mul]
      change (reducedCharpoly F D (algebraMap F D (z : F) * (g' : D))).Separable
      rw [← Algebra.smul_def]
      exact reducedCharpoly_separable_smul z.ne_zero hg'
    · intro hg
      exact ⟨g, hg, rfl⟩
  let : MeasurableSpace Dˣ := borel _
  have : BorelSpace Dˣ := ⟨rfl⟩
  let _: MeasurableSpace (Dˣ ⧸ Subgroup.center Dˣ) := borel _
  have : BorelSpace (Dˣ ⧸ Subgroup.center Dˣ) := ⟨rfl⟩
  refine ⟨U, hU, hq, fun ν hν => ?_⟩
  let μ : Measure Dˣ := Measure.haar
  apply measure_eq_zero_of_preimage μ ν q QuotientGroup.continuous_mk
    QuotientGroup.mk_surjective hU.measurableSet.compl
  have hset : q ⁻¹' Uᶜ = {x : Dˣ | ¬IsRegular F D x} :=
    Set.ext fun x => not_congr (hq x)
  rw [hset]
  exact ae_iff.mp ((divisionRegularOpenConull F D).2 μ)

end Division

end Langlands.JacquetLanglands
