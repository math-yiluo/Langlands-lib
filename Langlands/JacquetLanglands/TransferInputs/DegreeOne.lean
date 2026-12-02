import Langlands.JacquetLanglands.CorrespondenceInputs.UnitaryDivisionTransfer
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Classification.ProductLeviCentralCharacter
import Langlands.Representation.IrreducibleLine
import Langlands.Representation.OrbitSpan
import Langlands.Representation.Twist.SmoothProof

/-! # Degree-one Jacquet–Langlands transfer -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.Classification MeasureTheory

universe u uV uW

/-- In degree one, corresponding elements are the same scalar, expressed in the two
unit groups. -/
theorem Corresponds.algebraMap_determinant_eq {F D : Type u} [Field F] [DivisionRing D]
    [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    {x : GeneralLinear 1 F} {y : Dˣ} (h : Corresponds F D x y) :
    Units.map (algebraMap F D : F →* D) (GeneralLinear.determinant x) = y := by
  have hzero := CentralDivision.aeval_reducedCharpoly F D (y : D)
  rw [← h.2.2, Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq] at hzero
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hzero
  apply Units.ext
  change algebraMap F D (x : Matrix (Fin 1) (Fin 1) F).det = (y : D)
  rw [Matrix.det_fin_one]
  exact (sub_eq_zero.mp hzero).symm

section LocalField

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

attribute [local instance] generalLinear_t2Space generalLinear_locallyCompactSpace
  generalLinear_totallyDisconnectedSpace

/-- A unitary central character and admissibility suffice for square-integrability
on `GL₁`, whose central quotient is a point. -/
theorem isSquareIntegrable_one_of_unitaryCentralCharacter
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GeneralLinear 1 F) V} (hρ : IsAdmissible ρ)
    (c : UnitaryCentralCharacter ρ) : IsSquareIntegrable ρ := by
  let := centralQuotientMeasurableSpace F 1
  have := centralQuotientBorelSpace F 1
  have := subsingleton_centralQuotient_one F
  intro μ _
  have : IsFiniteMeasure μ := inferInstance
  refine ⟨hρ, c, fun ℓ v => ?_⟩
  have he : c.coefficientNorm (ℓ : Module.Dual ℂ V) v =
      fun _ => c.coefficientNorm (ℓ : Module.Dual ℂ V) v 1 := by
    funext g
    rw [Subsingleton.elim g 1]
  rw [he]
  exact MeasureTheory.memLp_const _

variable (D : Type u) [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
  [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]

/-- The degree-one inverse transfer with a unitary central character. The split
partner is square-integrable and has the same local values at matching elements. -/
theorem exists_unitaryDivisionTransfer_one (hn : Module.finrank F D = 1)
    (B : SmoothRep.{0, u, uW} ℂ Dˣ) (hB : B.representation.IsIrreducible)
    (hBadm : IsAdmissible B.representation)
    (hω : ∃ ω : Fˣ →* ℂˣ,
      HasScalarCharacter B.representation (Units.map (algebraMap F D : F →* D)) ω ∧
        ∀ z, ‖(ω z : ℂ)‖ = 1) :
    ∃ A : SmoothRep.{0, u, uV} ℂ (GeneralLinear 1 F),
      IsSquareIntegrable A.representation ∧ IsJacquetLanglandsSmoothPair F D 1 A B := by
  let := hB
  have : Nontrivial B := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ)
    B.representation.asModule
  have := isTopologicalRing F D
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  obtain ⟨w, hw⟩ := exists_ne (0 : B)
  obtain ⟨ω, hacts, hunit⟩ := hω
  let f : Fˣ →* Dˣ := Units.map (algebraMap F D : F →* D)
  obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr hn
  let ef : Fˣ ≃* Dˣ := Units.mapEquiv e.toMulEquiv
  have hef (z : Fˣ) : ef z = f z := Units.ext (e.commutes (z : F))
  have hscalar (x : Dˣ) : B.representation x = (ω (ef.symm x) : ℂ) • 1 := by
    ext v
    have hx : f (ef.symm x) = x := (hef _).symm.trans (ef.apply_symm_apply x)
    change B.representation x v = (ω (ef.symm x) : ℂ) • v
    calc
      B.representation x v = B.representation (f (ef.symm x)) v :=
        congrArg (fun g => B.representation g v) hx.symm
      _ = (ω (ef.symm x) : ℂ) • v := hacts _ v
  have hline : Module.finrank ℂ B = 1 := by
    apply finrank_eq_one w hw
    have hspan : Submodule.span ℂ (Set.range fun g : Dˣ => B.representation g w) ≤ ℂ ∙ w := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      change B.representation g w ∈ ℂ ∙ w
      rw [hscalar]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
    rw [span_range_orbit_eq_top hB hw] at hspan
    exact fun v => Submodule.mem_span_singleton.mp (hspan Submodule.mem_top)
  have : FiniteDimensional ℂ B := Module.finite_of_finrank_eq_succ hline
  have hf : Continuous f :=
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F D)).units_map _
  have hker : IsOpen (ω.ker : Set Fˣ) := hacts.isOpen_ker hf B.isSmooth
  let χ : GeneralLinear 1 F →* ℂˣ := ω.comp GeneralLinear.determinant
  have hχ : IsOpen (χ.ker : Set (GeneralLinear 1 F)) :=
    hker.preimage GeneralLinear.determinantContinuous.continuous
  let ρ : Representation ℂ (GeneralLinear 1 F) ℂ := characterRepresentation χ
  have hρsm : IsSmooth ρ :=
    (isSmooth_twist_iff _ _ hχ).2 fun _ => ⟨⊤, fun _ => rfl⟩
  let A₀ : SmoothRep.{0, u, 0} ℂ (GeneralLinear 1 F) := SmoothRep.of ρ hρsm
  let A : SmoothRep.{0, u, uV} ℂ (GeneralLinear 1 F) := SmoothRep.universeLift.{uV} A₀
  let eA : ρ.Equiv A.representation := SmoothRep.universeLiftEquiv.{uV} A₀
  have c : UnitaryCentralCharacter ρ :=
    { character := χ.comp (Subgroup.center (GeneralLinear 1 F)).subtype
      isOpen_ker := hχ.preimage continuous_subtype_val
      norm_eq_one := fun z => hunit (GeneralLinear.determinant (z : GeneralLinear 1 F))
      acts := fun _ _ => rfl }
  have hρadm := isAdmissible_of_finiteDimensional hρsm
  have hAsq := (isSquareIntegrable_iff_of_equiv eA).1
    (isSquareIntegrable_one_of_unitaryCentralCharacter F hρadm c)
  have hAirr := isIrreducible_of_equiv eA
    (ρ.isIrreducible_of_complex_finrank_eq_one (Module.finrank_self ℂ))
  refine ⟨A, hAsq, by simpa using hn, hAirr, hAsq.isEssentiallySquareIntegrable, hB,
    hAsq.isAdmissible, hBadm, ?_⟩
  intro g g' h
  have hχg : ω (ef.symm g') = χ g := by
    have hefg : ef (GeneralLinear.determinant g) = g' :=
      (hef _).trans h.algebraMap_determinant_eq
    exact congrArg ω ((ef.symm_apply_eq.mpr hefg.symm))
  have hρv : HasCharacterValue ρ hρadm g (χ g : ℂ) := by
    have htrace : LinearMap.trace ℂ ℂ (ρ g) = (χ g : ℂ) := by
      change LinearMap.trace ℂ ℂ ((χ g : ℂ) • 1) = _
      simp [LinearMap.trace_one]
    rw [← htrace]
    exact hasCharacterValue_trace ρ hρadm g
  have hBv : HasCharacterValue B.representation hBadm g' (χ g : ℂ) := by
    have htrace : LinearMap.trace ℂ B (B.representation g') = (χ g : ℂ) := by
      rw [hscalar, map_smul, smul_eq_mul, LinearMap.trace_one, hline, hχg]
      simp
    rw [← htrace]
    exact hasCharacterValue_trace B.representation hBadm g'
  have hAv : HasCharacterValue A.representation hAsq.isAdmissible g (χ g : ℂ) :=
    (hasCharacterValue_iff_of_equivariant ρ hρadm A.representation hAsq.isAdmissible
      eA.toLinearEquiv
      (fun g v => LinearMap.congr_fun (eA.toIntertwiningMap.isIntertwining' g) v) g _).1 hρv
  exact ⟨(χ g : ℂ), by simpa using hAv, hBv⟩

end LocalField

end Langlands.JacquetLanglands
