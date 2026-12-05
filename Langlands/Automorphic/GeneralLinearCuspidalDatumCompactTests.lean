import Langlands.Automorphic.GeneralLinearCuspidalDatumSquareIntegrable
import Langlands.Global.AdelicBlockCoefficientTensor
import Langlands.Global.AdelicBlockCompactAverageSections
import Langlands.Representation.Compact.Definitions

/-! # Averaged compact tests for general linear cuspidal data -/

noncomputable section

open NumberField
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000

namespace Langlands.Global.AdelicBlockScalarSections

open Langlands.Automorphic Langlands.GeneralLinear AdelicBlockParabolic PrimitiveAdelicHeight

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

private local instance (t : ℕ) : AddCommGroup (RationalInvariantFunctions F t) := Submodule.addCommGroup _
private local instance (t : ℕ) : AddCommGroup (ContinuousRationalFunctions F t) := Submodule.addCommGroup _
private local instance (t : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F t) := Submodule.addCommGroup _
private local instance (t : ℕ) : AddCommGroup (AutomorphicForms F t) := Submodule.addCommGroup _
private local instance (t : ℕ) : AddCommGroup (StableAutomorphicFunctions F t) := Submodule.addCommGroup _
local instance operatorSpaceAddCommGroup {t : ℕ} (S : OperatorRealization F t) :
    AddCommGroup S.Space := Submodule.addCommGroup _

private theorem exists_finiteDimensional_blockOrbit (S : OperatorRealization F n) (v : S.Space) :
    ∃ V : Submodule ℂ S.Space, FiniteDimensional ℂ V ∧
      ∀ (k : standardInfiniteCompact F n) (l : FiniteAdelicGL.standardIntegral F n),
        S.compactRepresentation k (S.finiteRepresentation l.val v) ∈ V := by
  let J := FiniteAdelicGL.standardIntegral F n
  let ρ := S.finiteRepresentation.comp J.toSubgroup.subtype
  let O := Langlands.Compact.orbit ρ v
  let : Finite O := Langlands.Compact.finite_orbit_of_smooth S.finiteRepresentation
    S.finiteRepresentation_isSmooth J (FiniteAdelicGL.standardIntegralCompact F n) v
  let E (w : O) := FiniteVectors.orbitSpan S.compactRepresentation w.val
  let : ∀ w : O, FiniteDimensional ℂ (E w) := fun w => S.compactRepresentation_isFiniteVector w.val
  refine ⟨⨆ w, E w, inferInstance, fun k l => ?_⟩
  let w : O := ⟨S.finiteRepresentation l.val v, ⟨l, rfl⟩⟩
  exact (le_iSup E w) (Submodule.subset_span ⟨k, rfl⟩)

variable (F) (B : BlockShape n) (S : ∀ i : Fin B.length, OperatorRealization F (B.size i))

local notation "H" => compactIntersection B F
local notation "M" => FullLevi F B

/-- Compact parabolic translates of a pure realized coefficient belong to a finite-dimensional
subspace of the realized Levi coefficients. -/
theorem exists_finiteDimensional_blockCoefficient_compact (v : ∀ i, (S i).Space) :
    ∃ V : Submodule ℂ (M → ℂ), FiniteDimensional ℂ V ∧ V ≤ coefficientValues F B S ∧
      ∀ h : H, (fun m => blockCoefficient F B S v (m * (B.leviProjection (Adeles F) h.val)⁻¹)) ∈ V := by
  choose V hdim hmem using fun i => exists_finiteDimensional_blockOrbit (S i) (v i)
  let : ∀ i, FiniteDimensional ℂ (V i) := hdim
  let T := (⨂[ℂ] i, V i)
  let : FiniteDimensional ℂ T := inferInstance
  let ev : T →ₗ[ℂ] (M → ℂ) :=
    (coefficientEvaluation F B S).comp (PiTensorProduct.map fun i => (V i).subtype)
  have hev : FiniteDimensional ℂ ev.range := Module.Finite.range ev
  refine ⟨ev.range, hev, ?_, ?_⟩
  · rw [← range_coefficientEvaluation]
    rintro _ ⟨t, rfl⟩
    exact ⟨PiTensorProduct.map (fun i => (V i).subtype) t, rfl⟩
  · intro h
    let c (i : Fin B.length) := compactLeviProjection B F h⁻¹ i
    let z (i : Fin B.length) := standardCompactProductEquiv F (B.size i) (c i)
    let w (i : Fin B.length) : V i :=
      ⟨(S i).compactRepresentation (z i).1 ((S i).finiteRepresentation (z i).2.val (v i)),
        hmem i (z i).1 (z i).2⟩
    refine ⟨PiTensorProduct.tprod ℂ w, ?_⟩
    change coefficientEvaluation F B S
        (PiTensorProduct.map (fun i => (V i).subtype) (PiTensorProduct.tprod ℂ w)) = _
    rw [PiTensorProduct.map_tprod, coefficientEvaluation_tprod]
    funext m
    apply Finset.prod_congr rfl
    intro i _
    simp only [w, Submodule.subtype_apply, OperatorRealization.evaluate_compactRepresentation,
      OperatorRealization.evaluate_finiteRepresentation, mul_assoc]
    have hc : AdelicGL.ofInfinite F (B.size i) (z i).1.val *
        AdelicGL.ofFinite F (B.size i) (z i).2.val =
        ((B.leviProjection (Adeles F) h.val)⁻¹) i := by
      rw [AdelicGL.ofInfinite_eq_pair, AdelicGL.ofFinite_eq_pair, AdelicGL.pair_mul, mul_one, one_mul,
        ← standardCompactProductEquiv_symm_val F (B.size i) (z i)]
      change ((standardCompactProductEquiv F (B.size i)).symm
        (standardCompactProductEquiv F (B.size i) (c i))).val = _
      rw [(standardCompactProductEquiv F (B.size i)).symm_apply_apply]
      change (B.leviProjection (Adeles F) h.val⁻¹) i = _
      rw [map_inv]
    rw [hc]
    rfl

end Langlands.Global.AdelicBlockScalarSections

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GeneralLinear AdelicBlockParabolic
  AdelicBlockScalarSections PrimitiveAdelicHeight Langlands.Archimedean

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = n)
  (S : ∀ j, CuspidalOperatorRealization F (d j))

local notation "B" => cuspidalDatumShape d hd
local notation "R" => datumRealizations d hd S
local notation "KF" => FiniteAdelicGL.standardIntegral F n

/-- Polynomial angular tests against pure block coefficients give sections of the same
cuspidal datum after compact averaging. -/
def GeneralLinearCuspidalDatumCompactTestStatement
    (J : OpenSubgroup (FiniteAdelicGL F n)) (hJ : J.toSubgroup ≤ (KF).toSubgroup) : Prop :=
  ∀ (v : ∀ j, (S j).Space) (p : ArchimedeanMatrix F n → ℂ) (b : KF → ℂ),
    p ∈ realCoordinatePolynomials (ArchimedeanMatrix F n) → Continuous b →
    (∀ l (j : J), b (l * Subgroup.inclusion hJ j) = b l) →
    ∃ φ : AdelicGL F n → ℂ, IsCuspidalDatumSection d hd S φ ∧
      normalizedSlice F B φ = compactAverageSlice F B
        (compactPolynomialTest F p b) (blockCoefficient F B R v)

theorem exists_cuspidalDatumSection_compactPolynomialAverage
    (J : OpenSubgroup (FiniteAdelicGL F n)) (hJ : J.toSubgroup ≤ (KF).toSubgroup) :
    GeneralLinearCuspidalDatumCompactTestStatement d hd S J hJ := by
  intro v p b hp hb hlevel
  have hv : Continuous (blockCoefficient F B R v) :=
    continuous_finsetProd _ fun j _ =>
      (ContinuousRationalFunctions.continuous_evaluate F (d j + 1)
        ((S j).realization.toContinuous (v j))).comp (continuous_apply j)
  obtain ⟨V, hdim, hV, hOrbit⟩ := exists_finiteDimensional_blockCoefficient_compact F B R v
  obtain ⟨f, hf, hsmooth, hJf, hfinite⟩ :=
    exists_smoothRealizedSection_compactPolynomialAverage F B R J hJ hp hb hv hlevel V hV hOrbit
  refine ⟨f.val, ⟨hsmooth, ⟨J, hJf⟩, hfinite, ?_, f.property.2⟩, hf⟩
  intro u g
  obtain ⟨p, hp, he⟩ := Subgroup.mem_map.mp u.property
  rw [← he]
  exact f.property.1 ⟨p, hp⟩ g

end Langlands.Automorphic.DiscreteHeckeIsolation
