import Langlands.Global.GeneralLinearResidualDatumPermutationOperator
import Langlands.Global.GeneralLinearResidualDatumPointProducts
import Langlands.Global.AdelicIntertwiningFiniteSpanProof
import Langlands.Global.EisensteinEvaluationMatrix

/-! # Finite interpolation for intermediate permutation operators -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily AdelicBlockEisensteinGeometry CuspidalPairEisenstein
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open Langlands.Analysis

/-- A basis inside the function space with coefficients given by evaluations. -/
theorem exists_interpolation_in_submodule {Y : Type*} (W : Submodule ℂ (Y → ℂ))
    [FiniteDimensional ℂ W] :
    ∃ (m : ℕ) (p : Fin m → Y) (v : Fin m → Y → ℂ), (∀ j, v j ∈ W) ∧
      ∀ f ∈ W, f = fun y => ∑ j, f (p j) * v j y := by
  obtain ⟨p, e, he⟩ := EisensteinJet.exists_evaluationEquiv W.subtype W.injective_subtype
  let v (j : Fin (Module.finrank ℂ W)) : W := e.symm (Pi.single j 1)
  refine ⟨_, p, fun j => (v j).val, fun j => (v j).property, fun f hf => ?_⟩
  have h : (∑ j, f (p j) • v j) = (⟨f, hf⟩ : W) := by
    apply e.injective
    simp only [map_sum, map_smul, v, e.apply_symm_apply]
    funext j
    rw [he]
    simp [Pi.single_apply]
  funext y
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using congrFun (congrArg Subtype.val h.symm) y

namespace DatumGramContour
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
variable {F : Type} [Field F] [NumberField F] {a b : ℕ}
    (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1) (hb : 0 < b)
local notation "N" => (a + 1)
local notation "G" => groupScheme (Fin N) (CommRingCat.of F)
local notation "B" => cuspidalDatumShape d hd
local notation "fam" => family F N
local notation "J" => blockIndex F N B
local notation "K₀" => standardCompactPoints F N
local notation "X" => (DatumCentreSpace d ×
  IntervalCentreEuclideanSpace (fun _ : Fin b => 1) (fun j => d j + 1))
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : ∀ I, Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  fun I => ((fam).rootPresentation I).mono_groupHom_f

/-- The whole intermediate output as a function on the adelic group. -/
def permutationOutput (φ : AdelicGL F N → ℂ) (w : Equiv.Perm (Fin b)) (x : X) :
    AdelicGroupPoints F G → ℂ :=
  datumPermutationOperator F B w (φ ∘ adelicHomeomorph F N) (singletonParameter d hb x)

/-- Span of actual outputs at sufficiently separated real centres. -/
def permutationSpan (φ : AdelicGL F N → ℂ) (w : Equiv.Perm (Fin b)) (A : ℝ) :
    Submodule ℂ (AdelicGroupPoints F G → ℂ) :=
  Submodule.span ℂ {v | ∃ x : X, (∀ j k, j < k → A < x.1.val j - x.1.val k) ∧
    v = permutationOutput d hd hb φ w x}

variable {d hd hb} {φ : AdelicGL F (a + 1) → ℂ} {w : Equiv.Perm (Fin b)}

theorem permutationOutput_mem_span {A : ℝ}
    {x : DatumCentreSpace d × IntervalCentreEuclideanSpace (datumSingletonChart d hb).m
      (datumSingletonChart d hb).d} (hx : ∀ j k, j < k → A < x.1.val j - x.1.val k) :
    permutationOutput d hd hb φ w x ∈ permutationSpan d hd hb φ w A :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem permutationSpan_anti {A T : ℝ} (h : A ≤ T) :
    permutationSpan d hd hb φ w T ≤ permutationSpan d hd hb φ w A := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  exact permutationOutput_mem_span fun j k hjk => h.trans_lt (hx j k hjk)

variable (C : DatumGramContour F a d hd) (hb w) [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)}
local notation "I'" => blockIndex F N
  (Langlands.GeneralLinear.BlockShape.permute (cuspidalDatumShape d hd) (Equiv.symm w))

include C in
set_option maxHeartbeats 4800000 in
/-- The finite span theorem applies at every prefix of a reduced word. -/
theorem exists_finiteDimensional_permutationSpan
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ) :
    ∃ A : ℝ, FiniteDimensional ℂ (permutationSpan d hd hb φ w A) := by
  let rho := MatrixRepresentation.standard (Fin N) (CommRingCat.of F)
  have hρ : IsClosedSubgroup rho := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let hs := (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  let hcalc := adelicDifferentialCommutator_of_smooth F G hs
  have ht := hφ.isSquareIntegrableInducedForm_family (Nat.succ_pos a) hS hs hcalc
  have hA := ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
  have hT := (fam).maximalSplit.isSplitSubtorus.1
  obtain ⟨m, ψ, _, R, hR⟩ := intertwiningFiniteSpan F G ((fam).P J) ((fam).M J)
    ((fam).U J) ((fam).P I') ((fam).M I') ((fam).U I') ((fam).A J) ((fam).p J)
    ((fam).iU J) ((fam).l J) ((fam).a J) ((fam).rootPresentation J) hA hT
    ((fam).p I') ((fam).iU I') ((fam).l I') (datumBlockRetraction F ((B).permute w.symm))
    (datumBlockNormalizer B F w.symm).val (datumBlockConjugation F B w) (fam).connectedReductive
    ((fam).isUnipotentRadical J) ((fam).isCompatible I').parabolic ((fam).isUnipotentRadical I')
    ((fam).isCompatible I').levi ((fam).isIso_subgroupMultiplication_levi_radical I')
    (datumBlockRetraction_spec F _) (datumBlockConjugation_spec F B w) K₀
    (isIwasawaCompact_p F N J) (isIwasawaCompact_p F N I') rho hs hcalc (φ ∘ adelicHomeomorph F N)
    (standardCompactPoints_isMaximalCompact F N) hρ ht.1
  obtain ⟨A, hgap⟩ := C.exists_gap_regularAt R
  let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range ψ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range ψ)
  refine ⟨A, Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range ψ)) ?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u, v⟩, hu, rfl⟩
  obtain ⟨x, rfl⟩ := (datumSingletonEquiv d).surjective v
  unfold permutationOutput singletonParameter datumPermutationOperator
  dsimp only
  erw [datumSingletonChart_parameter d hb u x, ← C.point_centrePoint u x]
  exact hR (C.point (C.centreEquiv.symm u) (C.imaginaryEquiv.symm x))
    ((EisensteinLine.isRegularParameter_add_imaginaryParameter
    ((fam).rootPresentation J) hA hT _ _).mpr (hgap u hu))

include C in
/-- Finite reconstruction on a chamber, with every interpolation vector in the
span cut out by the prescribed lower bound on gaps. -/
theorem exists_permutationInterpolation
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ)
    (A₀ : ℝ) :
    ∃ (T : ℝ) (m : ℕ) (p : Fin m → AdelicGroupPoints F G)
      (v : Fin m → AdelicGroupPoints F G → ℂ), A₀ ≤ T ∧
      (∀ j, v j ∈ permutationSpan d hd hb φ w A₀) ∧
      ∀ x : X, (∀ j k, j < k → T < x.1.val j - x.1.val k) →
        permutationOutput d hd hb φ w x =
          fun y => ∑ j, permutationOutput d hd hb φ w x (p j) * v j y := by
  obtain ⟨A, hA⟩ := C.exists_finiteDimensional_permutationSpan hb w hS hφ
  let T := max A₀ A
  let W := permutationSpan d hd hb φ w T
  let : FiniteDimensional ℂ W :=
    Submodule.finiteDimensional_of_le (permutationSpan_anti (le_max_right A₀ A))
  obtain ⟨m, p, v, hv, he⟩ := exists_interpolation_in_submodule W
  refine ⟨T, m, p, v, le_max_left _ _, fun j => ?_, fun x hx => ?_⟩
  · exact permutationSpan_anti (le_max_left A₀ A) (hv j)
  · exact he _ (permutationOutput_mem_span hx)

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
