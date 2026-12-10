import Langlands.BaseChange.Unitary.SimilitudeEtaleSphericalTransfer
import Langlands.BaseChange.Unitary.SimilitudeSplitStableReduction
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor

/-! # Spherical tensors and the split similitude unit identity -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Unramified Langlands.CharZeroLocalField
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

section Supplied

variable {p : ℕ} [Fact p.Prime] {K : PadicField p}

/-- Point evaluation of a canonical spherical Hecke test. -/
def sphericalValue (r : ℕ) (f : SphericalHeckeAlgebra K r)
    (g : GeneralLinear (r + 1) K.Carrier) : ℂ := f g

/-- View a canonical spherical Hecke test in the supplied topology. -/
def suppliedSphericalTest (T : K.TopologicalData) (r : ℕ)
    (f : SphericalHeckeAlgebra K r) :
    letI := T.topology
    SchwartzBruhat (GeneralLinear (r + 1) K.Carrier) := by
  have h := T.eq_canonicalTopologicalData
  subst T
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.valuativeRel
  let := K.canonicalTopologicalData.localField
  let : MeasurableSpace (GeneralLinear (r + 1) K.Carrier) := borel _
  let : BorelSpace (GeneralLinear (r + 1) K.Carrier) := ⟨rfl⟩
  exact (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar K r) (sphericalOpenSubgroup K r)
    (sphericalOpenSubgroup_isCompact K r) f).val

@[simp] theorem suppliedSphericalTest_apply (T : K.TopologicalData) (r : ℕ)
    (f : SphericalHeckeAlgebra K r) (g : GeneralLinear (r + 1) K.Carrier) :
    letI := T.topology
    suppliedSphericalTest T r f g = sphericalValue r f g := by
  have h := T.eq_canonicalTopologicalData
  subst T
  rfl

theorem sphericalOne_apply_integral (T : K.TopologicalData) (r : ℕ)
    (g : GeneralLinear (r + 1) K.Carrier) :
    sphericalValue r (1 : SphericalHeckeAlgebra K r) g =
      (GeneralLinearGroup.integralSubgroup (Fin (r + 1)) T.toLocalFieldData.Integers :
        Set (GeneralLinear (r + 1) K.Carrier)).indicator (fun _ => 1) g := by
  have h := T.eq_canonicalTopologicalData
  subst T
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.valuativeRel
  let := K.canonicalTopologicalData.localField
  let : MeasurableSpace (GeneralLinear (r + 1) K.Carrier) := borel _
  let : BorelSpace (GeneralLinear (r + 1) K.Carrier) := ⟨rfl⟩
  rw [sphericalValue, Hecke.HeckeAlgebra.Corner.one_apply, sphericalHaar_real_self,
    Complex.ofReal_one, inv_one, one_mul]
  exact congrArg (fun J : Subgroup (GeneralLinear (r + 1) K.Carrier) =>
    (J : Set (GeneralLinear (r + 1) K.Carrier)).indicator (fun _ => (1 : ℂ)) g)
    (sphericalOpenSubgroup_eq_integralGL K r)

end Supplied

namespace UnramifiedEtaleCoordinates.Cycle

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {E : UnramifiedEtaleCoordinates F} {σ : E.L ≃ₐ[F] E.L}
  {l : ℕ} (A : E.Cycle σ l)

/-- The upper test on the coefficient algebra formed from a tuple of spherical tests. -/
def upperSphericalTensor (r : ℕ)
    (ψ : Fin (A.lengthPred + 1) → SphericalHeckeAlgebra A.fieldPadic r) :
    SchwartzBruhat (GeneralLinear (r + 1) E.L) :=
  Hecke.TestFunction.pullback (A.linearCoordinates (r + 1)).toHomeomorph
    (SchwartzBruhat.piTensor fun i => suppliedSphericalTest A.fieldPadicData r (ψ i))

@[simp] theorem upperSphericalTensor_apply (r : ℕ)
    (ψ : Fin (A.lengthPred + 1) → SphericalHeckeAlgebra A.fieldPadic r)
    (g : GeneralLinear (r + 1) E.L) :
    A.upperSphericalTensor r ψ g = ∏ i, sphericalValue r (ψ i) (A.linearCoordinates (r + 1) g i) := by
  change (∏ i, suppliedSphericalTest A.fieldPadicData r (ψ i) (A.linearCoordinates (r + 1) g i)) = _
  exact Finset.prod_congr rfl fun i _ =>
    suppliedSphericalTest_apply A.fieldPadicData r (ψ i) (A.linearCoordinates (r + 1) g i)

end UnramifiedEtaleCoordinates.Cycle

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {r : ℕ} (D : UnramifiedSimilitudeDatum F (r + 1))
  (A : D.extension.Cycle D.generator D.degree)

/-- A spherical tensor in both split factors of the cyclic upper group. -/
structure SplitSphericalTensor where
  linear : Fin (A.lengthPred + 1) → SphericalHeckeAlgebra A.fieldPadic r
  multiplier : Fin (A.lengthPred + 1) → SphericalHeckeAlgebra A.fieldPadic 0

namespace SplitSphericalTensor

variable {D A}

/-- The general linear fundamental lemma gives concordance of the two transferred
factor tensors. -/
def toConcordant (t : SplitSphericalTensor D A) : SplitConcordantTensor D where
  baseLinear := suppliedSphericalTest (CharZeroLocalField.topologicalData F) r
    (A.fieldBaseChange r (List.ofFn t.linear).prod)
  baseMultiplier := suppliedSphericalTest (CharZeroLocalField.topologicalData F) 0
    (A.fieldBaseChange 0 (List.ofFn t.multiplier).prod)
  upperLinear := A.upperSphericalTensor r t.linear
  upperMultiplier := A.upperSphericalTensor 0 t.multiplier
  linearConcordant := by
    have h := A.areConcordant_sphericalTensor D.cyclic r t.linear
    rw [show (A.upperSphericalTensor r t.linear : _ → ℂ) = _ from
      funext (A.upperSphericalTensor_apply r t.linear),
      show (suppliedSphericalTest (CharZeroLocalField.topologicalData F) r
        (A.fieldBaseChange r (List.ofFn t.linear).prod) : _ → ℂ) = _ from funext
          (suppliedSphericalTest_apply (CharZeroLocalField.topologicalData F) r _)]
    exact h
  multiplierConcordant := by
    have h := A.areConcordant_sphericalTensor D.cyclic 0 t.multiplier
    rw [show (A.upperSphericalTensor 0 t.multiplier : _ → ℂ) = _ from
      funext (A.upperSphericalTensor_apply 0 t.multiplier),
      show (suppliedSphericalTest (CharZeroLocalField.topologicalData F) 0
        (A.fieldBaseChange 0 (List.ofFn t.multiplier).prod) : _ → ℂ) = _ from funext
          (suppliedSphericalTest_apply (CharZeroLocalField.topologicalData F) 0 _)]
    exact h

theorem toConcordant_baseFunction (t : SplitSphericalTensor D A)
    (P : D.base.SplitCoefficients) (g : D.base.G) :
    t.toConcordant.baseFunction P g =
      sphericalValue r (A.fieldBaseChange r (List.ofFn t.linear).prod) (P.groupLinearEquiv g).1 *
      sphericalValue 0 (A.fieldBaseChange 0 (List.ofFn t.multiplier).prod) (P.groupLinearEquiv g).2 := by
  unfold SplitConcordantTensor.baseFunction
  exact congrArg₂ (· * ·)
    (suppliedSphericalTest_apply (CharZeroLocalField.topologicalData F) r _ (P.groupLinearEquiv g).1)
    (suppliedSphericalTest_apply (CharZeroLocalField.topologicalData F) 0 _ (P.groupLinearEquiv g).2)

theorem toConcordant_upperFunction (t : SplitSphericalTensor D A)
    (P : D.base.SplitCoefficients) (g : D.upper.G) :
    t.toConcordant.upperFunction P g =
      let a := (D.upperSplitCoefficients P).groupLinearEquiv g
      (∏ i, sphericalValue r (t.linear i) (A.linearCoordinates (r + 1) a.1 i)) *
        (∏ i, sphericalValue 0 (t.multiplier i) (A.linearCoordinates 1 a.2 i)) := by
  unfold SplitConcordantTensor.upperFunction
  simp only [toConcordant, UnramifiedEtaleCoordinates.Cycle.upperSphericalTensor_apply]

variable (D A)

/-- The tensor with the spherical unit in every component and both ranks. -/
def unit : SplitSphericalTensor D A := ⟨fun _ => 1, fun _ => 1⟩

private theorem baseChange_unit_product (s : ℕ) :
    A.fieldBaseChange s (List.ofFn
      (fun _ : Fin (A.lengthPred + 1) => (1 : SphericalHeckeAlgebra A.fieldPadic s))).prod = 1 := by
  rw [List.prod_eq_one, map_one]
  intro x hx
  obtain ⟨_, he⟩ := List.mem_ofFn.mp hx
  exact he.symm

private theorem product_indicator_one {X Y Z : Type*} {S : Set X} {U : Set Y} {V : Set Z}
    {x : X} {y : Y} {z : Z} (h : x ∈ S ↔ y ∈ U ∧ z ∈ V) :
    U.indicator (fun _ => (1 : ℂ)) y * V.indicator (fun _ => (1 : ℂ)) z =
      S.indicator (fun _ => (1 : ℂ)) x := by
  by_cases hy : y ∈ U <;> by_cases hz : z ∈ V <;> simp [h, hy, hz]

theorem unit_baseFunction (P : D.base.SplitCoefficients) (g : D.base.G) :
    (unit D A).toConcordant.baseFunction P g = D.base.sphericalUnit g := by
  classical
  let T := CharZeroLocalField.topologicalData F
  let : T2Space F := (LocalFieldData.ofInstances F).fieldT2
  rw [toConcordant_baseFunction]
  simp only [unit, baseChange_unit_product,
    SimilitudeModel.sphericalUnit, Hecke.TestFunction.subgroupIndicator_apply]
  have hK := P.groupLinearEquiv_mem_K_iff (LocalFieldData.ofInstances F).Integers
    (HasCompactPowers.iff_mem_integers (LocalFieldData.ofInstances F)) g
  have hcheck : g ∈ D.base.K.openSubgroup ↔
      (P.groupLinearEquiv g).1 ∈ GeneralLinearGroup.integralSubgroup (Fin (r + 1)) T.toLocalFieldData.Integers ∧
      (P.groupLinearEquiv g).2 ∈ GeneralLinearGroup.integralSubgroup (Fin 1) T.toLocalFieldData.Integers := hK
  exact (congrArg₂ (· * ·) (sphericalOne_apply_integral T r (P.groupLinearEquiv g).1)
    (sphericalOne_apply_integral T 0 (P.groupLinearEquiv g).2)).trans (product_indicator_one hcheck)

set_option maxHeartbeats 600000 in
theorem unit_upperFunction (P : D.base.SplitCoefficients) (g : D.upper.G) :
    (unit D A).toConcordant.upperFunction P g = D.upper.sphericalUnit g := by
  classical
  let T := A.fieldPadicData
  let E := D.extension
  let Q := D.upperSplitCoefficients P
  let (i : E.I) : T2Space (E.B i) := (E.localData i).fieldT2
  let : T2Space E.L := inferInstanceAs (T2Space (∀ i, E.B i))
  let a := Q.groupLinearEquiv g
  rw [toConcordant_upperFunction]
  simp only [unit, SimilitudeModel.sphericalUnit, Hecke.TestFunction.subgroupIndicator_apply]
  have h (s : ℕ) (x : GeneralLinear (s + 1) E.L) :
      (∏ i : Fin (A.lengthPred + 1), sphericalValue s (1 : SphericalHeckeAlgebra A.fieldPadic s)
        (A.linearCoordinates (s + 1) x i)) =
      if x ∈ GeneralLinearGroup.integralSubgroup (Fin (s + 1)) E.integralCoefficients then 1 else 0 := by
    have he := A.linearCoordinates_integral_iff (s + 1) x
    by_cases hx : x ∈ GeneralLinearGroup.integralSubgroup (Fin (s + 1)) E.integralCoefficients
    · rw [ite_eq_left hx]
      apply Finset.prod_eq_one
      intro i _
      exact (sphericalOne_apply_integral T s _).trans (Set.indicator_of_mem ((he.mpr hx) i) _)
    · obtain ⟨i, hi⟩ := not_forall.mp (mt he.mp hx)
      rw [ite_eq_right hx]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact (sphericalOne_apply_integral T s _).trans (Set.indicator_of_notMem hi _)
  change (∏ i, sphericalValue r (1 : SphericalHeckeAlgebra A.fieldPadic r)
      (A.linearCoordinates (r + 1) a.1 i)) *
      (∏ i, sphericalValue 0 (1 : SphericalHeckeAlgebra A.fieldPadic 0) (A.linearCoordinates 1 a.2 i)) = _
  rw [h r a.1, h 0 a.2]
  exact product_indicator_one
    (Q.groupLinearEquiv_mem_K_iff E.integralCoefficients E.hasCompactPowers_iff g)

end SplitSphericalTensor

end UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- The split regular unit fundamental lemma, via the spherical unit tensors in both ranks. -/
theorem UnramifiedSimilitudeDatum.regularUnitFundamentalLemma_of_split (P : D.base.SplitCoefficients) :
    RegularStableMatching D D.base.sphericalUnit D.upper.sphericalUnit := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let A := D.extension.cycle D.cyclic
  let t := UnramifiedSimilitudeDatum.SplitSphericalTensor.unit D A
  apply D.regularStableMatching_of_splitTensorExpansion P
  refine ⟨1, fun _ => t.toConcordant, fun g => ?_, fun g => ?_⟩
  · rw [Fin.sum_univ_one]
    exact (UnramifiedSimilitudeDatum.SplitSphericalTensor.unit_baseFunction D A P g).symm
  · rw [Fin.sum_univ_one]
    exact (UnramifiedSimilitudeDatum.SplitSphericalTensor.unit_upperFunction D A P g).symm

end Langlands.BaseChange.Unitary
