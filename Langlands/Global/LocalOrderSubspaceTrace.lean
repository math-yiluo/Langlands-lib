import Langlands.Global.SimilitudeLocalSplitTraceHaar
import Langlands.Global.SimilitudeOrderCompletion
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! # Trace volume of local order lattices in rational subspaces -/

noncomputable section

open Function MeasureTheory Module Set
open IsDedekindDomain (FiniteAdeleRing)
open Langlands.Algebra Langlands.Shimura.AlgebraInvolution
open scoped BigOperators ENNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Global.RationalLattice

local notation "V" => FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v

private local instance (priority := high) (v : V) : Algebra ℚ (K v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
    (NumberField.RingOfIntegers ℚ) ℚ v

private local instance (v : V) : NontriviallyNormedField (K v) :=
  Langlands.Shimura.completionNormedField v

private theorem eventually_mapsTo_localCoordinateLattice
    {E F ι κ : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℚ E] [Module ℚ F]
    [Fintype ι] [Fintype κ] (a : Basis ι ℚ E) (b : Basis κ ℚ F) (f : E →ₗ[ℚ] F) :
    ∀ᶠ v : V in Filter.cofinite,
      Set.MapsTo (f.baseChange (K v)) (localCoordinateLattice v (a.baseChange (K v)))
        (localCoordinateLattice v (b.baseChange (K v))) := by
  have h : ∀ᶠ v : V in Filter.cofinite, ∀ i j,
      algebraMap ℚ (K v) (b.repr (f (a i)) j) ∈ v.adicCompletionIntegers ℚ :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      FiniteAdeleRing.cofinite_mem_adicCompletionIntegers
        (algebraMap ℚ (FiniteAdeles ℚ) (b.repr (f (a i)) j))
  filter_upwards [h] with v hv x hx j
  have hx' (i : ι) : (a.baseChange (K v)).repr x i ∈ v.adicCompletionIntegers ℚ := hx i
  change (b.baseChange (K v)).repr (f.baseChange (K v) x) j ∈ v.adicCompletionIntegers ℚ
  rw [← congrArg (fun z => (b.baseChange (K v)).repr (f.baseChange (K v) z) j)
    ((a.baseChange (K v)).sum_repr x)]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Basis.baseChange_apply, LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one]
  exact (v.adicCompletionIntegers ℚ).sum_mem fun i _ =>
    mul_mem (hx' i) (hv i j)

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]

/-- The lattice obtained by intersecting the completed order with the scalar
extension of a rational subspace. -/
def localOrderSubspaceLattice (v : V) (Λ : Subring B) (P : Submodule ℚ B) :
    Set (P.baseChange (K v)) :=
  {x | (x : K v ⊗[ℚ] B) ∈ localCompletedOrder Λ v}

/-- At almost all finite places, any rational basis of the subspace gives
integral coordinates on the intersection with the completed order. -/
theorem eventually_localOrderSubspaceLattice_eq (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (P : Submodule ℚ B) {n : ℕ} (b : Basis (Fin n) ℚ P) :
    ∀ᶠ v : V in Filter.cofinite,
      localOrderSubspaceLattice v Λ P = localCoordinateLattice v
        ((b.baseChange (K v)).map (Submodule.toBaseChange.toLinearEquiv (K v) P)) := by
  obtain ⟨a, ha⟩ := exists_order_basis_span Λ hfg hspan
  obtain ⟨p, hp⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  filter_upwards [eventually_mapsTo_localCoordinateLattice a b p,
    eventually_mapsTo_localCoordinateLattice b a P.subtype] with v hpv hiv
  let e := Submodule.toBaseChange.toLinearEquiv (K v) P
  let c := (b.baseChange (K v)).map e
  ext x
  let y := e.symm x
  have hy : P.subtype.baseChange (K v) y = (x : K v ⊗[ℚ] B) := by
    change (e y : K v ⊗[ℚ] B) = x
    rw [e.apply_symm_apply x]
  have hpy : p.baseChange (K v) (x : K v ⊗[ℚ] B) = y := by
    rw [← hy, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hp,
      LinearMap.baseChange_id, LinearMap.id_apply]
  have hx : x ∈ localCoordinateLattice v c ↔
      y ∈ localCoordinateLattice v (b.baseChange (K v)) := by
    rfl
  change x ∈ localOrderSubspaceLattice v Λ P ↔ x ∈ localCoordinateLattice v c
  rw [hx]
  change (x : K v ⊗[ℚ] B) ∈ localCompletedOrder Λ v ↔ _
  rw [mem_localCompletedOrder ha]
  change (x : K v ⊗[ℚ] B) ∈ localCoordinateLattice v (a.baseChange (K v)) ↔ _
  constructor
  · intro hm
    simpa only [hpy] using hpv hm
  · intro hm
    simpa only [hy] using hiv hm

private local instance (v : V) : TopologicalSpace (K v ⊗[ℚ] B) :=
  moduleTopology (K v) _
private local instance (v : V) (P : Submodule (K v) (K v ⊗[ℚ] B)) : MeasurableSpace P :=
  borel P

/-- For a nondegenerate restricted trace form the order lattice in the
subspace has trace Haar mass one at almost all finite places. -/
theorem eventually_measure_localOrderSubspaceLattice_eq_one (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (P : Submodule ℚ B) (hP : ((regularTraceForm ℚ B).restrict P).Nondegenerate) :
    ∀ᶠ v : V in Filter.cofinite,
      localSubspaceTraceHaar v P hP (localOrderSubspaceLattice v Λ P) = 1 := by
  let b := finBasis ℚ P
  let d := (((regularTraceForm ℚ B).restrict P).toMatrix b).det
  have hd : d ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hP
  let e : V ≃ NumberField.FinitePlace ℚ := NumberField.FinitePlace.equivHeightOneSpectrum.symm
  have hf : (mulSupport (fun v : V => ‖algebraMap ℚ (K v) d‖)).Finite :=
    (NumberField.FinitePlace.hasFiniteMulSupport hd).preimage e.injective.injOn
  have hnorm : ∀ᶠ v : V in Filter.cofinite, ‖algebraMap ℚ (K v) d‖ = 1 :=
    Filter.eventually_cofinite.mpr hf
  filter_upwards [eventually_localOrderSubspaceLattice_eq Λ hfg hspan P b, hnorm] with v hlat hv
  rw [hlat, (localSubspaceTraceHaar_spec v P hP).2, localSubspaceTraceForm,
    det_regularTraceForm_restrict_baseChange]
  change ENNReal.ofReal (Real.sqrt ‖algebraMap ℚ (K v) d‖) = 1
  rw [hv, Real.sqrt_one, ENNReal.ofReal_one]

end Langlands.Global.RationalLattice
