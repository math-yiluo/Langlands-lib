import Langlands.Covering.KazhdanPatterson.KPRationalApproximation
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.Covering.KazhdanPatterson.KPTraceEllipticCut
import Langlands.Covering.KazhdanPatterson.BlockScalarCommutator
import Langlands.BaseChange.NormNeighbourhood
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.Global.CompletionPadic

/-! # Rational regular elliptic points integral outside a prescribed set -/

noncomputable section
namespace Langlands.KazhdanPatterson
open Global Filter JacquetLanglands
open scoped _root_.Topology
open GeneralLinear (scalar determinant scalarContinuous determinantContinuous)

/-- Removing the scalar determinant from an appropriate power gives regular
elliptic determinant-one points arbitrarily close to the identity. -/
theorem kpRegularElliptic_det_one {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} (hn : 0 < n)
    {U : Set (GeneralLinear n F)} (hU : U ∈ 𝓝 1) :
    ∃ g ∈ U, IsRegularElliptic g ∧ g.val.det = 1 := by
  let f : GeneralLinear n F → GeneralLinear n F := fun x => scalar (determinant x)⁻¹ * x ^ n
  have hf : Continuous f :=
    (scalarContinuous.continuous.comp determinantContinuous.continuous.inv).mul (continuous_id.pow n)
  have h1 : f 1 = 1 := by simp [f]
  have hP : (fun x : GeneralLinear n F => x ^ n) '' (f ⁻¹' U) ∈ 𝓝 1 := by
    rw [← localFieldPowerMapOpenAtOne_generalLinear n (Nat.cast_ne_zero.mpr hn.ne' : (n : F) ≠ 0) n]
    exact image_mem_map ((hf.tendsto' 1 1 h1) hU)
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := (BaseChange.normNeighbourhood.{0,0} F n).1 hn _ hP
  refine ⟨f x,hx,(kpTrace_elliptic_scalar_iff _ _).mpr he,?_⟩
  have h : determinant (f x) = 1 := by
    dsimp only [f]
    rw [map_mul,determinant_scalar_eq_pow,inv_pow,map_pow,inv_mul_cancel]
  exact congrArg Units.val h

/-- Prescribe at each of a finite set of places a property holding for all
regular elliptic points sufficiently near the identity. -/
def KPRegularRationalOrbitStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → ∀ (S : Finset (FinitePlace K))
    (P : ∀ v, FiniteLocalGL K n v → Prop),
    (∀ v ∈ S, ∀ᶠ g in 𝓝 (1 : FiniteLocalGL K n v), IsRegularElliptic g → P v g) →
    ∃ q : RationalGL K n, q.val.det = 1 ∧
      (∀ v ∈ S, let g := Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K v)) q
                IsRegularElliptic g ∧ P v g) ∧
      ∀ v ∉ S, Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K v)) q ∈
        FiniteAdelicGL.localIntegral K n v

theorem kpRegularRationalOrbit : KPRegularRationalOrbitStatement := by
  intro K _ _ n hn S P hp
  let U (v : FinitePlace K) := interior {g : FiniteLocalGL K n v | IsRegularElliptic g → P v g}
  let V (v : FinitePlace K) := U v ∩ {g : FiniteLocalGL K n v | IsRegularElliptic g}
  have hV (v : FinitePlace K) (hv : v ∈ S) : IsOpen (V v) ∧ ∃ g ∈ V v, g.val.det = 1 := by
    let : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
    have : IsNonarchimedeanLocalField (v.adicCompletion K) := (CompletionPadic.topologicalData v).localField
    have : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
    have hU : U v ∈ 𝓝 1 := interior_mem_nhds.mpr (hp v hv)
    obtain ⟨g,hg,he,hd⟩ := kpRegularElliptic_det_one hn hU
    exact ⟨isOpen_interior.inter (BaseChange.isOpen_regularElliptic _ _),g,⟨hg,he⟩,hd⟩
  obtain ⟨q,hq,hv,ho⟩ := kpRationalApproximation K n S V (fun v h => (hV v h).1) (fun v h => (hV v h).2)
  exact ⟨q,hq,fun v h => ⟨(hv v h).2,interior_subset (hv v h).1 (hv v h).2⟩,ho⟩

#check KPRegularRationalOrbitStatement
end Langlands.KazhdanPatterson
