import Langlands.Covering.KazhdanPatterson.KPLeviBlockEquiv
import Langlands.Covering.KazhdanPatterson.KPTraceInfiniteSection
import Langlands.Covering.KazhdanPatterson.KPSUnitPowerDetectionProof
import Langlands.Global.ArchimedeanCharacterSmoothness

/-! # Infinite and finite factors of the idelic determinant-power subgroup -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Global NumberField GeneralLinear
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}

/-- In the ranks at least two allowed by the coprimality hypothesis,
every infinite idele is an `n`th power. -/
theorem infiniteIdele_root (hζ : (primitiveRoots n K).Nonempty) (hr : 0 < r)
    (h1 : KPMezoAssumptionOne n (r+1) c) (a : (InfiniteAdeles K)ˣ) :
    ∃ b : (InfiniteAdeles K)ˣ, b ^ n = a := by
  by_cases hn : 2 < n
  · have : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.mp
      (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hn
        ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec))
    let e : (InfiniteAdeles K)ˣ ≃* ((v : NumberField.InfinitePlace K) → v.Completionˣ) :=
      MulEquiv.piUnits
    have h (v : NumberField.InfinitePlace K) : ∃ b : v.Completionˣ, b ^ n = e a v :=
      mem_powMonoidHom_range_of_isTotallyComplex n v (e a v)
    choose b hb using h
    refine ⟨e.symm b,e.injective ?_⟩
    rw [map_pow, MulEquiv.apply_symm_apply]
    exact funext hb
  have h2 := (h1 2 (by decide) (by omega)).1
  have hne : n ≠ 2 := fun h => (by decide : ¬ Nat.Coprime 2 2) (h ▸ h2)
  have hpos := NeZero.pos n
  exact ⟨a,by rw [show n = 1 by omega, pow_one]⟩

variable (C : KPTraceCoverData hζ (r+1) c)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "A" => InfiniteAdelicGL K (r+1)

/-- The infinite projection of the determinant-power subgroup. -/
def powerInfiniteProjection : C.idelePower →* A :=
  (AdelicGL.infinite K (r+1)).toMonoidHom.comp ((P).comp C.idelePower.subtype)

/-- The part with trivial infinite projection, including the central kernel. -/
def finiteIdelePower : Subgroup C.idelePower := C.powerInfiniteProjection.ker

variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)

/-- Restrict the codomain of the infinite section using divisibility at infinity. -/
def infinitePowerLift : A →* C.idelePower :=
  (C.traceInfiniteMap hr h1).codRestrict C.idelePower fun a => by
    change ∃ b : Ideles K, b ^ n = AdelicGL.determinant K (r+1) (P (C.traceInfiniteMap hr h1 a))
    rw [C.projection_traceInfiniteMap, AdelicGL.determinant_ofInfinite]
    obtain ⟨b,hb⟩ := infiniteIdele_root hζ hr h1 (Matrix.GeneralLinearGroup.det a)
    exact ⟨infiniteIdelesInclusion K b, by rw [← map_pow,hb]⟩

theorem continuous_infinitePowerLift :
    letI := C.topology
    letI := C.datum.adelicTopology
    Continuous (C.infinitePowerLift hr h1) := by
  let := C.topology
  let := C.datum.adelicTopology
  exact (C.continuous_traceInfiniteMap hr h1).subtype_mk _

@[simp] theorem powerInfiniteProjection_lift (a : A) :
    C.powerInfiniteProjection (C.infinitePowerLift hr h1 a) = a := by
  change AdelicGL.infinite K (r+1) (P (C.traceInfiniteMap hr h1 a)) = a
  rw [C.projection_traceInfiniteMap,AdelicGL.infinite_ofInfinite]

theorem infinitePowerLift_commute (a : A) (b : C.finiteIdelePower) :
    Commute (C.infinitePowerLift hr h1 a) b.val :=
  Subtype.ext (C.traceInfiniteMap_commute hr h1 a b.val.val b.property).eq

theorem split_idelePower (x : C.idelePower) :
    ∃ (a : A) (b : C.finiteIdelePower), x = C.infinitePowerLift hr h1 a * b.val := by
  let a := C.powerInfiniteProjection x
  refine ⟨a,⟨(C.infinitePowerLift hr h1 a)⁻¹ * x,?_⟩,(mul_inv_cancel_left _ _).symm⟩
  change C.powerInfiniteProjection _ = 1
  rw [map_mul,map_inv,C.powerInfiniteProjection_lift]
  exact inv_mul_cancel _

end Langlands.KazhdanPatterson.KPTraceCoverData
