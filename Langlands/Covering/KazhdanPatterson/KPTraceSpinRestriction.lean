import Langlands.Covering.KazhdanPatterson.KPTraceSpinDeterminant
import Langlands.Covering.KazhdanPatterson.KPTraceSpinTest
import Langlands.Covering.KazhdanPatterson.KPTraceSpinType
import Langlands.Covering.CentralCoverPullback
import Langlands.GroupTheory.CoveringBaseChange

/-! # Restricting spin coefficients and pulling back real spin covers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.QuadraticForm (cliffordOrthogonalBasis)
open Langlands.QuadraticForm.CliffordSpinLift (unit)
open Langlands.Covering.CentralCover
open KPArchRadial
open scoped Classical Matrix.Norms.Operator

private noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
variable {m n : ℕ}
local notation:max "Q" k:max => (realSpinForm k)
local notation:max "A" k:max => (CliffordAlgebra (Q k))
local notation:max "S" k:max => (RealCliffordSpin k)
local notation:max "L" k:max => (GeneralLinear k ℝ)
local notation:max "B" k:max => (cliffordOrthogonalBasis (Q k) (Pi.basisFun ℝ (Fin k)))

theorem isSpinCoefficient_iff_linear {H : S m → ℂ} :
    IsSpinCoefficient H ↔ ∃ φ : A m →ₗ[ℝ] ℂ, ∀ s, H s = φ (unit (Q m) s) := by
  constructor
  · intro h
    refine ⟨∑ T : RealSpinIndex m, ((B m).coord T.val).smulRight (H (realSpinBasis m T)⁻¹), ?_⟩
    intro s
    rw [h s, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [realSpinTrace_mul_comm, realSpinTrace_basis]
    rfl
  rintro ⟨φ,hφ⟩ s
  let g := fun T : Finset (Fin m) => (B m).repr (unit (Q m) s : A m) T • φ (B m T)
  have hz : (∑ T : {T : Finset (Fin m) // ¬Even T.card}, g T.val) = 0 :=
    Finset.sum_eq_zero fun T _ => by simp [g, realSpinUnit_odd m s T.val T.property]
  have he := Fintype.sum_subtype_add_sum_subtype (fun T : Finset (Fin m) => Even T.card) g
  rw [hz, add_zero] at he
  rw [hφ]
  conv_lhs => rw [← (B m).sum_repr (unit (Q m) s : A m), map_sum]
  simp only [map_smul]
  refine he.symm.trans ?_
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [hφ, realSpinTrace_mul_comm, realSpinTrace_basis, realSpinBasis_inv_unit]

theorem IsSpinCoefficient.realSpinBlock {H : RealCliffordSpin (m+1) → ℂ}
    (h : IsSpinCoefficient H) : IsSpinCoefficient (H ∘ KPArchRadial.realSpinBlock) := by
  obtain ⟨φ,hφ⟩ := isSpinCoefficient_iff_linear.mp h
  refine isSpinCoefficient_iff_linear.mpr
    ⟨φ.comp (CliffordAlgebra.map (realSpinCons m)).toLinearMap, fun s => ?_⟩
  exact hφ _

/-- A continuous homomorphism of real general linear groups with a compatible
map on spin groups preserving scalars and restricting spin coefficients. -/
structure RealSpinRestriction (n m : ℕ) where
  i : L n →* L m
  continuous_i : Continuous i
  j : S n →* S m
  continuous_j : Continuous j
  project : ∀ s, realSpinLinear m (j s) = i (realSpinLinear n s)
  scalar : ∀ a, j (realCliffordSpinScalar n a) = realCliffordSpinScalar m a
  restrict : ∀ {H : S m → ℂ}, IsSpinCoefficient H → IsSpinCoefficient (H ∘ j)

namespace RealSpinRestriction
variable {E : Type} [Group E] [TopologicalSpace E]
    (R : RealSpinRestriction n m) (D : RealSpinCover m E)
local notation "P" => CoverPullback D.proj R.i
local notation "p" => coverPullbackProjection D.proj R.i
local notation "J" => coverPullbackToAmbient D.proj R.i

/-- The embedded spin group in the fibre product. -/
def spin : S n →* P :=
  ((D.j.comp R.j).prod (realSpinLinear n)).codRestrict (coverPullbackSubgroup D.proj R.i)
    (fun s => by
      change D.proj (D.j (R.j s)) = R.i (realSpinLinear n s)
      rw [← R.project]
      exact Units.ext (D.proj_j _))

theorem continuous_spin : Continuous (R.spin D) :=
  ((D.continuous_j.comp R.continuous_j).prodMk (continuous_realSpinLinear n)).subtype_mk _

theorem injective_spin : Function.Injective (R.spin D) := by
  apply (injective_iff_map_eq_one _).mpr
  intro s hs
  have hk : s ∈ (realCliffordSpinScalar n).range := by
    rw [range_realCliffordSpinScalar, MonoidHom.mem_ker]
    exact Subtype.ext (congrArg Units.val (show realSpinLinear n s = 1 from congrArg p hs))
  obtain ⟨a,rfl⟩ := hk
  have ha : D.j (R.j (realCliffordSpinScalar n a)) = 1 := congrArg J hs
  rw [R.scalar, ← D.j.map_one, D.injective_j.eq_iff, ← (realCliffordSpinScalar m).map_one,
    (realCliffordSpinScalar_injective m).eq_iff] at ha
  rw [ha, map_one]

theorem kernel : (p).ker ≤ (R.spin D).range := by
  intro x hx
  have he : p x = 1 := MonoidHom.mem_ker.mp hx
  have hk : J x ∈ D.proj.ker := by rw [MonoidHom.mem_ker, coverPullback_commutes, he, map_one]
  rw [D.kernel_eq] at hk
  obtain ⟨a,ha⟩ := hk
  refine ⟨realCliffordSpinScalar n a, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change D.j (R.j (realCliffordSpinScalar n a)) = J x
    rw [R.scalar]
    exact ha
  · change realSpinLinear n (realCliffordSpinScalar n a) = p x
    rw [he, realSpinLinear_scalar]

private theorem central : (p).ker ≤ Subgroup.center P := by
  intro x hx
  have he : p x = 1 := MonoidHom.mem_ker.mp hx
  have hk : J x ∈ D.proj.ker := by rw [MonoidHom.mem_ker, coverPullback_commutes, he, map_one]
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  apply Prod.ext
  · exact Subgroup.mem_center_iff.mp (D.central hk) (J y)
  · change p y * p x = p x * p y
    rw [he,mul_one,one_mul]

private theorem covering : IsCoveringMap p :=
  CoveringFibreProduct.isCoveringMap_projection D.covering R.continuous_i

variable [IsTopologicalGroup E]

/-- The spin cover on the smaller group, obtained by base change. -/
def pullback : RealSpinCover n P := by
  let T := (RealTriangularLift.exists_of_covering p (R.covering D)).choose
  have he : T.proj = p := (RealTriangularLift.exists_of_covering p (R.covering D)).choose_spec
  exact {
    toRealTriangularLift := T
    covering := by rw [he]; exact R.covering D
    surjective := by
      rw [he]
      intro x
      obtain ⟨g,hg⟩ := D.surjective (R.i x)
      exact ⟨⟨(g,x),hg⟩,rfl⟩
    central := by rw [he]; exact R.central D
    j := R.spin D
    continuous_j := R.continuous_spin D
    injective_j := R.injective_spin D
    proj_j := fun s => by rw [he]; rfl
    kernel := by rw [he]; exact R.kernel D }

theorem pullback_proj : (R.pullback D).proj = p :=
  (RealTriangularLift.exists_of_covering p (R.covering D)).choose_spec

theorem pullback_j (s : S n) : J ((R.pullback D).j s) = D.j (R.j s) := rfl

theorem proj_toAmbient (x : P) : D.proj (J x) = R.i ((R.pullback D).proj x) := by
  rw [R.pullback_proj, coverPullback_commutes]

end RealSpinRestriction
end Langlands.KazhdanPatterson
