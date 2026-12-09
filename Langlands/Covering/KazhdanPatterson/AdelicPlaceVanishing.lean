import Langlands.Covering.KazhdanPatterson.AdelicPlaceDensity
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts
import Langlands.Group.GL.Mirabolic
import Langlands.Automorphic.CuspidalWhittaker.Unipotent

/-! # Elements trivial at one place of an adelic cover

In the adelic cover of a restricted product of local covers, an element whose base coordinate at
an index `i` is trivial commutes with the local cover at `i`, and every element is such an
element times an element of the local cover at `i`. For the adelic covers of `GL_{r+1}` over a
number field, a continuous function that is left invariant under a lift of the rational points
and vanishes on the elements trivial at one place vanishes identically, and the elements whose
base coordinate at a place lies in the mirabolic subgroup (`kpPlaceMirabolicPreimage`) contain
the lifted upper unipotent group and the lifted rational mirabolic matrices.
-/

noncomputable section

open Set Topology Filter

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

namespace RestrictedProductCocycleData

attribute [local instance] trivialCoefficientAction

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData K A) [DecidableEq ι]

/-- An element of the adelic cover with trivial base coordinate at `i` commutes with the local
cover at `i`. -/
theorem mul_localEmbedding_comm_of_placeCoordinate_eq_one {i : ι} {e : D.cocycle.Extension}
    (he : D.placeCoordinate i e = 1) (x : (D.localCocycle i).Extension) :
    e * D.localEmbedding i x = D.localEmbedding i x * e := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨y, rfl⟩ := D.coverMap_surjective e
  have hyi : (y i).right = 1 := he
  have hc : y i ∈ Subgroup.center (D.localCocycle i).Extension :=
    (D.localCocycle i).ker_projection_le_center (MonoidHom.mem_ker.mpr hyi)
  change D.coverMap y * D.coverMap (RestrictedProduct.mulSingle D.liftedLevel i x) =
    D.coverMap (RestrictedProduct.mulSingle D.liftedLevel i x) * D.coverMap y
  rw [← map_mul, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro k
  change y k * RestrictedProduct.mulSingle D.liftedLevel i x k =
    RestrictedProduct.mulSingle D.liftedLevel i x k * y k
  by_cases hk : k = i
  · subst hk
    rw [RestrictedProduct.mulSingle_eq_same]
    exact (Subgroup.mem_center_iff.mp hc x).symm
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hk, mul_one, one_mul]

/-- Every element of the adelic cover is an element with trivial base coordinate at `i` times an
element of the local cover at `i`, whose projection is the base coordinate at `i`. -/
theorem exists_eq_mul_localEmbedding (i : ι) (e : D.cocycle.Extension) :
    ∃ y g, D.placeCoordinate i y = 1 ∧
      projection (D.localCocycle i) g = D.placeCoordinate i e ∧ e = y * D.localEmbedding i g := by
  obtain ⟨g, hg⟩ :=
    NormalizedTwoCocycle.Extension.projection_surjective (D.localCocycle i) (D.placeCoordinate i e)
  refine ⟨e * (D.localEmbedding i g)⁻¹, g, ?_, hg, by rw [inv_mul_cancel_right]⟩
  rw [map_mul, map_inv, placeCoordinate_localEmbedding, hg, mul_inv_cancel]

end RestrictedProductCocycleData

open KTheory (placeCompletion)
open NumberField IsDedekindDomain Langlands.Global Langlands.Automorphic.CuspidalWhittaker

universe u

section NumberField

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => placeCompletion K

attribute [local instance] trivialCoefficientAction

variable {n : ℕ} [NeZero n] {r : ℕ} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The base coordinate at a place is the local matrix of the projection to `GL_r(𝔸_K)`. -/
theorem placeCoordinate_eq_kpAdelicGLEval (v : V) (e : D.cocycle.Extension) :
    D.placeCoordinate v e = kpAdelicGLEval r v (kpNumberFieldAdelicProjection D e) := by
  rw [kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
  rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

/-- Let `σ` send each rational point to an element of the adelic cover over it, and let `v` be a
place at which the projection of the local cover is open. A continuous function on the adelic
cover that is left invariant under `σ` and vanishes on the elements with trivial base coordinate
at `v` vanishes identically. -/
theorem kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (v : V) (hπ : IsOpenMap (projection (D.localCocycle v)))
    (σ : RationalGL K r → D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {φ : D.cocycle.Extension → ℂ} (hφc : @Continuous _ _ D.adelicTopology _ φ)
    (hφ : ∀ γ e, φ (σ γ * e) = φ e) (h1 : ∀ y, D.placeCoordinate v y = 1 → φ y = 0) :
    φ = 0 := by
  let := D.adelicTopology
  refine Continuous.ext_on
    (kpNumberField_dense_setOf_exists_placeCoordinate_rational_mul_eq_one D hOpen v hπ σ hσ)
    hφc continuous_const ?_
  rintro e ⟨γ, hγ⟩
  change φ e = 0
  rw [← hφ γ e]
  exact h1 _ hγ

end NumberField

section Mirabolic

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => placeCompletion K

attribute [local instance] trivialCoefficientAction

variable {n : ℕ} [NeZero n] {r : ℕ} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (r + 1)) A)

/-- The local matrix of an adelic upper unitriangular matrix lies in the mirabolic subgroup. -/
theorem kpAdelicGLEval_mem_mirabolic_of_mem_upperUnipotent (v : V) {g : AdelicGL K (r + 1)}
    (hg : g ∈ GeneralLinear.upperUnipotent (r + 1) (Adeles K)) :
    kpAdelicGLEval (r + 1) v g ∈ GeneralLinear.mirabolic r (E v) := by
  intro j
  rw [kpAdelicGLEval_apply_val]
  split_ifs with hj
  · subst hj
    rw [hg.2 (Fin.last r)]
    exact map_one _
  · have hlt : j < Fin.last r := lt_of_le_of_ne (Fin.le_last j) hj
    exact (congrArg _ (hg.1 hlt)).trans (map_zero _)

/-- The image in `GL_{r+1}(K_v)` of a rational matrix whose last row is that of the identity lies
in the mirabolic subgroup. -/
theorem map_mem_mirabolic_of_isMir {γ : RationalGL K (r + 1)} (hγ : IsMir r γ.val) (v : V) :
    Matrix.GeneralLinearGroup.map (algebraMap K (E v)) γ ∈ GeneralLinear.mirabolic r (E v) := by
  intro j
  have hrow := hγ (Fin.last r) j (Or.inl (by simp))
  change algebraMap K (E v) (γ.val (Fin.last r) j) = _
  rw [hrow, Matrix.one_apply]
  by_cases hj : j = Fin.last r
  · subst hj
    simp
  · simp [hj, Ne.symm hj]

/-- The elements of the adelic cover whose base coordinate at the place `v` lies in the mirabolic
subgroup of `GL_{r+1}(K_v)`. -/
def kpPlaceMirabolicPreimage (v : V) : Subgroup D.cocycle.Extension :=
  (GeneralLinear.mirabolic r (E v)).comap (D.placeCoordinate v)

omit [NeZero n] in
theorem mem_kpPlaceMirabolicPreimage {v : V} {e : D.cocycle.Extension} :
    e ∈ kpPlaceMirabolicPreimage D v ↔ D.placeCoordinate v e ∈ GeneralLinear.mirabolic r (E v) :=
  Iff.rfl

omit [NeZero n] in
/-- The elements with trivial base coordinate at `v` lie in `kpPlaceMirabolicPreimage D v`. -/
theorem mem_kpPlaceMirabolicPreimage_of_placeCoordinate_eq_one {v : V} {e : D.cocycle.Extension}
    (he : D.placeCoordinate v e = 1) : e ∈ kpPlaceMirabolicPreimage D v := by
  rw [mem_kpPlaceMirabolicPreimage, he]
  exact one_mem _

open Classical in
omit [NeZero n] in
/-- Every element of `kpPlaceMirabolicPreimage D v` is an element with trivial base coordinate at
`v` times the image of an element of the local cover at `v` over a mirabolic matrix. -/
theorem exists_eq_mul_localEmbedding_of_mem_kpPlaceMirabolicPreimage {v : V}
    {e : D.cocycle.Extension} (he : e ∈ kpPlaceMirabolicPreimage D v) :
    ∃ y g, D.placeCoordinate v y = 1 ∧
      projection (D.localCocycle v) g ∈ GeneralLinear.mirabolic r (E v) ∧
        e = y * D.localEmbedding v g := by
  obtain ⟨y, g, hy, hg, hyg⟩ := D.exists_eq_mul_localEmbedding v e
  exact ⟨y, g, hy, hg ▸ he, hyg⟩

/-- `kpPlaceMirabolicPreimage D v` contains every element over an adelic upper unitriangular
matrix. -/
theorem mem_kpPlaceMirabolicPreimage_of_mem_upperUnipotent (v : V)
    {e : D.cocycle.Extension}
    (he : kpNumberFieldAdelicProjection D e ∈ GeneralLinear.upperUnipotent (r + 1) (Adeles K)) :
    e ∈ kpPlaceMirabolicPreimage D v := by
  rw [mem_kpPlaceMirabolicPreimage, placeCoordinate_eq_kpAdelicGLEval]
  exact kpAdelicGLEval_mem_mirabolic_of_mem_upperUnipotent v he

/-- `kpPlaceMirabolicPreimage D v` contains every element over a rational matrix whose last row is
that of the identity. -/
theorem mem_kpPlaceMirabolicPreimage_of_isMir (v : V) {e : D.cocycle.Extension}
    {γ : RationalGL K (r + 1)}
    (he : kpNumberFieldAdelicProjection D e = AdelicGL.rational K (r + 1) γ)
    (hγ : IsMir r γ.val) :
    e ∈ kpPlaceMirabolicPreimage D v := by
  rw [mem_kpPlaceMirabolicPreimage,
    placeCoordinate_eq_of_kpNumberFieldAdelicProjection_eq_rational D he]
  exact map_mem_mirabolic_of_isMir hγ v

end Mirabolic

end Langlands.KazhdanPatterson
