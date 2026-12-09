import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries
import Langlands.Covering.KazhdanPatterson.WeylMatrices
import Langlands.Geometry.Building.DepthZero.GeneralLinear.Generation

/-! # Canonical coroot lifts for the adelic Kazhdan–Patterson series -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

/-- The `n`-th power of any lift of an adelic matrix. It is independent of the lift
when the coefficient group is killed by `n`. -/
def kpAdelicPowerOfLift (g : AdelicGL K r) : E :=
  (kpNumberFieldAdelicProjection_surjective D g).choose ^ n

theorem kpAdelicPowerOfLift_eq (hA : ∀ a : A, a ^ n = 1) (x : E) :
    kpAdelicPowerOfLift D (p x) = x ^ n := by
  have hcent : MonoidHom.ker p ≤ Subgroup.center E := by
    intro z hz
    change p z = 1 at hz
    rw [kpNumberFieldAdelicProjection_apply, ← map_one
      (kpNumberFieldAdelicLinearHomeomorph (K := K) n r)] at hz
    exact D.cocycle.ker_projection_le_center
      ((kpNumberFieldAdelicLinearHomeomorph (K := K) n r).injective hz)
  have hker : ∀ z ∈ MonoidHom.ker p, z ^ n = 1 := by
    intro z hz
    obtain heq := (kpNumberFieldAdelicProjection_eq_one_iff D z).mp hz
    rw [heq, ← map_pow, hA, map_one]
  exact pow_eq_of_map_eq_of_central_kernel n p hcent hker
    (kpNumberFieldAdelicProjection_surjective D (p x)).choose_spec

theorem kpAdelicPowerOfLift_projects (g : AdelicGL K r) :
    p (kpAdelicPowerOfLift D g) = g ^ n := by
  rw [kpAdelicPowerOfLift, map_pow, (kpNumberFieldAdelicProjection_surjective D g).choose_spec]

section Topology

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
theorem continuous_kpAdelicPowerOfLift (hA : ∀ a : A, a ^ n = 1) :
    let _ := D.adelicTopology
    Continuous (kpAdelicPowerOfLift D) := by
  let _ : TopologicalSpace E := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hq : IsOpenQuotientMap p := ⟨kpNumberFieldAdelicProjection_surjective D, hp.continuous, hp.isOpenMap⟩
  apply hq.continuous_comp_iff.mp
  rw [show kpAdelicPowerOfLift D ∘ p = (fun x : E => x ^ n) from
    funext (kpAdelicPowerOfLift_eq D hA)]
  exact continuous_id.pow n

end Topology

private theorem transvectionUnit_pow_ring {R : Type u} [CommRing R] {i j : Fin r} (hij : i ≠ j)
    (t : R) (m : ℕ) : transvectionUnit hij t ^ m = transvectionUnit hij ((m : R) * t) := by
  induction m with
  | zero =>
      apply Units.ext
      simp [coe_transvectionUnit, Matrix.transvection]
  | succ m ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul]
      apply Units.ext
      exact Matrix.transvection_mul_transvection_same i j hij _ _

/-- The canonical lift of an adelic root element, obtained from the `n`-th power of a
lift of the root element with parameter divided by `n`. -/
def kpAdelicTransvectionLift {i j : Fin r} (hij : i ≠ j) (t : Adeles K) : E :=
  kpAdelicPowerOfLift D (transvectionUnit hij (algebraMap K (Adeles K) ((n : K)⁻¹) * t))

@[simp]
theorem kpAdelicTransvectionLift_projects {i j : Fin r} (hij : i ≠ j) (t : Adeles K) :
    p (kpAdelicTransvectionLift D hij t) = transvectionUnit hij t := by
  rw [kpAdelicTransvectionLift, kpAdelicPowerOfLift_projects, transvectionUnit_pow_ring, ← mul_assoc,
    ← map_natCast (algebraMap K (Adeles K)), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)),
    map_one, one_mul]

private theorem map_transvectionUnit {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {i j : Fin r} (hij : i ≠ j) (t : R) :
    Matrix.GeneralLinearGroup.map f (transvectionUnit hij t) =
      transvectionUnit hij (f t) := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  change f ((transvectionUnit hij t : Matrix (Fin r) (Fin r) R) a b) =
    (transvectionUnit hij (f t) : Matrix (Fin r) (Fin r) S) a b
  rw [coe_transvectionUnit, coe_transvectionUnit]
  simp only [Matrix.transvection, Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
  congr 1 <;> split <;> simp

theorem kpAdelicTransvectionLift_rational (hA : ∀ a : A, a ^ n = 1)
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    {i j : Fin r} (hij : i ≠ j) (t : K) :
    kpAdelicTransvectionLift D hij (algebraMap K (Adeles K) t) = σ (transvectionUnit hij t) := by
  have hr (x : K) : AdelicGL.rational K r (transvectionUnit hij x) =
      transvectionUnit hij (algebraMap K (Adeles K) x) :=
    map_transvectionUnit _ hij x
  rw [kpAdelicTransvectionLift, ← map_mul, ← hr, ← hσ,
    kpAdelicPowerOfLift_eq D hA, ← map_pow, transvectionUnit_pow_ring,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul]

private theorem continuous_transvectionUnit_ring {R : Type u} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {i j : Fin r} (hij : i ≠ j) :
    Continuous (transvectionUnit hij : R → Matrix.GeneralLinearGroup (Fin r) R) := by
  have hmat : Continuous (Matrix.transvection i j : R → Matrix (Fin r) (Fin r) R) := by
    apply continuous_matrix
    intro a b
    by_cases h : i = a ∧ j = b
    · simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, ite_eq_left h]
      change Continuous (fun x : R => (1 : Matrix (Fin r) (Fin r) R) a b + id x)
      exact continuous_const.add continuous_id
    · simp [Matrix.transvection, h, continuous_const]
  apply Units.continuous_iff.mpr
  refine ⟨hmat, ?_⟩
  have heq (x : R) : (transvectionUnit hij x)⁻¹ = transvectionUnit hij (-x) := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    exact (Matrix.transvection_mul_transvection_same i j hij x (-x)).trans (by simp [Matrix.transvection])
  simp only [heq]
  change Continuous (fun x : R => Matrix.transvection i j (-x))
  exact hmat.comp continuous_neg

section Topology

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
theorem continuous_kpAdelicTransvectionLift (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) :
    let _ := D.adelicTopology
    Continuous (kpAdelicTransvectionLift D hij) := by
  let _ : TopologicalSpace E := D.adelicTopology
  change Continuous (kpAdelicTransvectionLift D hij)
  exact (continuous_kpAdelicPowerOfLift D hOpen hπ hA).comp
    ((continuous_transvectionUnit_ring hij).comp (continuous_const.mul continuous_id))

end Topology

/-- The three-transvection word for a signed Weyl representative in the adelic cover. -/
def kpAdelicWeylRootLift {i j : Fin r} (hij : i ≠ j) (a : Ideles K) : E :=
  kpAdelicTransvectionLift D hij (a : Adeles K) *
    (kpAdelicTransvectionLift D hij.symm (-((a⁻¹ : Ideles K) : Adeles K)) *
      kpAdelicTransvectionLift D hij (a : Adeles K))

/-- The lift of the diagonal coroot obtained by multiplying the Weyl root word at `a`
by the word at `-1`. -/
def kpAdelicCorootLift {i j : Fin r} (hij : i ≠ j) (a : Ideles K) : E :=
  kpAdelicWeylRootLift D hij a * kpAdelicWeylRootLift D hij (-1)

/-- The diagonal coordinates of the adelic coroot at an idele. -/
def kpAdelicCorootCoordinates (i j : Fin r) (a : Ideles K) (k : Fin r) : Ideles K :=
  if k = i then a else if k = j then a⁻¹ else 1

private theorem map_diagonalMatrixUnits {R S : Type u} [CommRing R] [Field S]
    (f : R →+* S) (d : Fin r → Rˣ) :
    Matrix.GeneralLinearGroup.map f (GroupScheme.GeneralLinear.diagonalMatrixUnits R d) =
      GeneralLinear.Iwasawa.diagonalUnits (fun k => Units.map f.toMonoidHom (d k)) := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  change f (Matrix.diagonal (fun k => (d k : R)) a b) =
    Matrix.diagonal (fun k => f (d k)) a b
  by_cases h : a = b <;> simp [h]

private theorem map_weylRootWord {R F : Type u} [CommRing R] [Field F] (f : R →+* F)
    {i j : Fin r} (hij : i ≠ j) (a : Rˣ) :
    Matrix.GeneralLinearGroup.map f
      (transvectionUnit hij (a : R) *
        (transvectionUnit hij.symm (-((a⁻¹ : Rˣ) : R)) * transvectionUnit hij (a : R))) =
      Matrix.SpecialLinearGroup.toGL (rootWeylMatrix i j hij (Units.map f.toMonoidHom a)) := by
  simp only [map_mul, map_transvectionUnit, map_neg, rootWeylMatrix]
  rfl

theorem kpAdelicCorootLift_projects {i j : Fin r} (hij : i ≠ j) (a : Ideles K) :
    p (kpAdelicCorootLift D hij a) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (kpAdelicCorootCoordinates i j a) := by
  simp only [kpAdelicCorootLift, kpAdelicWeylRootLift, map_mul, kpAdelicTransvectionLift_projects]
  apply Units.ext
  apply Matrix.ext
  intro b d
  apply (kpNumberFieldAdeleEquiv (K := K)).symm.injective
  apply RestrictedProduct.ext
  intro v
  let f := (RestrictedProduct.evalRingHom (KTheory.placeCompletion K) v).comp
    (kpNumberFieldAdeleEquiv (K := K)).symm.toRingHom
  let g := Matrix.GeneralLinearGroup.map (n := Fin r) f
  change (g (_ * _)) b d =
    g (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (kpAdelicCorootCoordinates i j a)) b d
  dsimp only [g]
  rw [map_mul, map_weylRootWord, map_weylRootWord, map_diagonalMatrixUnits]
  have hm : Units.map f.toMonoidHom (-1 : Ideles K) = -1 := Units.map_neg_one f
  rw [hm, ← map_mul, toGL_rootWeylMatrix_mul_negOne]
  apply congrArg (fun t : Fin r → (KTheory.placeCompletion K v)ˣ =>
    GeneralLinear.Iwasawa.diagonalUnits t b d)
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp [kpAdelicCorootCoordinates, hi, hj, hij.symm]

/-- At a principal idèle the signed Weyl word is the rational lift of the signed matrix. -/
theorem kpAdelicWeylRootLift_rational (hA : ∀ a : A, a ^ n = 1)
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    {i j : Fin r} (hij : i ≠ j) (b : Kˣ) :
    kpAdelicWeylRootLift D hij (diagonalUnits K b) =
      σ (Matrix.SpecialLinearGroup.toGL (rootWeylMatrix i j hij b)) := by
  simp only [kpAdelicWeylRootLift, rootWeylMatrix, map_mul]
  change kpAdelicTransvectionLift D hij (algebraMap K (Adeles K) (b : K)) *
    (kpAdelicTransvectionLift D hij.symm (-algebraMap K (Adeles K) (↑(b⁻¹) : K)) *
      kpAdelicTransvectionLift D hij (algebraMap K (Adeles K) (b : K))) = _
  rw [← map_neg, kpAdelicTransvectionLift_rational D hA σ hσ,
    kpAdelicTransvectionLift_rational D hA σ hσ]
  rfl

theorem kpAdelicCorootLift_rational (hA : ∀ a : A, a ^ n = 1)
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    {i j : Fin r} (hij : i ≠ j) (a : Kˣ) :
    kpAdelicCorootLift D hij (diagonalUnits K a) =
      σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (fun k =>
        if k = i then a else if k = j then a⁻¹ else 1)) := by
  have hm : diagonalUnits K (-1 : Kˣ) = -1 := Units.map_neg_one (algebraMap K (Adeles K))
  rw [kpAdelicCorootLift, kpAdelicWeylRootLift_rational D hA σ hσ, ← hm,
    kpAdelicWeylRootLift_rational D hA σ hσ, ← map_mul, ← map_mul, toGL_rootWeylMatrix_mul_negOne]
  rfl

/-- The lift of the coroot at the `n`-th power of an idele in the inducing subgroup. -/
def kpAdelicPowerCoroot (c : ℤ) {i j : Fin r} (hij : i ≠ j) (a : Ideles K) :
    kpPowerCenterPreimage D c :=
  ⟨kpAdelicCorootLift D hij (a ^ n), by
    change p (kpAdelicCorootLift D hij (a ^ n)) ∈ kpPowerCenterImage K r n c
    rw [kpAdelicCorootLift_projects]
    refine ⟨kpAdelicCorootCoordinates i j (a ^ n), ?_, rfl⟩
    apply pi_mem_scalarPiSubgroup
    intro k
    refine ⟨kpAdelicCorootCoordinates i j a k, ?_⟩
    change kpAdelicCorootCoordinates i j a k ^ n = kpAdelicCorootCoordinates i j (a ^ n) k
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [kpAdelicCorootCoordinates, hi, hj, inv_pow]⟩

theorem continuous_kpAdelicCorootLift
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) :
    let _ := D.adelicTopology
    Continuous (kpAdelicCorootLift D hij) := by
  let _ : TopologicalSpace E := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  change Continuous (kpAdelicCorootLift D hij)
  let hx := (continuous_kpAdelicTransvectionLift D hOpen hπ hA hij).comp Units.continuous_val
  let hy := (continuous_kpAdelicTransvectionLift D hOpen hπ hA hij.symm).comp Units.continuous_coe_inv.neg
  exact (hx.mul (hy.mul hx)).mul continuous_const

theorem continuous_kpAdelicPowerCoroot (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) :
    let _ := D.adelicTopology
    Continuous (kpAdelicPowerCoroot D c hij) := by
  let _ : TopologicalSpace E := D.adelicTopology
  change Continuous (kpAdelicPowerCoroot D c hij)
  exact ((continuous_kpAdelicCorootLift D hOpen hπ hA hij).comp
    (continuous_id.pow n : Continuous (fun a : Ideles K => a ^ n))).subtype_mk _

end Langlands.KazhdanPatterson
