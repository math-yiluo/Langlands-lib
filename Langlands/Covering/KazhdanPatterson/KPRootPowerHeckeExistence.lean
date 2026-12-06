import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusCommutator
import Langlands.Covering.KazhdanPatterson.KPMetaplecticForms
import Langlands.Covering.KazhdanPatterson.KPRankOneComparison
import Langlands.Covering.KazhdanPatterson.TorusRadical
import Langlands.GroupTheory.NilpotentPowerSection
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The root characters of Kazhdan and Patterson are Hecke characters

Let `σ` be a lift of the rational points to the cover, and let `ω` be a quasicharacter of
`kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω`. In particular `ω` is trivial
on the lifts `σ(t)` of rational diagonal matrices that lie in `kpPowerCenterPreimage D c`. For a
root `(i, j)`, the function `x ↦ ω(m^n [m, m']^{n(n-1)/2})` of `IsKPRootPowerHeckeCharacter`, with
`m` a lift of the coroot matrix `α^∨(x)` and `m'` a lift of `e_i(-1)`, is then a Hecke character.
The triviality on rational diagonal lifts is needed, because it makes the function trivial on the
principal ideles.

* `exists_isKPRootPowerHeckeCharacter_of_commutator` proves this for any cover given by
  restricted-product cocycle data with coefficients killed by `n` and a lift `σ` of the rational
  points, provided the commutators of lifts of coroot matrices of `(i, j)` are killed by
  `n(n-1)/2`.
* `kpWeil_exists_isKPRootPowerHeckeCharacter` proves it for the cover built from the Hilbert
  symbol of Kazhdan and Patterson, where that commutator condition holds for every `i ≠ j`.

This is the first assertion of `KPEisensteinHolomorphyProperties` (Kazhdan–Patterson, §II.1,
p. 110). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global NumberField KTheory
open NormalizedTwoCocycle.Extension (projection inl)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u w

section ClassTwo

variable {G : Type*} [Group G]

/-- If `⁅b, c⁆` is central, then `⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆`. -/
theorem commutatorElement_mul_left_of_mem_center {a b c : G}
    (hb : ⁅b, c⁆ ∈ Subgroup.center G) : ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  have hz := Subgroup.mem_center_iff.mp hb
  calc ⁅a * b, c⁆ = a * ⁅b, c⁆ * (c * a⁻¹ * c⁻¹) := by
        simp only [commutatorElement_def]; group
    _ = ⁅b, c⁆ * (a * (c * a⁻¹ * c⁻¹)) := by rw [hz a, mul_assoc]
    _ = ⁅a, c⁆ * ⁅b, c⁆ := by
        rw [show a * (c * a⁻¹ * c⁻¹) = ⁅a, c⁆ by simp only [commutatorElement_def]; group]
        exact (hz _).symm

/-- A central factor does not change a commutator. -/
theorem commutatorElement_mul_left_central {a b z : G} (hz : z ∈ Subgroup.center G) :
    ⁅a * z, b⁆ = ⁅a, b⁆ := by
  have h1 : ⁅z, b⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hz b).symm
  rw [commutatorElement_mul_left_of_mem_center (by rw [h1]; exact Subgroup.one_mem _), h1,
    mul_one]

/-- A central factor does not change a commutator. -/
theorem commutatorElement_mul_right_central {a b z : G} (hz : z ∈ Subgroup.center G) :
    ⁅a, b * z⁆ = ⁅a, b⁆ := by
  rw [← commutatorElement_inv, commutatorElement_mul_left_central hz, commutatorElement_inv]

/-- If `⁅a, b⁆` is central, then `⁅a ^ k, b⁆ = ⁅a, b⁆ ^ k`. -/
theorem commutatorElement_pow_left_of_mem_center {a b : G}
    (h : ⁅a, b⁆ ∈ Subgroup.center G) (k : ℕ) : ⁅a ^ k, b⁆ = ⁅a, b⁆ ^ k := by
  induction k with
  | zero => simp [commutatorElement_one_left]
  | succ k ih =>
    rw [pow_succ, commutatorElement_mul_left_of_mem_center h, ih, pow_succ]

/-- If `⁅a, b⁆` is central, then `b ^ k * a = ⁅a, b⁆⁻ᵏ * a * b ^ k`. -/
theorem pow_mul_eq_of_commutatorElement_mem_center {a b : G}
    (h : ⁅a, b⁆ ∈ Subgroup.center G) (k : ℕ) :
    b ^ k * a = (⁅a, b⁆ ^ k)⁻¹ * a * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : b * (⁅a, b⁆ ^ k)⁻¹ = (⁅a, b⁆ ^ k)⁻¹ * b :=
      Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ h k)) b
    have hba : b * a = ⁅a, b⁆⁻¹ * a * b := by
      simp only [commutatorElement_def]; group
    calc b ^ (k + 1) * a = b * (b ^ k * a) := by rw [pow_succ', mul_assoc]
      _ = (⁅a, b⁆ ^ k)⁻¹ * (b * a) * b ^ k := by
          rw [ih, ← mul_assoc, ← mul_assoc, hk, mul_assoc _ b a]
      _ = (⁅a, b⁆ ^ (k + 1))⁻¹ * a * b ^ (k + 1) := by
          rw [hba, pow_succ' ⁅a, b⁆, mul_inv_rev, pow_succ' b]; simp only [mul_assoc]

/-- The power formula in a group of nilpotency class two: if `⁅a, b⁆` is central, then
`(a * b) ^ k * ⁅a, b⁆ ^ (k choose 2) = a ^ k * b ^ k`. -/
theorem mul_pow_mul_commutatorElement_pow_choose {a b : G}
    (h : ⁅a, b⁆ ∈ Subgroup.center G) (k : ℕ) :
    (a * b) ^ k * ⁅a, b⁆ ^ k.choose 2 = a ^ k * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hz : (a * b) * ⁅a, b⁆ ^ k.choose 2 = ⁅a, b⁆ ^ k.choose 2 * (a * b) :=
      Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ h _) (a * b)
    calc (a * b) ^ (k + 1) * ⁅a, b⁆ ^ (k + 1).choose 2
        = (a * b) ^ k * ((a * b) * ⁅a, b⁆ ^ k.choose 2) * ⁅a, b⁆ ^ k := by
          rw [hc, pow_add, pow_succ]; group
      _ = ((a * b) ^ k * ⁅a, b⁆ ^ k.choose 2) * (a * b) * ⁅a, b⁆ ^ k := by
          rw [hz]; group
      _ = a ^ k * (b ^ k * a) * b * ⁅a, b⁆ ^ k := by rw [ih]; group
      _ = a ^ (k + 1) * b ^ (k + 1) := by
          rw [pow_mul_eq_of_commutatorElement_mem_center h k]
          have hz' : (a ^ k * (⁅a, b⁆ ^ k)⁻¹) = (⁅a, b⁆ ^ k)⁻¹ * a ^ k :=
            Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ h k)) (a ^ k)
          calc a ^ k * ((⁅a, b⁆ ^ k)⁻¹ * a * b ^ k) * b * ⁅a, b⁆ ^ k
              = (a ^ k * (⁅a, b⁆ ^ k)⁻¹) * (a * b ^ k * b * ⁅a, b⁆ ^ k) := by group
            _ = (⁅a, b⁆ ^ k)⁻¹ * (a ^ k * (a * b ^ k * b)) * ⁅a, b⁆ ^ k := by
                rw [hz']; group
            _ = (⁅a, b⁆ ^ k)⁻¹ * ((a ^ k * (a * b ^ k * b)) * ⁅a, b⁆ ^ k) := by group
            _ = (⁅a, b⁆ ^ k)⁻¹ * (⁅a, b⁆ ^ k * (a ^ k * (a * b ^ k * b))) := by
                rw [(Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ h k) _)]
            _ = a ^ (k + 1) * b ^ (k + 1) := by group

end ClassTwo

section Coroot

variable {r : ℕ}

/-- The coroot tuple of the root `(i, j)`: `x` in position `i` and `x⁻¹` in position `j`. -/
def kpCorootTuple {G : Type*} [CommGroup G] (i j : Fin r) : G →* (Fin r → G) :=
  MonoidHom.mk' (fun x => Pi.mulSingle i x * Pi.mulSingle j x⁻¹) (fun x y => by
    simp only [Pi.mulSingle_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _)

theorem kpCorootTuple_apply {G : Type*} [CommGroup G] (i j : Fin r) (x : G) :
    kpCorootTuple i j x = Pi.mulSingle i x * Pi.mulSingle j x⁻¹ := rfl

theorem kpCorootTuple_map {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H) (i j : Fin r)
    (x : G) : (fun k => f (kpCorootTuple i j x k)) = kpCorootTuple i j (f x) := by
  funext k
  simp only [kpCorootTuple_apply, Pi.mul_apply, map_mul]
  rw [Pi.apply_mulSingle (fun _ => f) (fun _ => map_one f),
    Pi.apply_mulSingle (fun _ => f) (fun _ => map_one f), map_inv]

/-- Invertible diagonal matrices commute. -/
theorem diagonalMatrixUnits_commutatorElement (R : Type*) [CommRing R] (d d' : Fin r → Rˣ) :
    ⁅GroupScheme.GeneralLinear.diagonalMatrixUnits R d,
      GroupScheme.GeneralLinear.diagonalMatrixUnits R d'⁆ = 1 := by
  rw [← map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm d d'),
    map_one]

variable {K : Type u} [Field K] [NumberField K]

/-- The coroot matrix `α^∨(x)` of the root `α = (i, j)` in `GL_r(𝔸_K)`. -/
def kpCorootMatrix (i j : Fin r) : Ideles K →* AdelicGL K r :=
  (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)).comp (kpCorootTuple i j)

variable (K) in
/-- The diagonal matrix with `-1` in position `i` and `1` elsewhere, in `GL_r(𝔸_K)`. -/
def kpSignMatrix (i : Fin r) : AdelicGL K r :=
  GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (Pi.mulSingle i (-1))

theorem continuous_kpCorootMatrix (i j : Fin r) :
    Continuous (kpCorootMatrix (K := K) i j) := by
  have ht : Continuous (kpCorootTuple (G := Ideles K) i j) := by
    change Continuous (fun x : Ideles K =>
      (Pi.mulSingle i x : Fin r → Ideles K) * (Pi.mulSingle j x⁻¹ : Fin r → Ideles K))
    exact (continuous_mulSingle (A := fun _ : Fin r => Ideles K) i).mul
      ((continuous_mulSingle (A := fun _ : Fin r => Ideles K) j).comp continuous_inv)
  have hk : ∀ k, Continuous fun x : Ideles K =>
      ((kpCorootTuple i j x k : Ideles K) : AdeleRing (𝓞 K) K) :=
    fun k => Units.continuous_val.comp ((continuous_apply k).comp ht)
  have h1 : Continuous fun x : Ideles K =>
      ((kpCorootMatrix (K := K) i j x : AdelicGL K r) :
        Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) := by
    simp only [kpCorootMatrix, MonoidHom.coe_comp, Function.comp_apply,
      GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    exact (continuous_pi hk).matrix_diagonal
  refine Units.continuous_iff.mpr ⟨h1, ?_⟩
  simp only [← map_inv]
  exact h1.comp continuous_inv

/-- The rational diagonal matrices map to the adelic diagonal matrices of the principal ideles. -/
theorem rational_diagonalMatrixUnits (d : Fin r → Kˣ) :
    AdelicGL.rational K r (GroupScheme.GeneralLinear.diagonalMatrixUnits K d) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)
        (fun k => diagonalUnits K (d k)) := by
  ext k l
  simp [AdelicGL.rational, Matrix.diagonal_apply]
  split_ifs <;> simp

end Coroot

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

/-- The kernel of the projection of the adelic cover is central: the subgroup form of
`kpNumberFieldAdelicProjection_ker_commute`. -/
theorem kpNumberFieldAdelicProjection_ker_le_center :
    (kpNumberFieldAdelicProjection D).ker ≤ Subgroup.center E := fun z hz =>
  Subgroup.mem_center_iff.mpr fun g =>
    (kpNumberFieldAdelicProjection_ker_commute D z (MonoidHom.mem_ker.mp hz) g).symm

/-- Commutators of lifts depend only on the projections. -/
theorem kpNumberFieldAdelic_commutatorElement_eq {x x' y y' : E} (hx : p x = p x')
    (hy : p y = p y') : ⁅x, y⁆ = ⁅x', y'⁆ := by
  have hxz : x'⁻¹ * x ∈ (kpNumberFieldAdelicProjection D).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hx, inv_mul_cancel]
  have hyz : y'⁻¹ * y ∈ (kpNumberFieldAdelicProjection D).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel]
  rw [← mul_inv_cancel_left x' x, ← mul_inv_cancel_left y' y,
    commutatorElement_mul_left_central (kpNumberFieldAdelicProjection_ker_le_center D hxz),
    commutatorElement_mul_right_central (kpNumberFieldAdelicProjection_ker_le_center D hyz)]

/-- The element `m ^ n * ⁅m, m'⁆ ^ (n(n-1)/2)` for lifts `m` of `g` and `m'` of `u`. -/
def kpRootPowerLift (u g : AdelicGL K r) : E :=
  (kpNumberFieldAdelicProjection_surjective D g).choose ^ n *
    ⁅(kpNumberFieldAdelicProjection_surjective D g).choose,
      (kpNumberFieldAdelicProjection_surjective D u).choose⁆ ^ (n * (n - 1) / 2)

/-- `kpRootPowerLift` does not depend on the lifts. -/
theorem kpRootPowerLift_eq (hA : ∀ a : A, a ^ n = 1) (m m' : E) :
    kpRootPowerLift D (p m') (p m) = m ^ n * ⁅m, m'⁆ ^ (n * (n - 1) / 2) := by
  rw [kpRootPowerLift,
    pow_eq_of_map_eq_of_central_kernel n p (kpNumberFieldAdelicProjection_ker_le_center D)
      (fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz)
      (kpNumberFieldAdelicProjection_surjective D (p m)).choose_spec,
    kpNumberFieldAdelic_commutatorElement_eq D
      (kpNumberFieldAdelicProjection_surjective D (p m)).choose_spec
      (kpNumberFieldAdelicProjection_surjective D (p m')).choose_spec]

theorem kpNumberFieldAdelicProjection_kpRootPowerLift (hA : ∀ a : A, a ^ n = 1)
    (u g : AdelicGL K r) :
    p (kpRootPowerLift D u g) = g ^ n * ⁅g, u⁆ ^ (n * (n - 1) / 2) := by
  obtain ⟨m, rfl⟩ := kpNumberFieldAdelicProjection_surjective D g
  obtain ⟨m', rfl⟩ := kpNumberFieldAdelicProjection_surjective D u
  rw [kpRootPowerLift_eq D hA, map_mul, map_pow, map_pow, map_commutatorElement]

variable (c : ℤ)

/-- If `p a` and `p b` are diagonal, then `⁅a, b⁆` is central. -/
theorem commutatorElement_mem_center_of_diagonal {a b : E}
    {d d' : Fin r → (AdeleRing (𝓞 K) K)ˣ}
    (ha : p a = GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) d)
    (hb : p b = GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) d') :
    ⁅a, b⁆ ∈ Subgroup.center E :=
  kpNumberFieldAdelicProjection_ker_le_center D (by
    rw [MonoidHom.mem_ker, map_commutatorElement, ha, hb, diagonalMatrixUnits_commutatorElement])

theorem kpRootPowerLift_mem (hA : ∀ a : A, a ^ n = 1) (i j : Fin r) (x : Ideles K) :
    kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j x) ∈ kpPowerCenterPreimage D c := by
  change p (kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j x)) ∈
    kpPowerCenterImage K r n c
  rw [kpNumberFieldAdelicProjection_kpRootPowerLift D hA, kpCorootMatrix, kpSignMatrix,
    MonoidHom.comp_apply, diagonalMatrixUnits_commutatorElement, one_pow, mul_one, ← map_pow]
  exact Subgroup.mem_map_of_mem _ (pi_mem_scalarPiSubgroup fun k => ⟨kpCorootTuple i j x k, rfl⟩)

/-- The element `m ^ n * ⁅m, m'⁆ ^ (n(n-1)/2)` of `kpPowerCenterPreimage D c`, for lifts `m` of
`α^∨(x)` and `m'` of `kpSignMatrix K i`. -/
def kpRootPowerElement (hA : ∀ a : A, a ^ n = 1) (i j : Fin r) (x : Ideles K) :
    kpPowerCenterPreimage D c :=
  ⟨kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j x), kpRootPowerLift_mem D c hA i j x⟩

/-- If the commutators of the lifts of coroot matrices of `(i, j)` are killed by `n(n-1)/2`, then
`x ↦ m ^ n * ⁅m, m'⁆ ^ (n(n-1)/2)` is multiplicative. -/
theorem kpRootPowerLift_mul (hA : ∀ a : A, a ^ n = 1) (i j : Fin r)
    (hcomm : ∀ (m₁ m₂ : E) (x y : Ideles K), p m₁ = kpCorootMatrix i j x →
      p m₂ = kpCorootMatrix i j y → ⁅m₁, m₂⁆ ^ (n * (n - 1) / 2) = 1) (x y : Ideles K) :
    kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j (x * y)) =
      kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j x) *
        kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j y) := by
  obtain ⟨m₁, h₁⟩ := kpNumberFieldAdelicProjection_surjective D (kpCorootMatrix i j x)
  obtain ⟨m₂, h₂⟩ := kpNumberFieldAdelicProjection_surjective D (kpCorootMatrix i j y)
  obtain ⟨m', h'⟩ := kpNumberFieldAdelicProjection_surjective D (kpSignMatrix K i)
  have h₁₂ : p (m₁ * m₂) = kpCorootMatrix i j (x * y) := by rw [map_mul, h₁, h₂, map_mul]
  have hc₁₂ : ⁅m₁, m₂⁆ ∈ Subgroup.center E := commutatorElement_mem_center_of_diagonal D h₁ h₂
  have hc₁ : ⁅m₁, m'⁆ ∈ Subgroup.center E := commutatorElement_mem_center_of_diagonal D h₁ h'
  have hc₂ : ⁅m₂, m'⁆ ∈ Subgroup.center E := commutatorElement_mem_center_of_diagonal D h₂ h'
  have hpow : (m₁ * m₂) ^ n = m₁ ^ n * m₂ ^ n := by
    have := mul_pow_mul_commutatorElement_pow_choose hc₁₂ n
    rwa [Nat.choose_two_right, hcomm m₁ m₂ x y h₁ h₂, mul_one] at this
  have hz : m₂ ^ n * ⁅m₁, m'⁆ ^ (n * (n - 1) / 2) = ⁅m₁, m'⁆ ^ (n * (n - 1) / 2) * m₂ ^ n :=
    Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hc₁ _) (m₂ ^ n)
  have hcomm' : Commute ⁅m₁, m'⁆ ⁅m₂, m'⁆ := (Subgroup.mem_center_iff.mp hc₁ ⁅m₂, m'⁆).symm
  rw [← h₁₂, ← h₁, ← h₂, ← h', kpRootPowerLift_eq D hA, kpRootPowerLift_eq D hA,
    kpRootPowerLift_eq D hA, hpow, commutatorElement_mul_left_of_mem_center hc₂,
    hcomm'.mul_pow, mul_assoc (m₁ ^ n), ← mul_assoc (m₂ ^ n), hz]
  simp only [mul_assoc]

section Topology

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
theorem continuous_kpRootPowerLift (hA : ∀ a : A, a ^ n = 1) (u : AdelicGL K r) :
    letI := D.adelicTopology
    Continuous (kpRootPowerLift D u) := by
  let _ : TopologicalSpace E := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  obtain ⟨m', rfl⟩ := kpNumberFieldAdelicProjection_surjective D u
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hq : IsOpenQuotientMap p :=
    ⟨kpNumberFieldAdelicProjection_surjective D, hp.continuous, hp.isOpenMap⟩
  apply hq.continuous_comp_iff.mp
  rw [show kpRootPowerLift D (p m') ∘ p =
      fun m : E => m ^ n * (m * m' * m⁻¹ * m'⁻¹) ^ (n * (n - 1) / 2) from
    funext fun m => kpRootPowerLift_eq D hA m m']
  exact (continuous_id.pow n).mul
    ((((continuous_id.mul continuous_const).mul continuous_id.inv).mul continuous_const).pow _)

variable (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

include hOpen hπ hA hσ in
/-- The root character `x ↦ ω(m ^ n * ⁅m, m'⁆ ^ (n(n-1)/2))` of a Kazhdan–Patterson character `ω`
is a Hecke character, provided the commutators of the lifts of the coroot matrices are killed
by `n(n-1)/2`. -/
theorem exists_isKPRootPowerHeckeCharacter_of_commutator
    (ω : kpPowerCenterPreimage D c →* ℂˣ) (hω : IsKPEisensteinCharacter D c σ ε ω) (i j : Fin r)
    (hcomm : ∀ (m₁ m₂ : E) (x y : Ideles K), p m₁ = kpCorootMatrix i j x →
      p m₂ = kpCorootMatrix i j y → ⁅m₁, m₂⁆ ^ (n * (n - 1) / 2) = 1) :
    ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ := by
  let _ : TopologicalSpace E := D.adelicTopology
  let ρ : Ideles K →* kpPowerCenterPreimage D c :=
    MonoidHom.mk' (kpRootPowerElement D c hA i j)
      (fun x y => Subtype.ext (kpRootPowerLift_mul D hA i j hcomm x y))
  have hρ : Continuous ρ :=
    (((continuous_kpRootPowerLift D hOpen hπ hA (kpSignMatrix K i)).comp
      (continuous_kpCorootMatrix i j))).subtype_mk _
  let χ₀ : Ideles K →ₜ* ℂˣ :=
    { toMonoidHom := ω.comp ρ
      continuous_toFun := hω.1.comp hρ }
  have hprin : ∀ a : Kˣ, χ₀ (diagonalUnits K a) = 1 := by
    intro a
    have hγ : p (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (kpCorootTuple i j a))) =
        kpCorootMatrix i j (diagonalUnits K a) := by
      rw [hσ, rational_diagonalMatrixUnits, kpCorootTuple_map]
      rfl
    have hγ' : p (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Pi.mulSingle i (-1)))) =
        kpSignMatrix K i := by
      rw [hσ, rational_diagonalMatrixUnits, kpSignMatrix]
      congr 1
      funext k
      rw [Pi.apply_mulSingle (fun _ => ⇑(diagonalUnits K)) (fun _ => map_one _)]
      congr 1
      exact Units.ext (by simp)
    have key : (ρ (diagonalUnits K a) : E) = σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K
        (kpCorootTuple i j a ^ n)) := by
      change kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j (diagonalUnits K a)) = _
      rw [← hγ, ← hγ', kpRootPowerLift_eq D hA, ← map_commutatorElement,
        diagonalMatrixUnits_commutatorElement, map_one, one_pow, mul_one, ← map_pow, ← map_pow]
    exact hω.2.2 _ _ key
  refine ⟨HeckeCharacter.ofIdeleCharacter χ₀ hprin, fun x m m' hm hm' hmem => ?_⟩
  change ω (ρ x) = ω ⟨_, hmem⟩
  refine congrArg ω (Subtype.ext ?_)
  change kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j x) = _
  rw [show kpCorootMatrix i j x = p m from hm.symm, show kpSignMatrix K i = p m' from hm'.symm,
    kpRootPowerLift_eq D hA]
  rfl

end Topology

end Cover

section TorusPairing

variable {U B : Type*} [CommGroup U] [CommGroup B] {r : ℕ}

/-- The torus commutator pairing of two coroot tuples of the same root `(i, j)`. -/
theorem torusCommutatorPairing_kpCorootTuple (H : U →* U →* B)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (c : ℤ) {i j : Fin r} (hij : i ≠ j) (a b : U) :
    torusCommutatorPairing H c (kpCorootTuple i j a) (kpCorootTuple i j b) = (H a b ^ 2)⁻¹ := by
  have hdet : diagonalDeterminant (kpCorootTuple i j b) = 1 := by
    rw [diagonalDeterminant_apply, kpCorootTuple_apply]
    simp only [Pi.mul_apply]
    rw [Finset.prod_mul_distrib,
      Fintype.prod_pi_mulSingle', Fintype.prod_pi_mulSingle', mul_inv_cancel]
  have hi : kpCorootTuple i j b i = b := by
    rw [kpCorootTuple_apply, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij,
      mul_one]
  have hj : kpCorootTuple i j b j = b⁻¹ := by
    rw [kpCorootTuple_apply, Pi.mul_apply, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne hij.symm, one_mul]
  rw [kpCorootTuple_apply i j a, map_mul, MonoidHom.mul_apply,
    torusCommutatorPairing_flip c H (Pi.mulSingle i a),
    torusCommutatorPairing_flip c H (Pi.mulSingle j a⁻¹),
    torusCommutatorPairing_mulSingle H hskew, torusCommutatorPairing_mulSingle H hskew, hdet, hi,
    hj, hskew b a]
  simp only [one_zpow, one_div, inv_inv, map_inv, MonoidHom.inv_apply]
  group
  exact (zpow_two (H b a)).symm

end TorusPairing

section WeilHilbert

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K,
    J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

include hcoeff in
/-- On the cover built from the Hilbert symbol of Kazhdan and Patterson, the commutator of lifts
of two coroot matrices of the same root is killed by `n(n-1)/2`. -/
theorem kpWeil_commutatorElement_coroot_pow_eq_one {i j : Fin r} (hij : i ≠ j)
    (m₁ m₂ : (D₀).cocycle.Extension) (x y : Ideles K)
    (h₁ : kpNumberFieldAdelicProjection D₀ m₁ = kpCorootMatrix i j x)
    (h₂ : kpNumberFieldAdelicProjection D₀ m₂ = kpCorootMatrix i j y) :
    ⁅m₁, m₂⁆ ^ (n * (n - 1) / 2) = 1 := by
  have hc₁₂ := commutatorElement_mem_center_of_diagonal D₀ h₁ h₂
  rw [← commutatorElement_pow_left_of_mem_center hc₁₂, commutatorElement_eq_one_iff_commute]
  let e := _root_.IdeleGroup.equivAdeleRingUnits (K := K)
  have key : ∀ z : _root_.IdeleGroup K,
      kpIdelicDiagonal K r (kpCorootTuple i j z) = kpCorootMatrix i j (e z) := by
    intro z
    rw [kpIdelicDiagonal, MonoidHom.comp_apply, kpCorootMatrix, MonoidHom.comp_apply]
    congr 1
    exact kpCorootTuple_map e.toMonoidHom i j z
  have hx : kpNumberFieldAdelicProjection D₀ (m₁ ^ (n * (n - 1) / 2)) =
      kpIdelicDiagonal K r (kpCorootTuple i j (e.symm x ^ (n * (n - 1) / 2))) := by
    rw [key, map_pow e, MulEquiv.apply_symm_apply, map_pow (kpCorootMatrix i j),
      map_pow (kpNumberFieldAdelicProjection D₀), h₁]
  have hy : kpNumberFieldAdelicProjection D₀ m₂ =
      kpIdelicDiagonal K r (kpCorootTuple i j (e.symm y)) := by
    rw [key, MulEquiv.apply_symm_apply, h₂]
  have hskew : ∀ a b : _root_.IdeleGroup K,
      (ideleHilbertPairing hζ)⁻¹ b a = ((ideleHilbertPairing hζ)⁻¹ a b)⁻¹ := fun a b => by
    simp only [MonoidHom.inv_apply, ideleHilbertPairing_swap hζ a b]
  refine (kpIdelicDiagonal_commute_iff hζ c D₀ hc ρ s
    (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
    (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx hy).mpr ?_
  rw [torusCommutatorPairing_kpCorootTuple _ hskew c hij, map_pow, MonoidHom.pow_apply, ← pow_mul,
    Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n)), pow_mul,
    show ∀ z : rootsOfUnity n K, z ^ n = 1 from
      fun z => Subtype.ext ((mem_rootsOfUnity _ _).mp z.property), one_pow, inv_one]

variable
  [∀ v, TopologicalSpace
    ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite,
    IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
      Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph
    (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
      v)))
  (σ : RationalGL K r →*
    (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection
    (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) (σ γ) =
      AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ)

include hcoeff hOpen hπ hσ in
/-- On the cover built from the Hilbert symbol of Kazhdan and Patterson, every root character
`ω_α^n`, `α = (i, j)` with `i ≠ j`, of a Kazhdan–Patterson character `ω` is a Hecke character. -/
theorem kpWeil_exists_isKPRootPowerHeckeCharacter
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
    {i j : Fin r} (hij : i ≠ j) :
    ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D₀ c ω i j χ :=
  exists_isKPRootPowerHeckeCharacter_of_commutator D₀ c hOpen hπ
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ hσ ε ω hω i j
    (kpWeil_commutatorElement_coroot_pow_eq_one hζ c hc ρ hJ s hs hcoeff hij)

end WeilHilbert

end Langlands.KazhdanPatterson
