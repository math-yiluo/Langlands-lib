import Langlands.Endoscopy.Weighted.PeriodicFrobenius
import Langlands.Weil.Local.SepClosedTopology
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! # Arithmetic degrees and integral unramified cocycles over a local field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.FrobeniusDegrees
open Langlands.Weil Langlands.Weil.Local.SepClosed ProfiniteGrp ValuativeRel

private def reduction (m : ℕ) : Degree →* Multiplicative (ZMod m) :=
  (Int.castRingHom (ZMod m)).toAddMonoidHom.toMultiplicative

private def kernel (m : ℕ) (h : 0 < m) : FiniteIndexNormalSubgroup Degree := by
  have : NeZero m := ⟨h.ne'⟩
  exact FiniteIndexNormalSubgroup.ofSubgroup (reduction m).ker

/-- Negate the geometric degree and reduce it modulo the period. -/
def arithmeticMod (m : ℕ) (h : 0 < m) (x : ProfiniteIntegers) : ZMod m :=
  -(QuotientGroup.lift (reduction m).ker (reduction m) (fun _ ht => ht)
    (x.val (kernel m h))).toAdd

theorem arithmeticMod_lc (m : ℕ) (h : 0 < m) : IsLocallyConstant (arithmeticMod m h) := by
  let Q := (ProfiniteCompletion.diagram (GrpCat.of Degree)).obj (kernel m h)
  have : Finite Q := by
    change Finite (Degree ⧸ (reduction m).ker)
    have : NeZero m := ⟨h.ne'⟩
    infer_instance
  have : DiscreteTopology Q := inferInstance
  let π : ProfiniteIntegers →ₜ* Q :=
    ((limitCone (ProfiniteCompletion.diagram (GrpCat.of Degree))).π.app (kernel m h)).hom
  exact ((IsLocallyConstant.iff_continuous π).mpr π.continuous).comp (fun t =>
    -(QuotientGroup.lift (reduction m).ker (reduction m) (fun _ ht => ht) t).toAdd)

theorem arithmeticMod_mul (m : ℕ) (h : 0 < m) (x y : ProfiniteIntegers) :
    arithmeticMod m h (x * y) = arithmeticMod m h x + arithmeticMod m h y := by
  let f := QuotientGroup.lift (reduction m).ker (reduction m) (fun _ ht => ht)
  have aux (a b : Degree ⧸ (reduction m).ker) :
      -(f (a * b)).toAdd = -(f a).toAdd + -(f b).toAdd := by
    rw [map_mul, toAdd_mul, neg_add]
  exact aux (x.val (kernel m h)) (y.val (kernel m h))

theorem arithmeticMod_power (m : ℕ) (h : 0 < m) (n : ℕ) :
    arithmeticMod m h (frobenius (Multiplicative.ofAdd (-1)) ^ n) = n := by
  rw [← map_pow]
  change -(((((Multiplicative.ofAdd (-1 : ℤ)) ^ n).toAdd) : ℤ) : ZMod m) = _
  simp [toAdd_pow]

theorem arithmetic_dense :
    DenseRange (fun n : ℕ => frobenius (Multiplicative.ofAdd (-1)) ^ n) := by
  apply denseRange_zpow_iff_pow.mp
  have hd : Dense (Set.range (frobenius : Degree → ProfiniteIntegers)) :=
    ProfiniteCompletion.denseRange (G := GrpCat.of Degree)
  refine hd.mono ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨-d.toAdd, ?_⟩
  dsimp only
  rw [← map_zpow]
  apply congrArg frobenius
  apply Multiplicative.toAdd.injective
  simp [toAdd_zpow]

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (Ω : Type*) [Field Ω] [Algebra K Ω]
    [IsSepClosure K Ω] [IsSepClosed Ω]
    (φ : Ω ≃ₐ[K] Ω)
    (hφ : LocalGalois.SepClosed.absoluteResidueHom K Ω φ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[K])

include hφ in
theorem degree_lift : localResidueDegree K Ω φ = frobenius (Multiplicative.ofAdd (-1)) := by
  change Galois.FiniteField.profiniteEquivalence 𝓀[K]
    (LocalGalois.SepClosed.absoluteResidueHom K Ω φ) = _
  rw [hφ, Galois.FiniteField.profiniteEquivalence_arithmetic]

include hφ in
theorem powers_dense : Dense {σ : Ω ≃ₐ[K] Ω | ∃ n : ℕ,
    ∃ i ∈ LocalGalois.SepClosed.absoluteInertia K Ω, σ = φ ^ n * i} := by
  have hd : Dense (Set.range (fun n : ℕ => frobenius (Multiplicative.ofAdd (-1)) ^ n)) :=
    arithmetic_dense
  refine (hd.preimage (localResidueDegree_isOpenMap K Ω)).mono ?_
  rintro σ ⟨n, hn⟩
  dsimp only at hn
  refine ⟨n, (φ ^ n)⁻¹ * σ, ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [← localResidueDegree_ker, MonoidHom.mem_ker]
  change localResidueDegree K Ω ((φ ^ n)⁻¹ * σ) = 1
  rw [map_mul, map_inv, map_pow, degree_lift K Ω φ hφ, hn, inv_mul_cancel]

/-- The degrees of the absolute Galois group of a nonarchimedean local field
for an arbitrary lift of arithmetic Frobenius. -/
def galois : FrobeniusDegrees (Ω ≃ₐ[K] Ω) where
  inertia := LocalGalois.SepClosed.absoluteInertia K Ω
  φ := φ
  dense := powers_dense K Ω φ hφ
  degree m h := arithmeticMod m h ∘ localResidueDegree K Ω
  lc m h := (arithmeticMod_lc m h).comp_continuous (localResidueDegree K Ω).continuous
  add m h σ τ := by simp only [Function.comp_apply, map_mul, arithmeticMod_mul]
  powers m h n i hi := by
    rw [← localResidueDegree_ker, MonoidHom.mem_ker] at hi
    change localResidueDegree K Ω i = 1 at hi
    rw [Function.comp_apply, map_mul, hi, mul_one, map_pow, degree_lift K Ω φ hφ,
      arithmeticMod_power]

open _root_.AlgebraicGeometry Langlands.BaseChange.Unitary
open scoped CategoryTheory.MonObj

variable (G : GroupScheme (Spec (CommRingCat.of 𝒪[K])))

/-- The group of periodic integral points, with the Galois action defined
by the arithmetic degree of each element. -/
def galoisIntegral := (galois K Ω φ hφ).integral (integralPointArithmeticFrobenius K G)

include hφ in
theorem galois_boundary [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [ConnectedSpace (integralSpecialFibre K G).X.left]
    (z : (Ω ≃ₐ[K] Ω) → periodicSubgroup (integralPointArithmeticFrobenius K G))
    (hz : IsLocallyConstant z)
    (hc : ∀ σ τ, z (σ * τ) = z σ * (galoisIntegral K Ω φ hφ G).act σ (z τ))
    (hi : ∀ i ∈ LocalGalois.SepClosed.absoluteInertia K Ω, z i = 1) :
    ∃ a, ∀ σ, z σ = a⁻¹ * (galoisIntegral K Ω φ hφ G).act σ a :=
  IntegralFrobenius.boundary_integral K G (galoisIntegral K Ω φ hφ G) z hz hc hi

end Langlands.Endoscopy.Weighted.FrobeniusDegrees
