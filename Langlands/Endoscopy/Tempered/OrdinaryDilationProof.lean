import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement
import Langlands.Endoscopy.Tempered.KernelRowsProof
import Langlands.Endoscopy.Weighted.JordanDeterminant
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant

/-! # Dilation of rational transversals and their orbital weights -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory MulAction HarmonicAnalysis LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

namespace KernelRows

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom]

private theorem stable_forward (K : Type) [Field K] [Algebra F K] (a : Fˣ)
    {x z : Space G} (h : z ∈ stable G K x) : a • z ∈ stable G K (a • x) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  change adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) x) =
    lieKernelMapLinear G (Algebra.ofId F K) z at hg
  change adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) ((a : F) • x)) =
    lieKernelMapLinear G (Algebra.ofId F K) ((a : F) • z)
  rw [map_smulₛₗ (lieKernelMapLinear G (Algebra.ofId F K)),
    map_smulₛₗ (lieKernelMapLinear G (Algebra.ofId F K)), map_smul, hg]

/-- Scalar extension and the geometric adjoint action both respect dilation. -/
theorem stable_dilate (K : Type) [Field K] [Algebra F K] (a : Fˣ) (x z : Space G) :
    a • z ∈ stable G K (a • x) ↔ z ∈ stable G K x := by
  refine ⟨fun h => ?_, stable_forward K a⟩
  simpa only [inv_smul_smul] using stable_forward K a⁻¹ h

variable [LocallyOfFiniteType G.X.hom]

theorem conjugate_dilate (g : rationalPoints G) (a : Fˣ) (x : Space G) :
    g • (a • x) = a • (g • x) :=
  map_smul (RationalLie.conjugation G g) (a : F) x

/-- Move an entire rational transversal, preserving its indexing. -/
def dilateOrbits {C E : Set (Space G)} (X : Orbits G C) (a : Fˣ)
    (h : ∀ z, a • z ∈ E ↔ z ∈ C) : Orbits G E where
  n := X.n
  point i := a • X.point i
  reps := by
    constructor
    · exact fun i => (h _).mpr (X.reps.mem i)
    · intro x hx
      have hm := (h (a⁻¹ • x)).mp (by rwa [smul_inv_smul])
      obtain ⟨i, g, hg⟩ := X.reps.covers _ hm
      change g • X.point i = a⁻¹ • x at hg
      refine ⟨i, g, ?_⟩
      change g • (a • X.point i) = x
      rw [conjugate_dilate, hg, smul_inv_smul]
    · rintro i j ⟨g, hg⟩
      apply X.reps.separates i j
      refine ⟨g, ?_⟩
      change g • (a • X.point i) = a • X.point j at hg
      rw [conjugate_dilate] at hg
      exact (MulAction.injective a) hg

theorem stabilizer_dilate (a : Fˣ) (x : Space G) :
    stabilizer (rationalPoints G) (a • x) = stabilizer (rationalPoints G) x := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, conjugate_dilate]
  exact (MulAction.injective a).eq_iff

/-- The change of the rational representatives before inserting Haar
measures or discriminants. -/
def Reindexes {I : Type*} (A : OrbitalRows G I) (i j : I) (a : Fˣ) : Prop :=
  ∃ σ : Fin (A.n i) ≃ Fin (A.n j),
    (∀ b, A.point j (σ b) = a ^ 2 • A.point i b) ∧
    ∀ b, A.weight j (σ b) = A.weight i b

/-- Scaled representatives with a bijection on their finite index sets. -/
theorem scaled_reps {C E : Set (Space G)} (X : Orbits G C) (a : Fˣ)
    (h : ∀ z, a ^ 2 • z ∈ E ↔ z ∈ C) :
    ∃ Y : Orbits G E, ∃ σ : Fin X.n ≃ Fin Y.n, ∀ i, Y.point (σ i) = a ^ 2 • X.point i :=
  ⟨dilateOrbits X (a ^ 2) h, Equiv.refl _, fun _ => rfl⟩

section
variable {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (K : Type) [Field K] [Algebra F K] {D : OrdinaryData G H}

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
private theorem image_iff (x : Space G) (y : Space H) (a : Fˣ)
    (h : D.Δ (a ^ 2 • y) (a ^ 2 • x) = D.Δ y x) :
    D.image (a ^ 2 • y) (a ^ 2 • x) ↔ D.image y x :=
  (D.support _ _).symm.trans ((iff_of_eq (congrArg (fun z : ℂ => z ≠ 0) h)).trans
    (D.support _ _))

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
private theorem build_index (r : OrdinaryRow K D) (a : Fˣ) (y : Space H)
    (hy : y ∈ D.rows) (X : Orbits G {z | D.image y z}) (Y : Orbits H (stable H K y))
    (σ : Fin r.X.n ≃ Fin X.n) (τ : Fin r.Y.n ≃ Fin Y.n)
    (hx : ∀ i, X.point (σ i) = a ^ 2 • r.X.point i)
    (hz : ∀ i, Y.point (τ i) = a ^ 2 • r.Y.point i)
    (hw : ∀ i, D.Δ y (X.point (σ i)) = D.Δ r.y (r.X.point i)) :
    ∃ r' : OrdinaryRow K D, r'.y = y ∧
      Reindexes (ordinarySource K D) r r' a ∧ Reindexes (ordinaryTarget K D) r r' a :=
  ⟨⟨y, hy, X, Y⟩, rfl, ⟨σ, hx, hw⟩, ⟨τ, hz, fun _ => rfl⟩⟩

theorem ordinary_index (hom : KernelRows.Homogeneous D) (r : OrdinaryRow K D) (a : Fˣ) :
    ∃ r' : OrdinaryRow K D, r'.y = a ^ 2 • r.y ∧
      Reindexes (ordinarySource K D) r r' a ∧ Reindexes (ordinaryTarget K D) r r' a := by
  obtain ⟨hy, delta⟩ := hom r.y r.mem a
  obtain ⟨X, σ, hx⟩ := scaled_reps (E := {z | D.image (a ^ 2 • r.y) z}) r.X a
    (fun z => image_iff z r.y a (delta z))
  obtain ⟨Y, τ, hz⟩ := scaled_reps (E := stable H K (a ^ 2 • r.y)) r.Y a
    (stable_dilate K (a ^ 2) r.y)
  exact build_index K r a _ hy X Y σ τ hx hz fun i =>
    (congrArg (D.Δ _) (hx i)).trans (delta _)

end

private theorem scale_det {V : Type} [AddCommGroup V] [Module F V] (A : Module.End F V)
    (c : F) (hc : c ≠ 0) :
    detModuloKernel (c • A) = c ^ Module.finrank F (V ⧸ A.ker) * detModuloKernel A := by
  have hk : A.ker.map (LinearEquiv.refl F V : V →ₗ[F] V) = (c • A).ker := by
    rw [LinearMap.ker_smul _ _ hc]
    simp
  let e := Submodule.Quotient.equiv A.ker (c • A).ker (LinearEquiv.refl F V) hk
  unfold detModuloKernel
  rw [← LinearMap.det_smul]
  refine Eq.trans ?_ (LinearMap.det_conj _ e)
  congr 1
  ext
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The square root of the absolute discriminant scales by the Haar
modulus to the dimension of the Lie algebra modulo the centralizer. -/
theorem discriminant_dilate (a : Fˣ) (x : Space G) :
    (lieDiscriminantFactor F (a ^ 2 • x) : ℂ) =
      dilationRadius a ^ orbitDim G x * (lieDiscriminantFactor F x : ℂ) := by
  have he : lieDiscriminant F (a ^ 2 • x) =
      ((a : F) ^ 2) ^ orbitDim G x * lieDiscriminant F x := by
    change detModuloKernel (LieAlgebra.ad F (Space G) (((a ^ 2 : Fˣ) : F) • x)) =
      _ * detModuloKernel (LieAlgebra.ad F (Space G) x)
    rw [Units.val_pow_eq_pow_val, map_smul]
    exact scale_det _ _ (pow_ne_zero 2 a.ne_zero)
  rw [lieDiscriminantFactor, lieDiscriminantFactor, he, map_mul, map_pow, map_pow,
    ← pow_mul, mul_comm 2 (orbitDim G x), pow_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (apply_nonneg _ _) _), Complex.ofReal_mul, Complex.ofReal_pow,
    dilationRadius, HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue]

/-- Coherence identifies the quotient measures at scalar multiples. -/
theorem term_dilate {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    (hp : LieTrace.Converges P) (hc : CoherentMeasures G P.dg P.measures)
    (a : Fˣ) (x y : Space G) (hx : Regular G x) (hy : Regular G y) (hxy : y = a ^ 2 • x)
    (w z : ℂ) (hw : z = w) (d : ℕ) (hd : orbitDim G x = d) :
    (term P hp y hy z).quotientMeasure = (term P hp x hx w).quotientMeasure ∧
    (term P hp y hy z).weight = dilationRadius a ^ d * (term P hp x hx w).weight := by
  subst y
  refine ⟨(kernelRows.{0} P hp).2.1 hc _ _ hy hx z w (stabilizer_dilate _ _), ?_⟩
  change z * (lieDiscriminantFactor F (a ^ 2 • x) : ℂ) =
    _ * (w * (lieDiscriminantFactor F x : ℂ))
  rw [discriminant_dilate, hd, hw, mul_left_comm]

/-- Reindexing the scaled transversal suffices when the residual weights agree. -/
theorem rescale_rows {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    (hp : LieTrace.Converges P) (hc : CoherentMeasures G P.dg P.measures)
    (d : ℕ) (hd : ∀ x, Regular G x → orbitDim G x = d)
    {I : Type*} (A : OrbitalRows G I) (hA : ∀ i j, Regular G (A.point i j))
    (i j : I) (a : Fˣ) (h : Reindexes A i j a) :
    (rows P hp A hA i).Rescales (rows P hp A hA j) d a := by
  obtain ⟨σ, hx, hw⟩ := h
  refine ⟨σ, fun b => ⟨hx b, ?_⟩⟩
  exact term_dilate P hp hc a _ _ (hA i b) (hA j (σ b)) (hx b) _ _ (hw b) d (hd _ (hA i b))

end KernelRows

open KernelRows

theorem ordinaryDilation : OrdinaryDilationStatement := by
  intro F _ _ _ _ G H _ _ _ _ K _ _ D ψ P Q hp hq hX hY d d' cp cq dx dy hom r a
  obtain ⟨r', hy, hs, ht⟩ := ordinary_index K hom r a
  exact ⟨r', hy, rescale_rows P hp cp d dx (ordinarySource K D) hX r r' a hs,
    rescale_rows Q hq cq d' dy (ordinaryTarget K D) hY r r' a ht⟩

end Langlands.Endoscopy.Tempered
