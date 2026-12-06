import Langlands.LinearAlgebra.MatrixConjugacyDescent
import Langlands.Shimura.Unitary.KottwitzSplitChartOrbitalTransport

/-! # Norm association in the matrix factors of a split chart -/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero splitGeometricBaseAlgebra extensionAlgebraInst
  extensionScalarTowerInst factorAlgebra

/-- Evaluation at one geometric matrix coordinate is a homomorphism to a general linear group. -/
def geometricMatrixCoordinate (C : GeometricChart c θ) (i : K →+* ℂ) :
    GeometricPoints σ p →* GeneralLinear n (PadicAlgCl p) where
  toFun x := Units.map (((Pi.evalRingHom _ i).comp C.coordinates.toRingHom).toMonoidHom) x.1.1
  map_one' := map_one _
  map_mul' x y := map_mul _ x.1.1 y.1.1

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
/-- The underlying matrix of `geometricMatrixCoordinate` is the geometric point matrix. -/
theorem geometricMatrixCoordinate_val (C : GeometricChart c θ) (i : K →+* ℂ)
    (x : GeometricPoints σ p) :
    (geometricMatrixCoordinate C i x).val = pointMatrices C (AlgHom.id ℚ (PadicAlgCl p)) x i := by
  simp only [pointMatrices, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
  rfl

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)

/-- A geometric conjugacy between the norm and a base point gives cyclic norm association in
all upper-place matrix factors. -/
theorem upperFactor_isNormAssociated_of_geometricConj
    {x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    {g : GeometricPoints σ p}
    (hg : g⁻¹ * D.extensionGeometricPoints (D.norm δ) * g = baseGeometricPoints x)
    (q : UpperPlace E K p) :
    IsNormAssociated (factorFrobenius D q.1) (localDegree p θ nfun * j)
      (upperFactor D hsplit q δ) ((baseCoordinates c hsplit x).1 q) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : IsEmpty (Fin n) := by rw [hn]; infer_instance
    exact ⟨1, Units.ext (Matrix.ext fun k => isEmptyElim k)⟩
  obtain ⟨q, hq⟩ := q
  obtain ⟨i, rfl⟩ := KottwitzDual.harrisPlace_surjective p θ q
  let q : UpperPlace E K p := ⟨harrisPlace p θ i, hq⟩
  let F := (harrisPlace p θ i).1.adicCompletion K
  let R := F ⊗[BaseField p] D.extension.field.Carrier
  let b : GeneralLinear n F := (baseCoordinates c hsplit x).1 q
  let N := cyclicNorm (factorFrobenius D q.1) (localDegree p θ nfun * j) (upperFactor D hsplit q δ)
  change ∃ a : GeneralLinear n R, a⁻¹ * N * a = Langlands.BaseChange.baseChange F R n b
  let φ : GeneralLinear n F →* GeneralLinear n (PadicAlgCl p) :=
    Matrix.GeneralLinearGroup.map (D.geometric.placeEmbedding i)
  let ψ : GeneralLinear n R →* GeneralLinear n (PadicAlgCl p) :=
    Matrix.GeneralLinearGroup.map (placeTensorEmbedding D.geometric D hn i)
  let ev := geometricMatrixCoordinate D.geometric i
  have hbase : ev (baseGeometricPoints x) = φ b := by
    apply Units.ext
    rw [geometricMatrixCoordinate_val, pointMatrices_baseGeometricPoints]
    rfl
  have hnorm : ev (D.extensionGeometricPoints (D.norm δ)) = ψ N := by
    apply Units.ext
    change (ev (D.extensionGeometricPoints (D.norm δ))).val =
      N.val.map (placeTensorEmbedding D.geometric D hn i)
    dsimp only [N]
    rw [← D.map_norm_of_twist _ (upperFactor D hsplit q) (upperFactor_twist D hsplit q) δ,
      upperFactor_val, extensionChart_map_placeTensorEmbedding, geometricMatrixCoordinate_val]
    simp only [pointMatrices, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
    rfl
  have he (z : GeneralLinear n F) : ψ (Langlands.BaseChange.baseChange F R n z) = φ z := by
    apply Units.ext
    ext k l
    change placeTensorEmbedding D.geometric D hn i (algebraMap F R (z.val k l)) = _
    rw [placeTensorEmbedding_algebraMap]
    rfl
  obtain ⟨hex, -, -⟩ := cyclicNormLemma F R (factorFrobenius D q.1) _ n
    (isCyclicAlgebra_factorFrobenius D q.1)
  obtain ⟨z, a, ha⟩ := hex (upperFactor D hsplit q δ)
  change a⁻¹ * N * a = Langlands.BaseChange.baseChange F R n z at ha
  have hz : (ψ a)⁻¹ * ψ N * ψ a = φ z := by
    have H := congrArg ψ ha
    rwa [map_mul, map_mul, map_inv, he] at H
  have hb : (ev g)⁻¹ * ψ N * ev g = φ b := by
    have H := congrArg ev hg
    rwa [map_mul, map_mul, map_inv, hnorm, hbase] at H
  let t := (ψ a)⁻¹ * ev g
  have ht : t⁻¹ * φ z * t = φ b := by
    rw [← hz, ← hb]
    dsimp only [t]
    group
  have ht' : φ z * t = t * φ b :=
    inv_mul_eq_iff_eq_mul.mp (by simpa only [mul_assoc] using ht)
  let : Infinite F := Infinite.of_injective _ (algebraMap K F).injective
  obtain ⟨s, hs⟩ := Langlands.LinearAlgebra.exists_units_intertwiner_of_map
    (F := F) (D.geometric.placeEmbedding i) t (congrArg Units.val ht')
  have hs' : s⁻¹ * z * s = b := by
    exact (by simpa only [mul_assoc] using
      (inv_mul_eq_iff_eq_mul.mpr (Units.ext hs) : s⁻¹ * (z * s) = b))
  refine ⟨a * Langlands.BaseChange.baseChange F R n s, ?_⟩
  rw [← hs', map_mul, map_mul, map_inv, ← ha]
  group

/-- The ordered norm of an extension point is cyclically associated in each upper-place
coordinate with the corresponding coordinate of any representative of its stable base class. -/
theorem upperFactor_isNormAssociated_of_isNormOf
    {gamma x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (hx : IsStablyConjugate gamma x) (hδ : D.IsNormOf gamma δ) (q : UpperPlace E K p) :
    IsNormAssociated (factorFrobenius D q.1) (localDegree p θ nfun * j)
      (upperFactor D hsplit q δ) ((baseCoordinates c hsplit x).1 q) := by
  obtain ⟨a, ha⟩ := hδ
  obtain ⟨b, hb⟩ := hx
  apply upperFactor_isNormAssociated_of_geometricConj D hsplit (g := a * b⁻¹) _ q
  calc
    (a * b⁻¹)⁻¹ * D.extensionGeometricPoints (D.norm δ) * (a * b⁻¹) =
        b * (a⁻¹ * D.extensionGeometricPoints (D.norm δ) * a) * b⁻¹ := by group
    _ = baseGeometricPoints x := by rw [ha, ← hb]; group

end Langlands.Shimura.KottwitzLocal
