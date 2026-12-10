import Langlands.Global.SimilitudeAffineNormMultiplier
import Langlands.Global.SimilitudeLocalNormMultiplier
import Langlands.Shimura.Unitary.PlaceTensorDecomposition

/-! # Norm-multiplier surjectivity at the rational finite places -/

noncomputable section

universe u

open NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.GroupScheme Langlands.GroupScheme.SU3Root
open scoped CategoryTheory.MonObj TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.CentralSimple.UnitaryPoints

section Coefficients

variable {F E S T : Type u} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [CommRing S] [Algebra F S] [CommRing T] [Algebra F T]

private abbrev centerUnitMap (f : S →ₐ[F] T) : (E ⊗[F] S)ˣ →* (E ⊗[F] T)ˣ :=
  Units.map (Algebra.TensorProduct.map (AlgHom.id E E) f).toMonoidHom

private theorem centerUnitMap_conjugate (f : S →ₐ[F] T) (z : (E ⊗[F] S)ˣ) :
    centerUnitMap f (conjugateCoefficientUnit F E S z) =
      conjugateCoefficientUnit F E T (centerUnitMap f z) := by
  apply Units.ext
  change Algebra.TensorProduct.map (AlgHom.id E E) f
      (Algebra.TensorProduct.map (conjugation F E).toAlgHom (AlgHom.id F S) (z : E ⊗[F] S)) =
    Algebra.TensorProduct.map (conjugation F E).toAlgHom (AlgHom.id F T)
      (Algebra.TensorProduct.map (AlgHom.id E E) f (z : E ⊗[F] S))
  generalize (z : E ⊗[F] S) = w
  induction w using TensorProduct.inductionOn with
  | tmul e s => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

/-- Change coefficients in both coordinates of the norm-multiplier target. -/
def normMultiplierTargetMap (f : S →ₐ[F] T) (n : ℕ) :
    normMultiplierTarget F E S n →* normMultiplierTarget F E T n :=
  ((centerUnitMap f).prodMap (Units.map f.toMonoidHom)).comp
    (normMultiplierTarget F E S n).subtype |>.codRestrict _ (fun z => by
      have h := (mem_normMultiplierTarget F E S n z.val).mp z.property
      apply (mem_normMultiplierTarget F E T n _).mpr
      have hscalar : centerUnitMap f (scalarCoefficientUnit F E S z.val.2) =
          scalarCoefficientUnit F E T (Units.map f.toMonoidHom z.val.2) := Units.ext rfl
      change centerUnitMap f z.val.1 * conjugateCoefficientUnit F E T (centerUnitMap f z.val.1) =
        scalarCoefficientUnit F E T (Units.map f.toMonoidHom z.val.2) ^ n
      simpa only [map_mul, map_pow, centerUnitMap_conjugate, hscalar] using
        congrArg (centerUnitMap (E := E) f) h)

end Coefficients

section Completion

variable {k F E B : Type u} [Field k] [NumberField k] [Field F] [NumberField F]
  [Field E] [Algebra k F] [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra k B] [Algebra F B] [Algebra E B] [IsScalarTower k F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
  (h : ∀ a : B, σ a = τ a)
  (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))
  (v : Global.FinitePlace k)

local notation "R" => v.adicCompletion k
local notation "S" => F ⊗[k] R
local notation "L" w:max => Global.FiniteCompletion F (Subtype.val w)

set_option maxHeartbeats 850000 in
/-- The norm-multiplier map with multiplier in the smaller field is onto at every
finite completion of that field. -/
theorem restrictedNormMultiplierMap_finiteCompletion_surjective :
    Function.Surjective (restrictedNormMultiplierMap R σ τ h hτ) := by
  classical
  intro p
  let e := PlaceTensor.fieldTensorEquiv (K := F) v
  let f (w : FinitePlacesAbove F v) := (Pi.evalAlgHom F (fun w : FinitePlacesAbove F v => L w) w).comp
    e.toAlgHom
  let p₀ : normMultiplierTarget F E S (reducedDegree E B) :=
    ⟨(p.val.1, scalarCoefficientUnit k F R p.val.2), p.property⟩
  let p₁ (w : FinitePlacesAbove F v) := normMultiplierTargetMap (f w) (reducedDegree E B) p₀
  let g (w : FinitePlacesAbove F v) := finiteCompletionNormMultiplierLift τ hτ w.1 (p₁ w)
  let eB := PlaceTensor.placeTensorEquiv (K := F) v B
  let eU := PlaceTensor.placeUnitsEquiv (K := F) v B
  let x := eU.symm (fun w => (g w).val.1)
  have hx (w : FinitePlacesAbove F v) : eB (x : R ⊗[k] B) w = ((g w).val.1 : L w ⊗[F] B) :=
    congrArg (fun z : ∀ i : FinitePlacesAbove F v, (L i ⊗[F] B)ˣ => (z w : L w ⊗[F] B))
      (eU.apply_symm_apply _)
  have hc (w : FinitePlacesAbove F v) :
      eB (algebraMap R (R ⊗[k] B) (p.val.2 : R)) w =
        algebraMap (L w) (L w ⊗[F] B) ((p₁ w).val.2 : L w) := by
    change eB ((p.val.2 : R) ⊗ₜ[k] (1 : B)) w =
      (e ((1 : F) ⊗ₜ[k] (p.val.2 : R)) w) ⊗ₜ[F] (1 : B)
    rw [PlaceTensor.placeTensorEquiv_tmul, PlaceTensor.fieldTensorEquiv_tmul, map_one, mul_one]
  have hσe (w : FinitePlacesAbove F v) (y : R ⊗[k] B) :
      eB (σ.baseChange R y) w = τ.baseChange (L w) (eB y w) := by
    induction y using TensorProduct.inductionOn with
    | tmul r a =>
      change PlaceTensor.placeTensorEquiv v B (r ⊗ₜ[k] σ a) w =
        τ.baseChange (L w) (PlaceTensor.placeTensorEquiv v B (r ⊗ₜ[k] a) w)
      rw [PlaceTensor.placeTensorEquiv_tmul, PlaceTensor.placeTensorEquiv_tmul,
        AlgebraInvolution.baseChange_tmul, h]
    | add z y hz hy =>
      simp only [map_add, Pi.add_apply, hz, hy]
  let a : (σ.baseChange R).similitudes := ⟨(x, p.val.2), by
    apply ((σ.baseChange R).mem_similitudes_iff _).mpr
    apply eB.injective
    funext w
    change eB ((x : R ⊗[k] B) * σ.baseChange R x) w =
      eB (algebraMap R (R ⊗[k] B) (p.val.2 : R)) w
    rw [map_mul, Pi.mul_apply, hσe, hx, hc]
    have hg := congrArg (fun t => t.val.2)
      (finiteCompletionNormMultiplierLift_spec τ hτ w.1 (p₁ w))
    change (g w).val.2 = (p₁ w).val.2 at hg
    exact hg ▸ (((τ.baseChange (L w)).mem_similitudes_iff _).mp (g w).property)⟩
  refine ⟨a, Subtype.ext (Prod.ext ?_ rfl)⟩
  let a₀ := (restrictScalarsSimilitudeMap R σ τ h a).val.1
  change relativeNorm F E B S a₀ = p.val.1
  let eE := (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[F] E) e).trans
    (Algebra.TensorProduct.piRight F F E (fun w : FinitePlacesAbove F v => L w))
  have heE (w : FinitePlacesAbove F v) (z : E ⊗[F] S) :
      eE z w = Algebra.TensorProduct.map (AlgHom.id E E) (f w) z := by
    induction z using TensorProduct.inductionOn with
    | tmul a s =>
      change Algebra.TensorProduct.piRight F F E _ (a ⊗ₜ[F] e s) w = a ⊗ₜ[F] f w s
      rfl
    | add z y hz hy => simp only [map_add, Pi.add_apply, hz, hy]
  have heA (w : FinitePlacesAbove F v) (z : R ⊗[k] B) :
      Algebra.TensorProduct.map (f w) (AlgHom.id F B) (tensorEquiv k F B R z) = eB z w := by
    induction z using TensorProduct.inductionOn with
    | tmul r b =>
      change e ((1 : F) ⊗ₜ[k] r) w ⊗ₜ[F] b =
        PlaceTensor.placeTensorEquiv v B (r ⊗ₜ[k] b) w
      rw [PlaceTensor.fieldTensorEquiv_tmul, map_one, mul_one, PlaceTensor.placeTensorEquiv_tmul]
    | add z y hz hy => simp only [map_add, Pi.add_apply, hz, hy]
  apply Units.ext
  apply eE.injective
  funext w
  rw [heE, heE]
  have hx₀ : Units.map (Algebra.TensorProduct.map (f w) (AlgHom.id F B)).toMonoidHom a₀ =
      (g w).val.1 := by
    apply Units.ext
    change Algebra.TensorProduct.map (f w) (AlgHom.id F B) (tensorEquiv k F B R x) = _
    exact (heA w x).trans (hx w)
  have hN := relativeNorm_naturality F E B (f w) a₀
  rw [hx₀] at hN
  have hg := congrArg (fun t => t.val.1) (finiteCompletionNormMultiplierLift_spec τ hτ w.1 (p₁ w))
  change relativeNorm F E B (L w) (g w).val.1 = centerUnitMap (f w) p.val.1 at hg
  exact congrArg Units.val (hN.symm.trans hg)

open CategoryTheory Langlands.Shimura.AlgebraInvolution.SchemeModel

variable {κ : Type u} [Fintype κ] (b : Module.Basis κ k B)

set_option maxHeartbeats 850000 in
/-- The finite-completion surjectivity on actual affine points of the
restricted norm-multiplier morphism. -/
theorem restrictedNormMultiplierHom_finiteCompletion_surjective :
    Function.Surjective ((groupScheme b σ).affinePointsTarget
      (restrictedNormMultiplierHom b σ τ h hτ) (placeCompletion k (.inr v))) := by
  let A := CommAlgCat.of k R
  let e := restrictedNormMultiplierAffinePointsEquiv (k := k) (F := F) (E := E)
    (reducedDegree E B) A
  intro q
  obtain ⟨x, hx⟩ := restrictedNormMultiplierMap_finiteCompletion_surjective σ τ h hτ v (e q)
  let p := (affinePointsEquiv b σ A).symm x
  refine ⟨p, e.injective ?_⟩
  change restrictedNormMultiplierAffinePointsEquiv (reducedDegree E B) A
    ((groupScheme b σ).affinePointsTarget (restrictedNormMultiplierHom b σ τ h hτ) A
      ((affinePointsEquiv b σ A).symm x)) = e q
  rw [restrictedNormMultiplierHom_affinePoints, MulEquiv.apply_symm_apply]
  exact hx

end Completion

end Langlands.CentralSimple.UnitaryPoints

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple.UnitaryPoints Langlands.Global
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

set_option maxHeartbeats 850000 in
/-- The rational norm-multiplier morphism is onto on points over every finite
completion of `ℚ`. -/
theorem rationalNormMultiplierHom_finiteCompletion_surjective (v : Global.FinitePlace ℚ) :
    Function.Surjective ((SchemeModel.groupScheme b σ).affinePointsTarget
      (σ.rationalNormMultiplierHom b hσ) (placeCompletion ℚ (.inr v))) := by
  let _ := σ.isQuadraticExtension_rationalFixedCenter hσ
  let _ : Algebra σ.rationalFixedCenter B := σ.rationalFixedCenterAlgebra
  let _ := σ.rationalFixedCenterRatTower
  let _ := σ.rationalFixedCenterTower
  exact restrictedNormMultiplierHom_finiteCompletion_surjective
    (F := σ.rationalFixedCenter) (E := RationalCenter B)
    σ σ.overRationalFixedCenter (fun _ => rfl) (σ.apply_center_eq_conjugation hσ) v b

set_option maxHeartbeats 850000 in
/-- The twisted norm-multiplier morphism is onto the same target on points over
every finite completion of `ℚ`. -/
theorem rationalTwistNormMultiplierHom_finiteCompletion_surjective (a : Bˣ)
    (ha : σ (a : B) = a) (v : Global.FinitePlace ℚ) :
    Function.Surjective ((SchemeModel.groupScheme b (σ.hermitianTwist a ha)).affinePointsTarget
      (σ.rationalTwistNormMultiplierHom b hσ a ha) (placeCompletion ℚ (.inr v))) := by
  let _ := σ.isQuadraticExtension_rationalFixedCenter hσ
  let _ : Algebra σ.rationalFixedCenter B := σ.rationalFixedCenterAlgebra
  let _ := σ.rationalFixedCenterRatTower
  let _ := σ.rationalFixedCenterTower
  exact restrictedNormMultiplierHom_finiteCompletion_surjective
    (F := σ.rationalFixedCenter) (E := RationalCenter B)
    (σ.hermitianTwist a ha)
    (σ.overRationalFixedCenter.adjoint a ha) (fun _ => rfl)
    (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ)) v b

end Langlands.Shimura.AlgebraInvolution
