import Langlands.Global.SimilitudeNormMultiplierHasse
import Langlands.Global.SimilitudeNormMultiplierNaturality
import Langlands.Global.AdelicTensorBaseChange

/-! # Rational lifting of adelically realized norm and multiplier values -/

noncomputable section

open scoped TensorProduct

universe u

namespace Langlands.Global

variable (k F : Type u) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

/-- Evaluate the scalar extension of the adeles of `k` at a place of `F`. -/
def numberFieldAdeleTensorAtPlace (v : Place F) :
    F ⊗[k] Adeles k →ₐ[F] placeCompletion F v :=
  (adeleProjection F v).comp (numberFieldAdeleTensorMap k F)

theorem numberFieldAdeleTensorAtPlace_diagonal (v : Place F) (a : k) :
    numberFieldAdeleTensorAtPlace k F v ((1 : F) ⊗ₜ[k] algebraMap k (Adeles k) a) =
      algebraMap F (placeCompletion F v) (algebraMap k F a) := by
  rw [numberFieldAdeleTensorAtPlace, AlgHom.comp_apply, numberFieldAdeleTensorMap_one_tmul,
    AdelicFunctoriality.adeleInclusion_diagonal]
  exact (adeleProjection F v).commutes _

end Langlands.Global

namespace Langlands.CentralSimple.UnitaryPoints

open Langlands.GroupScheme.SU3Root Langlands.ReducedNorm Langlands.Shimura

variable {k F E B : Type u} [Field k] [NumberField k] [Field F] [NumberField F]
  [Field E] [Algebra k F] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E] [Ring B] [Algebra k B] [algebraFB : Algebra F B] [Algebra E B]
  [towerKFB : IsScalarTower k F B] [towerFEB : IsScalarTower F E B] [FiniteDimensional E B]
  [Algebra.IsCentral E B] [IsSimpleRing B]

local notation "A" => Global.Adeles k
local notation "S" => F ⊗[k] A
local notation "K" v:max => Global.placeCompletion F v

/-- A rational value of the restricted norm and multiplier map lifts rationally
if its diagonal image lifts over the adeles. -/
theorem exists_restrictedNormMultiplier_of_adelic (σ : AlgebraInvolution k B)
    (τ : AlgebraInvolution F B) (h : ∀ a : B, σ a = τ a)
    (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    (d : restrictedNormMultiplierTarget k F E k (reducedDegree E B))
    (g : σ.Points A)
    (hg : restrictedNormMultiplierMap A σ τ h hτ g =
      restrictedNormMultiplierTargetMap (Algebra.ofId k A) _ d) :
    ∃ x : σ.Points k, restrictedNormMultiplierMap k σ τ h hτ x = d := by
  let e : E ⊗[F] (F ⊗[k] k) ≃ₐ[E] E :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E)
      (Algebra.TensorProduct.rid k F F)).trans (Algebra.TensorProduct.rid F E E)
  let z : Eˣ := Units.map e.toMonoidHom d.1.1
  have hz : (d.1.1 : E ⊗[F] (F ⊗[k] k)) = (z : E) ⊗ₜ[F] (1 : F ⊗[k] k) :=
    (e.symm_apply_apply _).symm
  let c : Fˣ := Units.map (algebraMap k F).toMonoidHom d.1.2
  let gF := restrictScalarsSimilitudeMap A σ τ h g
  have hn : (relativeNorm F E B S gF.1.1 : E ⊗[F] S) =
      (z : E) ⊗ₜ[F] (1 : S) := by
    have hn' := congrArg (fun p : restrictedNormMultiplierTarget k F E A (reducedDegree E B) =>
      (p.1.1 : E ⊗[F] S)) hg
    change (relativeNorm F E B S gF.1.1 : E ⊗[F] S) =
      Algebra.TensorProduct.map (AlgHom.id E E)
        (Algebra.TensorProduct.map (AlgHom.id F F) (Algebra.ofId k A))
        (d.1.1 : E ⊗[F] (F ⊗[k] k)) at hn'
    rwa [hz, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] at hn'
  have hc : (g.1.2 : A) = algebraMap k A (d.1.2 : k) :=
    congrArg (fun p : restrictedNormMultiplierTarget k F E A (reducedDegree E B) =>
      (p.1.2 : A)) hg
  have hlocal : HasLocalNormMultiplierLifts (asFirstKind τ) c z := by
    intro v
    let f := Global.numberFieldAdeleTensorAtPlace k F v
    let gv := τ.pointsMap f gF
    refine ⟨gv.1.1, ?_, ?_⟩
    · have hgv := ((τ.baseChange (K v)).mem_similitudes_iff gv.1).mp gv.2
      change (gv.1.1 : K v ⊗[F] B) * τ.baseChange (K v) gv.1.1 =
        f ((1 : F) ⊗ₜ[k] (g.1.2 : A)) ⊗ₜ[F] (1 : B) at hgv
      have hfc : f ((1 : F) ⊗ₜ[k] (g.1.2 : A)) = algebraMap F (K v) (c : F) := by
        rw [hc]
        exact Global.numberFieldAdeleTensorAtPlace_diagonal k F v (d.1.2 : k)
      rw [hfc] at hgv
      change (gv.1.1 : K v ⊗[F] B) * τ.baseChange (K v) gv.1.1 =
        (1 : K v) ⊗ₜ[F] algebraMap F B (c : F)
      simpa only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul] using hgv
    · have hnv := congrArg Units.val (relativeNorm_naturality F E B f gF.1.1)
      change (relativeNorm F E B (K v) gv.1.1 : E ⊗[F] K v) =
        Algebra.TensorProduct.map (AlgHom.id E E) f
          (relativeNorm F E B S gF.1.1 : E ⊗[F] S) at hnv
      rwa [hn, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] at hnv
  obtain ⟨x, hx, hnx⟩ := exists_normMultiplier_of_local (asFirstKind τ) hτ c z hlocal
  change (x : B) * τ x = algebraMap F B (c : F) at hx
  let xk := Units.map (Algebra.TensorProduct.includeRight : B →ₐ[k] k ⊗[k] B).toMonoidHom x
  have hxk : (xk, d.1.2) ∈ (σ.baseChange k).similitudes := by
    rw [AlgebraInvolution.mem_similitudes_iff]
    change ((1 : k) ⊗ₜ[k] (x : B)) * σ.baseChange k ((1 : k) ⊗ₜ[k] (x : B)) =
      (d.1.2 : k) ⊗ₜ[k] (1 : B)
    rw [AlgebraInvolution.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, h, hx]
    change (1 : k) ⊗ₜ[k] algebraMap F B (algebraMap k F (d.1.2 : k)) = _
    rw [← IsScalarTower.algebraMap_apply k F B]
    exact (Algebra.TensorProduct.includeRight : B →ₐ[k] k ⊗[k] B).commutes (d.1.2 : k)
  let x₀ : σ.Points k := ⟨(xk, d.1.2), hxk⟩
  refine ⟨x₀, Subtype.ext (Prod.ext (Units.ext ?_) rfl)⟩
  change (relativeNorm F E B (F ⊗[k] k)
      (restrictScalarsSimilitudeMap k σ τ h x₀).1.1 : E ⊗[F] (F ⊗[k] k)) = d.1.1
  have hunit : (restrictScalarsSimilitudeMap k σ τ h x₀).1.1 =
      Units.map
        (Algebra.TensorProduct.includeRight : B →ₐ[F] (F ⊗[k] k) ⊗[F] B).toMonoidHom x :=
    Units.ext (tensorEquiv_tmul k F B k 1 (x : B))
  rw [hunit, relativeNorm_includeRight, hnx, hz]

end Langlands.CentralSimple.UnitaryPoints

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple.UnitaryPoints
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
variable (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

/-- A rational norm and multiplier pair attained by an adelic similitude is
attained by a rational similitude. -/
theorem exists_rationalNormMultiplier_of_adelic
    (d : σ.rationalNormMultiplierTarget hσ ℚ) (g : σ.Points (Global.Adeles ℚ))
    (hg : σ.rationalNormMultiplierMap hσ (Global.Adeles ℚ) g =
      σ.rationalNormMultiplierTargetMap hσ (Algebra.ofId ℚ (Global.Adeles ℚ)) d) :
    ∃ x : σ.Points ℚ, σ.rationalNormMultiplierMap hσ ℚ x = d := by
  let _ := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact exists_restrictedNormMultiplier_of_adelic (algebraFB := σ.rationalFixedCenterAlgebra)
    (towerKFB := σ.rationalFixedCenterRatTower) (towerFEB := σ.rationalFixedCenterTower)
    σ σ.overRationalFixedCenter
    (fun _ => rfl) (σ.apply_center_eq_conjugation hσ) d g hg

/-- The same rational lifting property holds for the norm and multiplier map of
a hermitian twist, using the common target. -/
theorem exists_rationalTwistNormMultiplier_of_adelic (b : Bˣ) (hb : σ (b : B) = b)
    (d : σ.rationalNormMultiplierTarget hσ ℚ)
    (g : (σ.hermitianTwist b hb).Points (Global.Adeles ℚ))
    (hg : σ.rationalTwistNormMultiplierMap hσ (Global.Adeles ℚ) b hb g =
      σ.rationalNormMultiplierTargetMap hσ (Algebra.ofId ℚ (Global.Adeles ℚ)) d) :
    ∃ x : (σ.hermitianTwist b hb).Points ℚ, σ.rationalTwistNormMultiplierMap hσ ℚ b hb x = d := by
  let _ := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact exists_restrictedNormMultiplier_of_adelic (algebraFB := σ.rationalFixedCenterAlgebra)
    (towerKFB := σ.rationalFixedCenterRatTower) (towerFEB := σ.rationalFixedCenterTower)
    (σ.hermitianTwist b hb)
    (σ.overRationalFixedCenter.adjoint b hb) (fun _ => rfl)
    (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ)) d g hg

end Langlands.Shimura.AlgebraInvolution
