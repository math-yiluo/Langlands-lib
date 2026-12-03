import Langlands.Shimura.Unitary.ConjugateDivisionPlaceTransfer
import Langlands.Shimura.Unitary.ProductMatrixAlgebraInner
import Langlands.Global.AdelicGroupProduct

/-! # The restriction of Clozel's involution to the archimedean group -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open CategoryTheory NumberField IsDedekindDomain MulOpposite
open Langlands.GroupScheme Langlands.Shimura Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Shimura.FiniteUnitary
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E]
  [Ring A] [Algebra E₀ A] [Algebra E A] [IsScalarTower E₀ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E₀ E A n) [FiniteDimensional E A]

local notation "Gd" => divisionGroup (E := E) (A := A)
local notation "R" => InfiniteAdeleRing E
local notation "M" => Matrix (Fin n) (Fin n) R

omit [NumberField E₀] [IsScalarTower E₀ E A] [FiniteDimensional E A] in
private theorem isConjCompatible_infiniteAdeles :
    (semilinearInvolution D).IsConjCompatible
      (infiniteAdeleEquiv (cmConjugation E₀ E).toRingEquiv).toRingHom :=
  infiniteAdeleEquiv_diagonal (cmConjugation E₀ E).toRingEquiv

/-- Clozel's involution on the full infinite factor of the division group. -/
def divisionInfiniteInvolution :
    InfiniteAdelicGroupPoints E Gd ≃* InfiniteAdelicGroupPoints E Gd :=
  (semilinearInvolution D).pointsEquiv (Module.finBasis E A)
    (infiniteAdeleEquiv (cmConjugation E₀ E).toRingEquiv) (isConjCompatible_infiniteAdeles D)

/-- The actual matrix chart used by the infinite transfer. -/
abbrev divisionInfiniteMatrixChart (s : (R ⊗[E] A) ≃ₐ[R] M) :
    InfiniteAdelicGroupPoints E Gd ≃* InfiniteAdelicGL E n :=
  (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A) (CommAlgCat.of E R)).trans
    (Units.mapEquiv s.toRingEquiv.toMulEquiv)

omit [NumberField E₀] [IsScalarTower E₀ E A] in
/-- In the infinite matrix chart the involution is entrywise CM conjugation
of inverse transpose, followed by conjugation by a fixed unit. -/
theorem exists_divisionInfiniteMatrixChart_involution (s : (R ⊗[E] A) ≃ₐ[R] M) :
    ∃ U : InfiniteAdelicGL E n, ∀ g : InfiniteAdelicGroupPoints E Gd,
      divisionInfiniteMatrixChart s (divisionInfiniteInvolution D g) =
        U * Matrix.GeneralLinearGroup.map
          (infiniteAdeleEquiv (cmConjugation E₀ E).toRingEquiv).toRingHom
          (GeneralLinear.inverseTranspose n R (divisionInfiniteMatrixChart s g)) * U⁻¹ := by
  let σ := semilinearInvolution D
  let κ := infiniteAdeleEquiv (cmConjugation E₀ E).toRingEquiv
  let hκ := isConjCompatible_infiniteAdeles D
  let a : M ≃+* Mᵐᵒᵖ := s.symm.toRingEquiv.trans
    ((σ.tensorAntiEquiv κ hκ).trans s.toRingEquiv.op)
  let w : M ≃+* Mᵐᵒᵖ := κ.mapMatrix.trans (Matrix.transposeRingEquiv (Fin n) R)
  have ha (t : R) : a (algebraMap R M t) = op (algebraMap R M (κ t)) := by
    change s.toRingEquiv.op (σ.tensorAntiEquiv κ hκ (s.symm (algebraMap R M t))) = _
    rw [s.symm.commutes, σ.tensorAntiEquiv_apply_algebraMap]
    exact congrArg op (s.commutes (κ t))
  have hw (t : R) : w (algebraMap R M t) = op (algebraMap R M (κ t)) := by
    apply unop_injective
    change ((algebraMap R M t).map κ).transpose = algebraMap R M (κ t)
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  let f : M ≃ₐ[R] M :=
    { __ := RingEquiv.unop (w.symm.trans a)
      commutes' t := by
        have hwt : w (algebraMap R M (κ.symm t)) = op (algebraMap R M t) := by
          rw [hw, κ.apply_symm_apply]
        change unop (a (w.symm (op (algebraMap R M t)))) = _
        rw [← hwt, w.symm_apply_apply, ha, κ.apply_symm_apply]
        rfl }
  have hinner : ∃ U : InfiniteAdelicGL E n, ∀ X : M, f X = U.val * X * (U⁻¹).val :=
    Langlands.MatrixAlgebra.exists_unit_conj_of_algEquiv_pi f
  obtain ⟨U, hU⟩ := hinner
  refine ⟨U, fun g => Units.ext ?_⟩
  let b := Module.finBasis E A
  let e := FiniteAlgebraUnits.affinePointsEquiv b (CommAlgCat.of E R)
  have hg : e (divisionInfiniteInvolution D g) =
      FiniteAlgebraUnits.SemilinearInvolution.unitsHom hκ (e g) :=
    σ.affinePointsEquiv_pointsEquiv b κ hκ g
  let x : M := s ((e g)⁻¹).val
  have hx : f (unop (w x)) = unop (a x) := by
    change unop (a (w.symm (w x))) = unop (a x)
    rw [w.symm_apply_apply]
  change s (e (divisionInfiniteInvolution D g)).val =
    U.val * unop (w x) * (U⁻¹).val
  rw [hg]
  have hax : unop (a x) = s (σ.tensorMap κ.toRingHom hκ ((e g)⁻¹).val) := by
    change s (σ.tensorMap κ.toRingHom hκ (s.symm x)) = _
    rw [show s.symm x = ((e g)⁻¹).val from s.symm_apply_apply _]
  exact hax.symm.trans (hx.symm.trans (hU (unop (w x))))

variable [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)]

/-- Including the infinite group into the full adelic group commutes with
the involution. -/
theorem divisionAdelicInvolution_ofInfinite (g : InfiniteAdelicGroupPoints E Gd) :
    divisionAdelicInvolution D (AdelicGroupPoints.ofInfinite E Gd g) =
      AdelicGroupPoints.ofInfinite E Gd (divisionInfiniteInvolution D g) := by
  let σ := semilinearInvolution D
  let c := (cmConjugation E₀ E).toRingEquiv
  let b := Module.finBasis E A
  let f := AlgHom.fst E R (FiniteAdeles E)
  let f' := AlgHom.snd E R (FiniteAdeles E)
  let hκ : σ.IsConjCompatible (finiteAdeleEquiv c).toRingHom := finiteAdeleEquiv_diagonal c
  let x := AdelicGroupPoints.ofInfinite E Gd g
  have h₁ : AdelicGroupPoints.infinite E Gd (divisionAdelicInvolution D x) =
      divisionInfiniteInvolution D (AdelicGroupPoints.infinite E Gd x) := by
    rw [divisionAdelicInvolution_apply]
    exact σ.affinePointMap_pointsEquiv b (isConjCompatible_adelesConj D)
      (isConjCompatible_infiniteAdeles D) f f (fun _ => rfl) x
  have h₂ : AdelicGroupPoints.finite E Gd (divisionAdelicInvolution D x) =
      σ.pointsEquiv b (finiteAdeleEquiv c) hκ (AdelicGroupPoints.finite E Gd x) := by
    rw [divisionAdelicInvolution_apply]
    exact σ.affinePointMap_pointsEquiv b (isConjCompatible_adelesConj D)
      hκ f' f' (fun _ => rfl) x
  apply (AdelicGroupPoints.split E Gd).injective
  apply Prod.ext
  · change AdelicGroupPoints.infinite E Gd (divisionAdelicInvolution D x) =
      AdelicGroupPoints.infinite E Gd (AdelicGroupPoints.ofInfinite E Gd _)
    simpa only [x, AdelicGroupPoints.infinite_ofInfinite] using h₁
  · change AdelicGroupPoints.finite E Gd (divisionAdelicInvolution D x) =
      AdelicGroupPoints.finite E Gd (AdelicGroupPoints.ofInfinite E Gd _)
    simpa only [x, AdelicGroupPoints.finite_ofInfinite, map_one] using h₂

end Langlands.Shimura.HarrisClozel
