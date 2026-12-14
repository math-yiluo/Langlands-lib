import Langlands.Global.HermitianFrameCoordinates
import Langlands.Global.HermitianAdelicPairing
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints
import Langlands.Global.RankinSelberg.EqualAnalyticPoisson

/-! # Adelic row coordinates for the Hermitian trace pairing -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open Langlands.Shimura Langlands.Algebra Module Langlands.Automorphic.CuspidalWhittaker
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic RationalRealAdelicPoints

local notation "Af" => FiniteAdeles ℚ
local notation "eR" => infiniteRealContinuousAlgEquiv

/-- The rational adele ring in split coordinates. -/
def joinAdele : (ℝ × Af) ≃ₜ+ Adeles ℚ where
  toFun x := (eR x.1, x.2)
  invFun x := ((eR).symm x.1, x.2)
  left_inv x := Prod.ext ((eR).symm_apply_apply x.1) rfl
  right_inv x := adeles_ext ((eR).apply_symm_apply x.1) rfl
  map_add' x y := adeles_ext (map_add eR x.1 y.1) rfl
  continuous_toFun := ((eR).continuous.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := ((eR).symm.continuous.comp continuous_fst).prodMk continuous_snd

theorem joinAdele_rational (r : ℚ) :
    joinAdele (algebraMap ℚ ℝ r, algebraMap ℚ Af r) = algebraMap ℚ (Adeles ℚ) r :=
  adeles_ext ((eR).commutes r) rfl

theorem joinAdele_mul (x y : ℝ × Af) : joinAdele (x * y) = joinAdele x * joinAdele y :=
  adeles_ext (map_mul eR x.1 y.1) rfl

theorem joinAdele_character (x : ℝ) (u : Af) :
    standardCharacter ℚ (joinAdele (x, u)) = (splitCharacter x u : ℂ) := by
  have h : adelicCharacter ℚ (joinAdele (x, 0)) = unitExp x := by
    refine Rat.denseRange_cast.induction_on x (isClosed_eq
      ((continuous_adelicCharacter ℚ).comp
        (joinAdele.continuous.comp (continuous_id.prodMk continuous_const))) continuous_unitExp) ?_
    intro r
    rw [adelicCharacter_of_integral ℚ _ (zero_mem _)]
    change unitExp (infiniteTrace ℚ (eR (algebraMap ℚ ℝ r))) = _
    rw [show eR (algebraMap ℚ ℝ r) = algebraMap ℚ (InfiniteAdeles ℚ) r from (eR).commutes r,
      infiniteTrace_algebraMap, Algebra.trace_self_apply]
  rw [standardCharacter_apply, splitCharacter, ← h, ← AddChar.map_add_eq_mul]
  have he : joinAdele (x, 0) + finiteToAdeles ℚ u = joinAdele (x, u) := by
    apply adeles_ext
    · exact add_zero _
    · exact zero_add _
  exact congrArg (fun z => (adelicCharacter ℚ z : ℂ)) he.symm

theorem standardCharacter_standard : IsStandardAdditiveCharacter ℚ (standardCharacter ℚ) := by
  refine ⟨continuous_standardCharacter ℚ, ?_, standardCharacter_algebraMap ℚ,
    fun x => Circle.norm_coe _⟩
  obtain ⟨x, hx⟩ := exists_adelicCharacter_ne_one ℚ
  intro h
  apply hx
  rw [← standardCharacter_eq_one_iff, h]
  rfl

variable {d : ℕ}

/-- Coordinate tuples as single rows. -/
def rationalRow (d : ℕ) : (Fin d → ℚ) ≃ RatRow ℚ d where
  toFun x := Matrix.of fun _ j => x j
  invFun X := fun j => X 0 j
  left_inv _ := rfl
  right_inv X := by ext i j; rw [Subsingleton.elim i (0 : Fin 1)]; rfl

/-- Reassemble real and finite coordinate tuples into one adelic row. -/
def joinRow (d : ℕ) : ((Fin d → ℝ) × (Fin d → Af)) ≃ₜ+ RowVector ℚ d where
  toFun x := Matrix.of fun _ j => joinAdele (x.1 j, x.2 j)
  invFun X := (fun j => (joinAdele.symm (X 0 j)).1, fun j => (joinAdele.symm (X 0 j)).2)
  left_inv x := by ext <;> simp
  right_inv X := by
    ext i j
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact joinAdele.apply_symm_apply _
  map_add' x y := by
    ext i j
    exact map_add joinAdele (x.1 j, x.2 j) (y.1 j, y.2 j)
  continuous_toFun := continuous_matrix fun i j => joinAdele.continuous.comp
    (((continuous_apply j).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_snd))
  continuous_invFun := (continuous_pi fun j =>
    (joinAdele.symm.continuous.comp (continuous_id.matrix_elem 0 j)).fst).prodMk
      (continuous_pi fun j => (joinAdele.symm.continuous.comp (continuous_id.matrix_elem 0 j)).snd)

variable {B : Type} [Ring B] [Algebra ℚ B] (b : Basis (Fin d) ℚ (B × B × B))
local notation "V" => (B × B × B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩

private def extendCoordinates (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R]
    [IsTopologicalRing R] [TopologicalSpace (R ⊗[ℚ] B)] [IsModuleTopology R (R ⊗[ℚ] B)] :
    (R ⊗[ℚ] B × R ⊗[ℚ] B × R ⊗[ℚ] B) ≃ₜ+ (Fin d → R) :=
  let := IsModuleTopology.isTopologicalAddGroup R (R ⊗[ℚ] B)
  let e := (extendedFrameBasis b R).equivFun
  { toAddEquiv := e.toAddEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

/-- A rational basis of triples identifies their adelic extensions with row space. -/
def frameRow : Z ≃ₜ+ RowVector ℚ d :=
  let r := extendCoordinates b ℝ
  let f := extendCoordinates b Af
  { toAddEquiv := (r.toAddEquiv.prodCongr f.toAddEquiv).trans (joinRow d).toAddEquiv
    continuous_toFun := (joinRow d).continuous.comp (r.continuous.prodMap f.continuous)
    continuous_invFun := (r.symm.continuous.prodMap f.symm.continuous).comp (joinRow d).symm.continuous }

theorem frameRow_diagonal (x : V) :
    frameRow b (frameDiagonal x) = ratRow ℚ d (rationalRow d (b.equivFun x)) := by
  ext i j
  change joinAdele ((extendedFrameBasis b ℝ).equivFun (frameExtension ℝ x) j,
    (extendedFrameBasis b Af).equivFun (frameExtension Af x) j) = algebraMap ℚ (Adeles ℚ) (b.equivFun x j)
  rw [extendedFrameBasis_rational, extendedFrameBasis_rational, joinAdele_rational]

theorem joinAdele_dot (x : Fin d → ℝ) (u : Fin d → Af) (y : Fin d → ℚ) :
    joinAdele (∑ i, x i * algebraMap ℚ ℝ (y i), ∑ i, u i * algebraMap ℚ Af (y i)) =
      ∑ i, joinAdele (x i, u i) * algebraMap ℚ (Adeles ℚ) (y i) := by
  let z := fun i => (x i, u i) * (algebraMap ℚ ℝ (y i), algebraMap ℚ Af (y i))
  have he : (∑ i, x i * algebraMap ℚ ℝ (y i), ∑ i, u i * algebraMap ℚ Af (y i)) =
      ∑ i, z i := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, z]
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [z, joinAdele_mul, joinAdele_rational]

variable [Module.Finite ℚ B] [IsSimpleRing B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (ha : IsUnit (a : B))

/-- In the row model a rational frequency acts by its polar dual coordinates. -/
theorem frameRow_pairing (x : Z) (y : V) :
    (adelicFramePairing σ a x (frameDiagonal y) : ℂ) =
      pairingCharacter ℚ (standardCharacter ℚ) d (rationalRow d (frameDualCoordinates b σ a ha y))
        (frameRow b x) := by
  let r := (extendedFrameBasis b ℝ).equivFun x.1
  let u := (extendedFrameBasis b Af).equivFun x.2
  let w := frameDualCoordinates b σ a ha y
  change (splitCharacter
    (frameTracePolar (σ.baseChange ℝ) (1 ⊗ₜ[ℚ] (a : B)) x.1 (frameExtension ℝ y))
    (frameTracePolar (σ.baseChange Af) (1 ⊗ₜ[ℚ] (a : B)) x.2 (frameExtension Af y)) : ℂ) =
      standardCharacter ℚ (∑ i, joinAdele (r i, u i) * algebraMap ℚ (Adeles ℚ) (w i))
  rw [frameTracePolar_coordinates b σ a ℝ, frameTracePolar_coordinates b σ a Af,
    ← joinAdele_dot, joinAdele_character]
  simp only [w, r, u, frameDualCoordinates_apply]

end Langlands.Global.WeilSiegel
