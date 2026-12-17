import Langlands.Endoscopy.Real.RealEllipticPlaneLift
import Langlands.Endoscopy.Real.RealEllipticSpinProof

/-! # The diagonal spin torus inside the paired Clifford algebra -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal EllipticFiltration EllipticPosition EllipticSpin EllipticSplitting
open Langlands.QuadraticForm CliffordAlgebra Multiplicative
open _root_.Matrix

variable {m : ℕ}

theorem torus_one : torus (m := m) 1 = 1 := by
  funext k
  cases k <;> simp [torus]

theorem torus_mul (a b : Half m → ℂˣ) (k : Index m) :
    torus (a*b) k = torus a k * torus b k := by
  cases k <;> simp [torus,mul_comm]

theorem torus_det (a : Half m → ℂˣ) : (Matrix.diagonal (torus a)).det = 1 := by
  rw [Matrix.det_diagonal,Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => Units.mul_inv (a i))

def diagonalAction (m : ℕ) : (Half m → ℂˣ) →* (Space m ℂ ≃ₗ[ℂ] Space m ℂ) where
  toFun a := (Matrix.diagonal (torus a)).toLinearEquiv'
    (Matrix.invertibleOfIsUnitDet _ (by rw [torus_det]; exact isUnit_one))
  map_one' := by
    apply LinearEquiv.ext
    intro v
    change Matrix.diagonal (torus (m := m) 1) *ᵥ v = v
    rw [torus_one,Matrix.diagonal_one',Matrix.one_mulVec]
  map_mul' a b := by
    apply LinearEquiv.ext
    intro v
    change Matrix.diagonal (torus (a*b)) *ᵥ v =
      Matrix.diagonal (torus a) *ᵥ (Matrix.diagonal (torus b) *ᵥ v)
    funext k
    simp only [Matrix.mulVec_diagonal,torus_mul,mul_assoc]

theorem diagonal_matrix (a : Half m → ℂˣ) :
    LinearMap.toMatrix' (diagonalAction m a).toLinearMap = Matrix.diagonal (torus a) :=
  LinearMap.toMatrix'_toLin' _

theorem diagonal_det (a : Half m → ℂˣ) : LinearEquiv.det (diagonalAction m a) = 1 := by
  apply Units.ext
  rw [LinearEquiv.coe_det,← LinearMap.det_toMatrix',diagonal_matrix,torus_det]; rfl

theorem diagonal_single (a : Half m → ℂˣ) (k : Index m) :
    diagonalAction m a (Pi.single k 1) = torus a k • Pi.single k (1 : ℂ) := by
  change Matrix.diagonal (torus a) *ᵥ Pi.single k 1 = _
  funext j
  simp [Matrix.mulVec_diagonal,Pi.single_apply]
  split <;> simp_all

variable [NeZero m]

def half (t : Point (X m)) : ℂˣ := t (ofAdd (halfSum m))

theorem half_square (t : Point (X m)) :
    (half t : ℂ) ^ 2 = ∏ i : Half m, (project t i : ℂ) := by
  have h : half t ^ 2 = ∏ i : Half m, project t i := by
    unfold half
    rw [← map_pow,square_halfSum,map_prod]
    rfl
  rw [← Units.val_pow_eq_pow_val,h]
  exact map_prod (Units.coeHom ℂ) (project t) Finset.univ

def coords (t : Point (X m)) (i : Half m) : ℂ := project t i

/-- Divide the simultaneous plane scaling by the all-positive half-spin character. -/
def normalized (m : ℕ) [NeZero m] : Point (X m) →* Cl m where
  toFun t := (↑(half t)⁻¹ : ℂ) • partialLift Finset.univ (coords t)
  map_one' := by
    have h : coords (m := m) 1 = 1 := rfl
    rw [h,partial_one]
    simp [half]
  map_mul' t u := by
    have h : coords (t*u) = coords t * coords u := rfl
    have e : half (t*u) = half t * half u := rfl
    rw [h,e,mul_inv,Units.val_mul,partial_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem normalized_even (t : Point (X m)) : involute (normalized m t) = normalized m t := by
  change involute ((↑(half t)⁻¹ : ℂ) • partialLift Finset.univ (coords t)) = _
  rw [map_smul,partial_even]; rfl

theorem normalized_norm (t : Point (X m)) : reverse (normalized m t) * normalized m t = 1 := by
  have h : (∏ i, coords t i) = (half t : ℂ) ^ 2 := (half_square t).symm
  change reverse ((↑(half t)⁻¹ : ℂ) • partialLift Finset.univ (coords t)) *
    ((↑(half t)⁻¹ : ℂ) • partialLift Finset.univ (coords t)) = 1
  rw [map_smul,smul_mul_assoc,mul_smul_comm,partial_norm,h,smul_smul,smul_smul,
    ← sq,← mul_pow,Units.inv_mul,one_pow,one_smul]

theorem normalized_gen (t : Point (X m)) (k : Index m) :
    normalized m t * gen k = torus (project t) k • (gen k * normalized m t) := by
  change (↑(half t)⁻¹ : ℂ) • partialLift Finset.univ (fun i => (project t i : ℂ)) * gen k =
    _ • (gen k * ((↑(half t)⁻¹ : ℂ) • partialLift Finset.univ (coords t)))
  rw [smul_mul_assoc,partial_gen,mul_smul_comm,smul_comm]
  rfl

theorem normalized_intertwine (t : Point (X m)) (v : Space m ℂ) :
    normalized m t * ι (quad m) v = ι (quad m) (diagonalAction m (project t) v) * normalized m t := by
  have e : v = ∑ k, v k • Pi.single k (1 : ℂ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [e]
  simp only [map_sum,map_smul,diagonal_single,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]
  exact Finset.sum_congr rfl (fun k _ => congrArg (fun x => v k • x) (normalized_gen t k))

/-- The diagonal spin torus in the Clifford model on complex points. -/
def embed (m : ℕ) [NeZero m] : Point (X m) →* Spin m :=
  ((normalized m).toHomUnits.prod ((diagonalAction m).comp project)).codRestrict
    (cliffordSpinLiftSubgroup (quad m)) (fun t =>
      ⟨normalized_even t,normalized_norm t,diagonal_det (project t),normalized_intertwine t⟩)

theorem weights (t : Point (X m)) : vector m (embed m t) = Matrix.diagonal (torus (project t)) :=
  diagonal_matrix (project t)

theorem normalized_of_project_one {t : Point (X m)} (ht : project t = 1) :
    normalized m t = algebraMap ℂ (Cl m) (↑(half t)⁻¹ : ℂ) := by
  have h : coords t = 1 := by funext i; simp [coords,ht]
  change (↑(half t)⁻¹ : ℂ) • partialLift Finset.univ (coords t) = _
  rw [h,partial_one,Algebra.smul_def,mul_one]

theorem scalar_mem (z : rootsOfUnity 2 ℂ) : CliffordSpinLift.scalar (quad m) z ∈ (embed m).range := by
  have hz : (z : ℂˣ) ^ 2 = 1 := z.property
  have he : (z : ℂˣ)⁻¹ ^ 2 = ∏ _ : Half m, (1 : ℂˣ) := by rw [inv_pow,hz,inv_one]; simp
  obtain ⟨t,⟨ha,hh⟩,_⟩ := (realEllipticSpin m ℂˣ (fun _ => 1) (z : ℂˣ)⁻¹).mp he
  have hp : project t = 1 := funext ha
  change half t = (z : ℂˣ)⁻¹ at hh
  refine ⟨t,Subtype.ext (Prod.ext (Units.ext ?_) ?_)⟩
  · change normalized m t = algebraMap ℂ (Cl m) ((z : ℂˣ) : ℂ)
    rw [normalized_of_project_one hp,hh,inv_inv]
  · change diagonalAction m (project t) = 1
    rw [hp,map_one]

theorem vectorTorus (m : ℕ) [NeZero m] : VectorTorus (vector m) (embed m) where
  isometry := isometry
  special := special
  weights := weights
  kernel g he := by
    obtain ⟨z,rfl⟩ := (kernel g).mp he
    exact scalar_mem z

theorem embed_injective (m : ℕ) [NeZero m] : Function.Injective (embed m) := by
  apply (injective_iff_map_eq_one _).mpr
  intro t ht
  have e := (weights t).symm
  rw [ht,map_one,Matrix.diagonal_eq_one] at e
  have hp : project t = 1 := by
    funext i
    exact Units.ext (congrFun e (.inl i))
  have hu : (CliffordSpinLift.unit (quad m) (embed m t) : Cl m) = 1 := by rw [ht,map_one]; rfl
  change normalized m t = 1 at hu
  rw [normalized_of_project_one hp, ← map_one (algebraMap ℂ (Cl m))] at hu
  have hh : (half t)⁻¹ = 1 := Units.ext ((algebraMap ℂ (Cl m)).injective hu)
  have h : half t = 1 := inv_eq_one.mp hh
  have he : (1 : ℂˣ) ^ 2 = ∏ _ : Half m, (1 : ℂˣ) := by simp
  exact ((realEllipticSpin m ℂˣ (fun _ => 1) 1).mp he).unique
    ⟨fun i => congrFun hp i,h⟩ ⟨fun _ => rfl,rfl⟩

end Langlands.Endoscopy.Real.EllipticClifford
