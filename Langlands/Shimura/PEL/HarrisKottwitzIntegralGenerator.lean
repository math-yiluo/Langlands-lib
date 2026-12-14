import Langlands.Shimura.PEL.HarrisKottwitzResidueGenerator

/-! # Lifting a cyclic vector to the integral module -/

noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Module Matrix IsLocalRing
open scoped Matrix

variable {O R J : Type} [CommRing O] [IsLocalRing O] [Ring R] [Algebra O R]
    [Fintype J] [DecidableEq J] (ρ : R →ₐ[O] Matrix J J O)

/-- The matrix action on coordinates reduced modulo the maximal ideal. -/
def residueAction : R →+* Matrix J J (ResidueField O) :=
  (residue O).mapMatrix.comp ρ.toRingHom

theorem residueAction_scalar (r : R) (c : ResidueField O) :
    ∃ s : R, residueAction ρ s = c • residueAction ρ r := by
  obtain ⟨a,rfl⟩ := residue_surjective c
  refine ⟨a • r, ?_⟩
  ext i j
  change residue O (ρ (a • r) i j) = residue O a * residue O (ρ r i j)
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem lift_cyclic (x : J → O)
    (hx : ∀ y : J → ResidueField O, ∃ r : R, residueAction ρ r *ᵥ (residue O ∘ x) = y)
    (z : J → O) : ∃ r : R, ρ r *ᵥ x = z := by
  choose a ha using fun j => hx (fun i => (1 : Matrix J J (ResidueField O)) i j)
  let B : Matrix J J O := Matrix.of fun i j => (ρ (a j) *ᵥ x) i
  have hB : (residue O).mapMatrix B = 1 := by
    ext i j
    exact ((residue O).map_mulVec (ρ (a j)) x i).trans (congrFun (ha j) i)
  have hu : IsUnit B.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, hB, det_one]
    exact one_ne_zero
  let w := B⁻¹ *ᵥ z
  refine ⟨∑ j, w j • a j, ?_⟩
  calc
    _ = B *ᵥ w := by
      simp only [map_sum, map_smul, Matrix.sum_mulVec, Matrix.smul_mulVec]
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = z := by unfold w; rw [mulVec_mulVec, mul_nonsing_inv B hu, one_mulVec]

variable {L : Type} [Field L] (τ : O →+* L) [IsLocalHom τ]
    [Finite (ResidueField O)]
    (hL : letI := (ResidueField.lift τ).toAlgebra; Algebra.IsAlgebraic (ResidueField O) L)
    (v : J → L) (hv : Submodule.span L (Set.range fun r : R => (ρ r).map τ *ᵥ v) = ⊤)

/-- Obtain a generator of a free integral module from a spanning geometric orbit. -/
def integralGenerator : {x : J → O // ∀ y : J → O, ∃ r : R, ρ r *ᵥ x = y} := by
  letI := (ResidueField.lift τ).toAlgebra
  letI : Algebra.IsAlgebraic (ResidueField O) L := hL
  have h : GeometricCyclic (residueAction ρ) v := by
    have he (r : R) : (residueAction ρ r).map (algebraMap (ResidueField O) L) = (ρ r).map τ := by
      ext i j
      exact ResidueField.lift_residue_apply τ (ρ r i j)
    simpa only [GeometricCyclic, he] using hv
  let g := residueGenerator (residueAction ρ) (residueAction_scalar ρ) v h
  choose x hx using fun i => residue_surjective (g.val i)
  exact ⟨x, lift_cyclic ρ x (by rw [show residue O ∘ x = g.val from funext hx]; exact g.prop)⟩

/-- Transfer the integral generator to a module in the chosen coordinates. -/
def basisGenerator {M : Type} [AddCommGroup M] [Module O M] (b : Basis J O M)
    (f : R →ₐ[O] Module.End O M) (w : J → L)
    (hw : Submodule.span L (Set.range fun r : R =>
      (LinearMap.toMatrix b b (f r)).map τ *ᵥ w) = ⊤)
    (halg : letI := (ResidueField.lift τ).toAlgebra; Algebra.IsAlgebraic (ResidueField O) L) :
    {x : M // ∀ y : M, ∃ r : R, f r x = y} := by
  let m := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp f
  let g := integralGenerator m τ halg w hw
  let x := b.equivFun.symm g.val
  have hx : b.equivFun x = g.val := b.equivFun.apply_symm_apply _
  refine ⟨x, fun y => ?_⟩
  obtain ⟨r, hr⟩ := g.prop (b.equivFun y)
  refine ⟨r, b.equivFun.injective ?_⟩
  rw [← hr, ← hx]
  exact (LinearMap.toMatrix_mulVec_repr b b (f r) x).symm

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
