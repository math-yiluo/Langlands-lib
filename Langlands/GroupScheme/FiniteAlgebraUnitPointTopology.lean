import Langlands.GroupScheme.FiniteAlgebraUnits
import Langlands.GroupScheme.AffinePointTopology
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # The affine point topology of finite-algebra units -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.MonObj TensorProduct Topology

namespace Langlands.GroupScheme.FiniteAlgebraUnits

universe u

variable {k A R : Type u} [Field k] [Ring A] [Algebra k A] [CommRing R] [Algebra k R]
  {d : ℕ} (b : Module.Basis (Fin d) k A)

local notation "S" => CommAlgCat.of (CommRingCat.of k) R
local notation "G" => groupScheme b
local notation "E" => affinePointsEquiv b S

private theorem affinePointEvaluation_eq_unitCoefficientMap (x : (R ⊗[k] A)ˣ)
    (a : Γ((G).X.left, ⊤)) :
    (G).affinePointEvaluation S ((E).symm x) a =
      unitCoefficientMap b x ((Scheme.ΓSpecIso (CommRingCat.of (candidateRing b))).hom a) := by
  let f := CommAlgCat.ofHom (unitCoefficientMap b x)
  have h : (E).symm x = (algSpec (CommRingCat.of k)).map f.op := by
    apply (E).injective
    rw [(E).apply_symm_apply]
    exact ((Corepresented.affinePointsEquiv_map (functor k A) (corepresentableBy b) S f).trans
      (algebraicPoint_unitCoefficientMap b x)).symm
  rw [h]
  change (((Spec.map (CommRingCat.ofHom f.hom.toRingHom)).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom) a) = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

variable [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace (R ⊗[k] A)] [IsModuleTopology R (R ⊗[k] A)]

local instance : TopologicalSpace ((G).affinePoints S) := (G).affinePointsTopologicalSpace S

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private theorem continuous_unitBasisCoordinate (i : Fin d) :
    Continuous (fun u : (R ⊗[k] A)ˣ => (b.baseChange R).repr u.val i) :=
  (IsModuleTopology.continuous_of_linearMap ((b.baseChange R).coord i)).comp Units.continuous_val

private theorem continuous_polynomialCoefficient (p : coordinateRing k d) :
    Continuous (fun u : (R ⊗[k] A)ˣ => coefficientMap b u.val p) := by
  simp only [coefficientMap, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact (MvPolynomial.map (algebraMap k R) p).continuous_eval.comp
    (continuous_pi (continuous_unitBasisCoordinate b))

omit [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace (R ⊗[k] A)] [IsModuleTopology R (R ⊗[k] A)] in
private theorem coefficientMap_determinant (u : (R ⊗[k] A)ˣ) :
    coefficientMap b u.val (determinant b) = Algebra.norm R u.val := by
  rw [← norm_evaluatedElement, evaluatedElement_coefficientMap]

private theorem continuous_unitCoefficientMap (a : candidateRing b) :
    Continuous (fun u : (R ⊗[k] A)ˣ => unitCoefficientMap b u a) := by
  let : Module.Finite R (R ⊗[k] A) := Module.Finite.of_basis (b.baseChange R)
  let : IsTopologicalRing (R ⊗[k] A) := IsModuleTopology.isTopologicalRing R _
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (.powers (determinant b)) a
  obtain ⟨j, hj⟩ := q.property
  have he (u : (R ⊗[k] A)ˣ) :
      unitCoefficientMap b u (IsLocalization.mk' (candidateRing b) p q) =
        coefficientMap b u.val p * coefficientMap b (u⁻¹).val (determinant b) ^ j := by
    have hmul := congrArg (unitCoefficientMap b u) (IsLocalization.mk'_spec (candidateRing b) p q)
    rw [map_mul, unitCoefficientMap_algebraMap, unitCoefficientMap_algebraMap, ← hj, map_pow]
      at hmul
    have hinv : coefficientMap b u.val (determinant b) *
        coefficientMap b (u⁻¹).val (determinant b) = 1 := by
      rw [coefficientMap_determinant, coefficientMap_determinant, ← map_mul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    calc
      _ = (unitCoefficientMap b u (IsLocalization.mk' (candidateRing b) p q) *
            coefficientMap b u.val (determinant b) ^ j) *
          coefficientMap b (u⁻¹).val (determinant b) ^ j := by
        rw [mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
      _ = _ := by rw [hmul]
  simp_rw [he]
  exact (continuous_polynomialCoefficient b p).mul
    (((continuous_polynomialCoefficient b (determinant b)).comp continuous_inv).pow j)

omit [IsTopologicalRing R]
  [TopologicalSpace (R ⊗[k] A)] [IsModuleTopology R (R ⊗[k] A)] in
private theorem continuous_basisCoordinate_of_affinePoint (i : Fin d) :
    Continuous (fun x : (G).affinePoints S => (b.baseChange R).repr (E x).val i) := by
  let a : Γ((G).X.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (candidateRing b))).inv
      (algebraMap (coordinateRing k d) (candidateRing b) (MvPolynomial.X i))
  convert (G).continuous_affinePointEvaluation S a using 1
  funext x
  obtain ⟨u, rfl⟩ := (E).symm.surjective x
  rw [(E).apply_symm_apply, affinePointEvaluation_eq_unitCoefficientMap]
  simp [a, coefficientMap]

/-- The finite-algebra affine point topology is the topology of the actual
tensor-algebra unit group with its module topology. -/
def affinePointsContinuousEquiv : (G).affinePoints S ≃ₜ* (R ⊗[k] A)ˣ where
  toMulEquiv := E
  continuous_toFun := by
    let : ContinuousAdd (R ⊗[k] A) := IsModuleTopology.toContinuousAdd R _
    have hval : Continuous (fun x : (G).affinePoints S => (E x).val) := by
      let e := (b.baseChange R).equivFun
      have he : Continuous (fun x : (G).affinePoints S => e (E x).val) :=
        continuous_pi (continuous_basisCoordinate_of_affinePoint b)
      have hc : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
      have h := hc.comp he
      change Continuous (fun x : (G).affinePoints S => e.symm (e (E x).val)) at h
      simpa only [LinearEquiv.symm_apply_apply] using h
    apply Units.continuous_iff.mpr
    refine ⟨hval, ?_⟩
    have hi := hval.comp ((G).affinePointsContinuousInv S).continuous_inv
    change Continuous (fun x : (G).affinePoints S => (E (x⁻¹)).val) at hi
    change Continuous (fun x : (G).affinePoints S => ((E x)⁻¹).val)
    simpa only [map_inv] using hi
  continuous_invFun := by
    change Continuous (E).symm
    apply ((G).continuous_affinePoints_iff S _).mpr
    intro a
    change Continuous (fun x : (R ⊗[k] A)ˣ => (G).affinePointEvaluation S ((E).symm x) a)
    have he : (fun x : (R ⊗[k] A)ˣ => (G).affinePointEvaluation S ((E).symm x) a) =
        fun x => unitCoefficientMap b x ((Scheme.ΓSpecIso (CommRingCat.of (candidateRing b))).hom a) :=
      funext fun x => affinePointEvaluation_eq_unitCoefficientMap b x a
    rw [he]
    exact continuous_unitCoefficientMap b _

end Langlands.GroupScheme.FiniteAlgebraUnits
