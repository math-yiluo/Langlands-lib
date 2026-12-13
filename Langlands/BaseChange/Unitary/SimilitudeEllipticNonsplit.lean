import Langlands.BaseChange.Unitary.SimilitudeEllipticBaseChange
import Langlands.BaseChange.Unitary.SimilitudeSplitCentralizer
import Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre

/-! # The quadratic centralizer of an elliptic regular similitude cannot split -/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Shimura
open Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

attribute [local instance] coeffAlgebra coeffTower

variable {k K P B F : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P] [FiniteDimensional K P]
  [Ring B] [Algebra k B] [Field F] [Algebra k F] [CharZero F]
  {d : ℕ} (b : Module.Basis (Fin d) k B) (s : AlgebraInvolution k B)

local notation "R" => CommRingCat.of F
local notation "G" => globalSimilitudeGroup b s
local notation "D" => (Gm (Spec (CommRingCat.of k))).toGrp
local notation "D'" => (Gm (Spec R)).toGrp
local notation "bc" => GroupScheme.baseChange (Spec.algebraMap k F)
local notation "E[" A "]" => affinePointsEquiv b s (CommAlgCat.of k A)

/-- Ellipticity precludes a splitting of the quadratic algebra over the fixed algebra. -/
theorem not_split_of_elliptic {g : (G).affinePoints (CommAlgCat.of k k)}
    (i' : D' ≅ (bc).obj D)
    (hg : IsSimilitudeRegular (i'.hom ≫ (bc).map (scalarTorus b s)) true
      (affinePointsBaseChangeMulEquiv k F F G
        ((G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k F)) g)))
    (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra (s.basePointsEquiv.symm (E[k] g)))
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    (j : P →ₐ[K] FixedAlgebra k K F) : False := by
  let v (A : CommAlgCat R) : Aˣ →* (s.baseChange A).similitudes := splitMultiplierSection e hn j
  let u (A : CommAlgCat R) : Aˣ →* (G).affinePoints (CommAlgCat.of k A) :=
    (E[A]).symm.toMonoidHom.comp (v A)
  have huv (A : CommAlgCat R) (x : Aˣ) : E[A] (u A x) = v A x :=
    (E[A]).apply_symm_apply _
  have hu (A C : CommAlgCat R) (f : A ⟶ C) (x : Aˣ) :
      (G).affinePointMap (CommAlgCat.ofHom (f.hom.restrictScalars k)) (u A x) =
        u C (Units.map f.hom.toRingHom.toMonoidHom x) := by
    apply (E[C]).injective
    rw [huv]
    refine (affinePointsEquiv_naturality b s (CommAlgCat.ofHom (f.hom.restrictScalars k))
      (u A x)).trans ?_
    rw [huv]
    exact splitMultiplierSection_map e hn j f.hom x
  have hc (A : CommAlgCat R) (x : Aˣ) :
      Commute (u A x) ((G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k A)) g) := by
    let f := CommAlgCat.ofHom (Algebra.ofId k A)
    have he : E[A] ((G).affinePointMap f g) =
        s.diagonalPoints A (s.basePointsEquiv.symm (E[k] g)) := by
      refine (affinePointsEquiv_naturality b s f g).trans ?_
      have h := s.basePointsEquiv.apply_symm_apply (E[k] g)
      exact (congrArg (s.pointsMap f.hom) h.symm).trans (s.pointsMap_diagonalPoints f.hom _)
    apply (E[A]).injective
    rw [map_mul, map_mul, huv, he]
    exact splitMultiplierSection_commute e hn j x
  have hy (A : CommAlgCat R) (x : Aˣ) (hx : x ^ 2 = 1) : x = 1 := by
    obtain ⟨z, hz, hz'⟩ := exists_scalar_of_sq_one_baseChange i' hg u hu hc A x hx
    have hw := congrArg (E[A]) hz'
    rw [affinePointsEquiv_scalarTorus, huv] at hw
    let a := Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k A)
    have h : (a z) ^ 2 = x := congrArg (s.baseChange A).multiplier hw
    rw [← map_pow, hz, map_one] at h
    exact h.symm
  have h0 := congrArg Units.val (hy (CommAlgCat.of F F) (-1) (by simp))
  change (-1 : F) = 1 at h0
  norm_num at h0

end Langlands.BaseChange.Unitary
