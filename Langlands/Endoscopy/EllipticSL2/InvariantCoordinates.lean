import Langlands.Endoscopy.Data.SL2Admissible
import Langlands.Endoscopy.EllipticSL2.GeometricCoordinates
import Langlands.Endoscopy.EllipticSL2.Transporter
import Langlands.Endoscopy.TransferFactor.TorusTransporter

/-! # The relative invariant in quadratic matrix coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open Data.SL2EllipticTorus
open scoped _root_.CategoryTheory.MonObj MatrixGroups QuadraticAlgebra TensorProduct

variable {F K : Type} [Field F] [Field K] [Algebra F K] {d : F}

local notation "A" => CommRingCat.of F
local notation "B" => CommAlgCat.of F F
local notation "R" => CommAlgCat.of F K
local notation "G" => SpecialLinear.groupScheme (Fin 2) A
local notation "TT" => WeilGm.normOne A (Extension d)
local notation "j" => affinePointsTarget TT (schemeEmbed d) R
local notation "e" => SpecialLinear.affinePointsEquiv (Fin 2) A R
local notation "b" => SpecialLinear.affinePointsEquiv (Fin 2) A B
local notation "m" => Matrix.SpecialLinearGroup.map (n := Fin 2) (algebraMap F K)

/-- The affine point corresponding to the given norm-one unit. -/
def torusPoint (z : Torus d) : affinePoints TT B := (affineTorusEquiv d B).symm z

/-- The affine point corresponding to the given special linear matrix. -/
def matrixPoint (δ : SL(2, F)) : affinePoints G B := (b).symm δ

theorem geometric_matrix_iff (x : affinePoints TT R) (g : SL(2, K)) :
    e (j x) = g ↔
      g.val 1 1 = g.val 0 0 ∧ g.val 1 0 = algebraMap F K d * g.val 0 1 ∧
      (WeilGm.affineUnitsEquiv A (Extension d) R
        (affinePointsTarget TT (WeilGm.normOneι A (Extension d)) R x)).val =
          1 ⊗ₜ[F] g.val 0 0 + ω ⊗ₜ[F] g.val 0 1 := by
  rw [affinePointsTarget_apply, affinePointsEquiv_schemeEmbed, affineTensor_expand]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h₁, h₂, h⟩
    have hc := congrArg (tensorCoordinates d K) h
    rw [tensorCoordinates_expand, tensorCoordinates_expand] at hc
    apply Subtype.ext
    rw [embed_val, matrix_apply]
    have hr := congrArg QuadraticAlgebra.re hc
    have hi := congrArg QuadraticAlgebra.im hc
    dsimp only at hr hi
    rw [hr, hi]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [h₁, h₂]

theorem matrix_smul (σ : K ≃ₐ[F] K) (g : affinePoints G R) :
    e (σ • g) = Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (e g) :=
  Corepresented.affinePointsEquiv_naturality (SpecialLinear.functor (Fin 2) A)
    (SpecialLinear.corepresentableBy (Fin 2) A) (CommAlgCat.ofHom σ.toAlgHom) g

theorem matrix_extend (g : affinePoints G B) :
    e (GaloisPoint.extend F K G g) = m (b g) :=
  Corepresented.affinePointsEquiv_naturality (SpecialLinear.functor (Fin 2) A)
    (SpecialLinear.corepresentableBy (Fin 2) A) (CommAlgCat.ofHom (Algebra.ofId F K)) g

theorem matrix_extend_torusPoint (z : Torus d) :
    e (j (GaloisPoint.extend F K TT (torusPoint z))) = m (embed d z) := by
  have hn := DFunLike.congr_fun (affinePointsTarget_naturality TT (schemeEmbed d)
    (CommAlgCat.ofHom (Algebra.ofId F K))) (torusPoint z)
  change GaloisPoint.extend F K G (torusPoint z ≫ (schemeEmbed d).hom.hom) =
    j (GaloisPoint.extend F K TT (torusPoint z)) at hn
  rw [← hn, matrix_extend, affinePointsEquiv_schemeEmbed]
  unfold torusPoint
  rw [MulEquiv.apply_symm_apply]
  rfl

variable [CharZero F] [Fact (¬ IsSquare d)]

/-- Scheme transport and matrix transport describe the same classes. -/
theorem isTorusTransporterClass_iff (z : Torus d) (δ : SL(2, F))
    (c : NormOneH1 F (Extension d) K) :
    IsTorusTransporterClass F K (T := schemeTorus d) (schemeEmbed d) (matrixPoint δ) (torusPoint z) c ↔
    ∃ g : SL(2, K), g * m (embed d z) * g⁻¹ = m δ ∧ IsTransporterClass F K d g c := by
  have he (g : affinePoints G R) :
      g * j (GaloisPoint.extend F K TT (torusPoint z)) * g⁻¹ = GaloisPoint.extend F K G (matrixPoint δ) ↔
        e g * m (embed d z) * (e g)⁻¹ = m δ := by
    rw [← (e).injective.eq_iff, map_mul, map_mul, map_inv, matrix_extend_torusPoint, matrix_extend,
      matrixPoint, MulEquiv.apply_symm_apply]
  constructor
  · rintro ⟨g, hg, w, hw, hc, hσ⟩
    refine ⟨e g, (he g).mp hg, w, hw, hc, fun σ => ?_⟩
    apply (geometric_matrix_iff (w.val σ) _).mp
    rw [hσ, map_mul, map_inv, matrix_smul]
  · rintro ⟨g, hg, w, hw, hc, hσ⟩
    obtain ⟨a, rfl⟩ := (e).surjective g
    refine ⟨a, (he a).mpr hg, w, hw, hc, fun σ => (e).injective ?_⟩
    rw [map_mul, map_inv, matrix_smul]
    exact (geometric_matrix_iff (w.val σ) _).mpr (hσ σ)

/-- The relative class for the multiplication torus gives a matrix transporter
with the same pushed-forward cocycle class. -/
theorem transporter_of_isInvariantClass (z : Torus d) (δ : SL(2, F))
    {c : TorusH1 F K (ellipticChoice F d).scTorus}
    (hc : IsInvariantClass F K (ellipticChoice F d) (matrixPoint δ) (torusPoint z) c) :
    ∃ g : SL(2, K), g * m (embed d z) * g⁻¹ = m δ ∧
      IsTransporterClass F K d g (torusH1Map F K (ellipticChoice F d).scToTorus c) :=
  (isTorusTransporterClass_iff z δ _).mp (hc.toTorus F K _)

end Langlands.Endoscopy.EllipticSL2
