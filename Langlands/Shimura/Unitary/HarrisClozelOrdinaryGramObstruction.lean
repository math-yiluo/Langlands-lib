import Langlands.Algebra.CentralSimple.UnitaryEmbeddingNormObstruction
import Langlands.ClassFieldTheory.Global.QuadraticIdeleNormObstruction
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.MathlibComparison

/-! # The norm obstruction of a symmetric Gram parameter -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency.types false

open NumberField
open scoped TensorProduct
open Langlands.CentralSimple Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Langlands.ClassFieldTheory.Global GlobalClassFieldTheory.Reciprocity

namespace Langlands.Shimura.HarrisClozel

universe u

variable {E F K L A : Type u} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Field K] [NumberField K] [Algebra E K] [FiniteDimensional E K]
  [Field L] [NumberField L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  [Algebra E L] [Algebra F L] [IsScalarTower E K L] [IsScalarTower E F L]
  [FiniteDimensional F L]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]

local notation "R" => NumberField.AdeleRing (𝓞 E) E

/-- Take the fixed-field unit in the base-changed maximal subfield into the
ambient algebra with involution. -/
def adelicGramFixedFieldUnit (ε : L →ₐ[F] A) (ι : K →ₐ[E] L) :
    (R ⊗[E] K)ˣ →* (R ⊗[E] A)ˣ :=
  Units.map (Algebra.TensorProduct.map (AlgHom.id R R) ((ε.restrictScalars E).comp ι)).toMonoidHom

private theorem ordinaryIdeles_norm_relativeUnits_val {M : Type u}
    [Field M] [NumberField M] [Algebra E M] [FiniteDimensional E M] (b : (R ⊗[E] M)ˣ) :
    (IdeleGroup.equivAdeleRingUnits
      (IdeleGroup.norm E M (relativeIdeleBaseChangeMulEquiv (K := E) (L := M) b))).val =
      Algebra.norm R (b : R ⊗[E] M) := by
  rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv]
  change ((IdeleGroup.equivAdeleRingUnits (K := E))
    ((IdeleGroup.equivAdeleRingUnits (K := E)).symm (Units.map (Algebra.norm R) b))).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- A fixed-field parameter in an adelic Gram equation has trivial quadratic Artin
obstruction as soon as the fixed field has a real place over a ramified real place. -/
theorem ordinaryGram_quadraticIdeleNormObstruction_eq_one
    (τ : FirstKindInvolution E A)
    (hτ : ∀ a : F, τ (algebraMap F A a) = algebraMap F A (conjugation E F a))
    (hdim : Module.finrank F A = Module.finrank F L ^ 2)
    (ε : L →ₐ[F] A) (e : F ⊗[E] K ≃ₐ[F] L) (ι : K →ₐ[E] L)
    (hι : ∀ k : K, e ((1 : F) ⊗ₜ[E] k) = ι k)
    (g : Aˣ) (hg : τ (g : A) = g)
    (w : InfinitePlace K) (hw : w.IsReal)
    (hv : (chosenInfinitePlaceAbove (L := F) (infinitePlaceBelow (K := E) w)).IsRamified E)
    (b : (R ⊗[E] K)ˣ) (x : (R ⊗[E] A)ˣ)
    (hGram : ((1 : R) ⊗ₜ[E] (g : A)) * (adelicGramFixedFieldUnit ε ι b : R ⊗[E] A) =
      (x : R ⊗[E] A) * τ.baseChange R x) :
    quadraticIdeleNormObstruction K L (relativeIdeleBaseChangeMulEquiv (K := E) (L := K) b) = 1 := by
  let : FiniteDimensional E F :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
  obtain ⟨d, -, hd⟩ := unitaryEmbeddingNormObstruction E F A K L τ hτ hdim ε e ι hι g hg
  obtain ⟨z, hz⟩ := hd R b x hGram
  let z' := Units.map (Algebra.TensorProduct.comm E F R).toMonoidHom z
  let a := relativeIdeleBaseChangeMulEquiv (K := E) (L := K) b
  let c := relativeIdeleBaseChangeMulEquiv (K := E) (L := F) z'
  have hnorm :
      IdeleGroup.norm E K a = IdeleGroup.principalIdele E d⁻¹ * IdeleGroup.norm E F c := by
    apply (IdeleGroup.equivAdeleRingUnits (K := E)).injective
    apply Units.ext
    rw [map_mul, Units.val_mul, IdeleGroup.equivAdeleRingUnits_principalIdele]
    rw [ordinaryIdeles_norm_relativeUnits_val b, ordinaryIdeles_norm_relativeUnits_val z']
    change Algebra.norm R (b : R ⊗[E] K) = algebraMap E R (↑d⁻¹ : E) *
      Langlands.Algebra.tensorNorm E F R z
    rw [hz, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  exact (quadraticIdeleNormObstruction_norm_eq_one_iff K L E F w hw hv a).mp
    ((quadraticIdeleNormObstruction_eq_one_iff E F (IdeleGroup.norm E K a)).mpr ⟨d⁻¹, c, hnorm⟩)

end Langlands.Shimura.HarrisClozel
