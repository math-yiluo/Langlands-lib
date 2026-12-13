import Langlands.Covering.KazhdanPatterson.KPFieldPairing
import Langlands.Covering.KazhdanPatterson.KPRecognition
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceKernelGlobalizationProof
import Langlands.BaseChange.CyclicInductionCentralizer

/-! # The Steinberg relation on field tori -/

noncomputable section

namespace Langlands.KazhdanPatterson.KPCommutatorData

open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_surjective sectionMap)
open Matrix.SpecialLinearGroup (toGL)
open BaseChange Covering.BrylinskiDeligne KTheory
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

variable {F A E : Type} [Field F] [CommGroup A] {H : Fˣ →* Fˣ →* A}
  (D : KPCommutatorData H) [Field E] [Algebra F E] [FiniteDimensional F E]

private def corootEntries (x : Eˣ) (i : Fin 3) : Eˣ :=
  if i = 0 then x else if i = 1 then x⁻¹ else 1

private theorem coroot_det (x : Eˣ) : determinant (diagonalUnits (corootEntries x)) = 1 := by
  rw [determinant_diagonalUnits, diagonalDeterminant_apply]
  simp [Fin.prod_univ_succ, corootEntries]

private def restrictedCocycle (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] :
    CentralTwoCocycle (GeneralLinear 3 E) A :=
  (D.cocycle (3 * Module.finrank F E)).pullback (restrictionEmbedding (Module.finBasis F E) 3)

private theorem lifted_commutator (v x : Eˣ) :
    ⁅sectionMap (D.restrictedCocycle E) (firstTorusLine 2 v),
      sectionMap (D.restrictedCocycle E) (diagonalUnits (corootEntries x))⁆ =
      inl (D.restrictedCocycle E) (D.fieldPairing E x v)⁻¹ := by
  let b := Module.finBasis F E
  let t : Fin 3 → Eˣ := Pi.mulSingle (0 : Fin 3) v
  let u := corootEntries x
  have hc : Commute (diagonalUnits t) (diagonalUnits u) := (Commute.all t u).map _
  rw [CentralTwoCocycle.commutator_of_commute _ _ _ hc]
  congr 1
  have h := D.restriction_diagonal_pair b (by decide : 0 < 3) t u
  unfold adjusted at h
  rw [determinant_restrictionEmbedding, determinant_restrictionEmbedding, coroot_det,
    map_one, map_one, div_one] at h
  refine h.trans ?_
  rw [← D.fieldPairing_swap]
  simp [Fin.prod_univ_succ, t, u, Pi.mulSingle_apply, corootEntries]

theorem fieldPairing_steinberg (x y : Eˣ) (hxy : (x : E) + (y : E) = 1) :
    D.fieldPairing E x y = 1 := by
  let σ := D.restrictedCocycle E
  let τ := σ.pullback toGL
  have hn : (D.exponent : E) ≠ 0 := by
    simpa using (show algebraMap F E (D.exponent : F) ≠ 0 from
      (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.invertible)
  let f := typeASteinbergCoverHom D.exponent (projection_surjective τ) hn
    τ.ker_projection_le_center (τ.ker_projection_pow D.exponent D.kills)
  have hf : (projection τ).comp f = typeASteinbergProjection 2 E :=
    typeASteinbergCoverHom_projection _ _ _ _ _
  let α : TypeARoot 3 := TypeARoot.simple 0
  have h := typeASteinberg_map_defect_eq_rootCoroot D.exponent (projection_surjective τ) hn
    τ.ker_projection_le_center (τ.ker_projection_pow D.exponent D.kills) f hf α x y
  have hr := pullback_rootCorootPowerDefect_of_commutator hn D.kills σ (D.fieldPairing E)
    (by decide : (0 : Fin 3) ≠ 1) (fun v => sectionMap σ (firstTorusLine 2 v))
    (fun z => sectionMap σ (diagonalUnits (corootEntries z))) (fun _ => rfl) (fun _ => rfl)
    D.lifted_commutator α.property x y
  apply inl_injective τ
  rw [← hr, ← h, typeASteinbergDefect_val_eq_d, TypeAKernel.d_steinberg x y hxy, map_one, map_one]

/-- The symbol on a finite extension obtained by restriction of scalars. -/
def fieldSymbol (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] : SteinbergSymbol E A where
  toFun x y := D.fieldPairing E x y
  map_mul_left' x y z := by rw [map_mul]; rfl
  map_mul_right' x y z := map_mul _ _ _
  steinberg' := D.fieldPairing_steinberg

end Langlands.KazhdanPatterson.KPCommutatorData
