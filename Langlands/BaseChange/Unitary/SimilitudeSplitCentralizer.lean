import Langlands.BaseChange.Unitary.SimilitudeSplitNormSection
import Langlands.BaseChange.Unitary.SimilitudeTwistedGramNorm

/-! # A section of the multiplier in a split quadratic centralizer -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k K P B F R S : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P] [FiniteDimensional K P]
  [Ring B] [Algebra k B] [Field F] [Algebra k F]
  [CommRing R] [Algebra k R] [Algebra F R] [IsScalarTower k F R]
  [CommRing S] [Algebra k S] [Algebra F S] [IsScalarTower k F S]
  {s : AlgebraInvolution k B} {g : s.similitudes}
  (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g)
  (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
  (j : P →ₐ[K] FixedAlgebra k K F)

private def centralizerSection : Rˣ →* (CentralizerAlgebra k K P R)ˣ :=
  (splitNormSection ((fixedMap K (IsScalarTower.toAlgHom k F R)).comp j)).comp scalarUnits

omit [Algebra k P] [IsScalarTower k K P] [FiniteDimensional K P] in
private theorem centralizerSection_map (f : R →ₐ[F] S) (x : Rˣ) :
    Units.map (centralizerMap K P (f.restrictScalars k)).toMonoidHom (centralizerSection j x) =
      centralizerSection j (Units.map f.toMonoidHom x) := by
  let a := IsScalarTower.toAlgHom k F R
  let b := f.restrictScalars k
  have h : b.comp a = IsScalarTower.toAlgHom k F S := AlgHom.ext fun z => f.commutes z
  have h' : (fixedMap K b).comp ((fixedMap K a).comp j) =
      (fixedMap K (IsScalarTower.toAlgHom k F S)).comp j := by
    rw [← AlgHom.comp_assoc, ← fixedMap_comp, h]
  refine (splitNormSection_map ((fixedMap K a).comp j) (fixedMap K b) (scalarUnits x)).trans ?_
  rw [h']
  rfl

/-- The centralizer unit with split coordinates `(x,1)` and multiplier `x`. -/
def splitMultiplierSection : Rˣ →* (s.baseChange R).similitudes :=
  ((gramCentralizerMap e |>.comp (centralizerSection j)).prod (MonoidHom.id Rˣ)).codRestrict
    _ fun x => by
      apply ((s.baseChange R).mem_similitudes_iff_units _).mpr
      have H := gramCentralizerUnits_gram e hn (centralizerSection j x)
      rw [gramCentralizerUnits_val, centralizerSection, MonoidHom.comp_apply,
        tensorNormUnits_splitNormSection, gramFixedUnits_scalar] at H
      exact H

include hn

theorem splitMultiplierSection_commute (x : Rˣ) :
    Commute (splitMultiplierSection e hn j x) (s.diagonalPoints R g) := by
  apply Subtype.ext
  apply Prod.ext
  · have H := (gramCentralizerUnits e (centralizerSection j x)).property
    rw [Subgroup.mem_centralizer_singleton_iff, gramCentralizerUnits_val] at H
    exact H
  · exact mul_comm _ _

theorem splitMultiplierSection_map (f : R →ₐ[F] S) (x : Rˣ) :
    s.pointsMap (f.restrictScalars k) (splitMultiplierSection e hn j x) =
      splitMultiplierSection e hn j (Units.map f.toMonoidHom x) := by
  apply Subtype.ext
  apply Prod.ext
  · have H := gramCentralizerMap_naturality e (f.restrictScalars k) (centralizerSection j x)
    rw [centralizerSection_map] at H
    exact H.symm
  · rfl

end Langlands.BaseChange.Unitary.SimilitudeTorus
