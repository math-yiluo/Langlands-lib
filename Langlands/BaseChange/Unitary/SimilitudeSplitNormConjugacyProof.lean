import Langlands.BaseChange.Unitary.SimilitudeSplitNormConjugacy
import Langlands.BaseChange.Unitary.SimilitudeAdelicNormFibreCountProof
import Langlands.BaseChange.Unitary.SimilitudeGramNormConjugator
import Langlands.BaseChange.Unitary.SimilitudeTwistedAdelicWitness

/-! # Conjugating stable norms over a splitting field -/
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple Langlands.Global Langlands.Shimura
open Langlands.GroupScheme Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxRecDepth 4000

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "E[" R "]" => upperGramPoints D.basis s L R
local notation "g₀[" g "]" =>
  (s).basePointsEquiv.symm (affinePointsEquiv D.basis s (CommAlgCat.of k k) g)

private theorem upperGramPoints_diagonal (F : Type) [Field F] [Algebra k F]
    (g : RationalGroupPoints k G) :
    E[F] ((G).affinePointsTarget j (CommAlgCat.of k F)
      ((G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k F)) g)) =
      (s).diagonalPoints (L ⊗[k] F) g₀[g] := by
  let f := CommAlgCat.ofHom (Algebra.ofId k F)
  refine (upperGramPoints_unit D.basis s L (R := F) ((G).affinePointMap f g)).trans ?_
  refine (congrArg ((s).pointsMap (cyclicInclusion k L F)) ?_).trans
    ((s).pointsMap_diagonalPoints (cyclicInclusion k L F) g₀[g])
  refine (affinePointsEquiv_naturality D.basis s f g).trans ?_
  have hg := (s).basePointsEquiv.apply_symm_apply (affinePointsEquiv D.basis s (CommAlgCat.of k k) g)
  exact (congrArg ((s).pointsMap f.hom) hg.symm).trans ((s).pointsMap_diagonalPoints f.hom g₀[g])

omit [IsTotallyReal k] [NumberField M] [IsTotallyComplex M] in
private theorem splitTensorNormSurjective {K P R : Type} [Field K] [Field P]
    [Algebra k K] [Algebra k P] [Algebra M P] [Algebra K P]
    [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsPushout k M K P]
    [FiniteDimensional K P] [CommRing R] [Algebra k R] (e : M →ₐ[k] R) :
    Function.Surjective (Langlands.Algebra.tensorNormUnits K P (FixedAlgebra k K R)) := by
  let : FiniteDimensional k M :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
  let f : M →ₐ[k] FixedAlgebra k K R := Algebra.TensorProduct.includeRight.comp e
  let : Algebra M (FixedAlgebra k K R) := f.toRingHom.toAlgebra
  let : IsScalarTower k M (FixedAlgebra k K R) := IsScalarTower.of_algHom f
  exact Langlands.Algebra.pushoutTensorNormSurjective k K M P M
    (FixedAlgebra k K R) (Normal.splits inferInstance) ⟨AlgHom.id _ _⟩

/-- The centralizer norm corrects the conjugator of the underlying units. -/
theorem similitudeSplitNormConjugacy : SimilitudeSplitNormConjugacy D := by
  rintro F _ _ ⟨e⟩ g hg
  dsimp only
  intro y hy
  let : CharZero F := Algebra.charZero_of_charZero k F
  obtain ⟨K, P, _, _, _, _, _, _, _, _, _, _, _, _, _, hpush, ⟨C⟩⟩ :=
    similitudeRegularCentralizerFieldsExistence D g hg
  have hd := upperGramPoints_diagonal D F g
  let T := (H).affinePointsTarget (τ).asIso.hom (CommAlgCat.of k F)
  let S := (s).pointsMap (coefficientConjugate k L F D.generator)
  have hn : E[F] (similitudeOrderedNorm T l y) = similitudeOrderedNorm S l (E[F] y) := by
    apply similitudeOrderedNorm_map (E[F]).toMonoidHom
    intro z
    exact upperGramPoints_twist D.basis s L D.generator z
  unfold IsSimilitudeStableNorm at hy
  have he := upperGramPoints_of_stablyConjugate D.basis s L (F := F) (IsTwistedConjugate.symm hy)
  dsimp only [T] at hn
  rw [hd, hn] at he
  obtain ⟨u, hu⟩ := isConj_iff.mp he.2
  obtain ⟨w⟩ := exists_twistedGramWitness (R := F) (K := K) (y := E[F] y) C.centralizer
    C.involutionNorm D.cyclic u⁻¹ (by rw [inv_inv]; exact hu) he.1.symm
  obtain ⟨c, hc⟩ := w.exists_normConjugator C.involutionNorm
    (splitTensorNormSurjective (K := K) (P := P) e)
  refine ⟨(E[F]).symm c, (E[F]).injective ?_⟩
  rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, hd, hn]
  exact hc

end Langlands.BaseChange.Unitary
