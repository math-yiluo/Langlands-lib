import Langlands.Global.UnitarySplitLocalization
import Langlands.Global.UnitaryLocalPresentations
import Langlands.GroupScheme.GeneralLinearSmoothProof

/-!
# Standard finite levels for the global signed unitary scheme

The basis used in the restriction of scalars need not be integral.
Distinguish the lattice in those coordinates from the standard lattice
over the local quadratic algebra.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Matrix CategoryTheory.MonObj NumberField Langlands.PadicField.CanonicalLocalField

set_option autoImplicit false

namespace Langlands.Global.UnitaryMatrixModel

open _root_.Langlands.GroupScheme _root_.Langlands.Endoscopy
open _root_.Langlands.Global.AdelicFunctoriality

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  (β : Module.Basis (Fin 2) K L) (σ : L ≃ₐ[K] L) (d : ℕ)

instance locallyOfFiniteType_groupScheme : LocallyOfFiniteType (groupScheme β σ d).X.hom := by
  have : Smooth (GeneralLinear.groupScheme (Coord d) (CommRingCat.of K)).X.hom :=
    GeneralLinear.smoothStatement _ _
  have := Corepresented.isClosedImmersion_cutHom
    (HermitianIsometry.isCutOutBy (R := CommRingCat.of K) (gram β σ d) (basisScalars β d))
  rw [← Over.w (HermitianIsometry.inclusion (R := CommRingCat.of K)
    (gram β σ d) (basisScalars β d)).hom.hom]
  infer_instance

variable [NumberField K]

/-- The matrix in the coordinates of the chosen global basis. -/
def placeMatrixHom (v : FinitePlace K) :
    PlaceGroupPoints K (groupScheme β σ d) (.inr v) →* GL (Coord d) (placeCompletion K (.inr v)) :=
  (HermitianIsometry.subgroup (R := CommRingCat.of K) (gram β σ d) (basisScalars β d)
      (placeCompletion K (.inr v))).subtype.comp
    (HermitianIsometry.affinePointsEquiv (R := CommRingCat.of K) (gram β σ d) (basisScalars β d)
      (placeCompletion K (.inr v))).toMonoidHom

/-- The stabilizer of the base-field coordinate lattice in the basis `β`. -/
def integralSubgroup (v : FinitePlace K) :
    Subgroup (PlaceGroupPoints K (groupScheme β σ d) (.inr v)) :=
  (GeneralLinearGroup.integralSubgroup (Coord d) (v.adicCompletionIntegers K).toSubring).comap
    (placeMatrixHom β σ d v)

theorem mem_integralSubgroup_iff (v : FinitePlace K)
    (g : PlaceGroupPoints K (groupScheme β σ d) (.inr v)) :
    g ∈ integralSubgroup β σ d v ↔
      (∀ i j, placeMatrixHom β σ d v g i j ∈ v.adicCompletionIntegers K) ∧
        ∀ i j, (placeMatrixHom β σ d v g)⁻¹ i j ∈ v.adicCompletionIntegers K :=
  Iff.rfl

variable [NumberField L]

/-- The standard hyperspecial level at a finite place unramified in `L`.
Test the integral lattice over the local quadratic algebra in every
presentation, with the standard GL lattice in the split case. -/
def IsStandardHyperspecial (b : SplitBC.Family) (n : ℕ) (v : FinitePlace K)
    (Kv : Subgroup (PlaceGroupPoints K (groupScheme β σ (SplitBC.size b n)) (.inr v))) : Prop :=
  (∀ w : FinitePlacesAbove L v, w.val.asIdeal.ramificationIdx (𝓞 K) = 1) ∧
  IsOpen {x | x ∈ Kv} ∧ IsCompact {x | x ∈ Kv} ∧
  ∀ (p : ℕ) [Fact p.Prime] (P : PadicField.{u} p)
    (eP : P.Carrier ≃+* placeCompletion K (.inr v)) (he : Continuous eP)
    (he' : Continuous eP.symm),
    (∀ (j : L →+* P.Carrier) (D : SplitComparison β σ (.inr v) eP j),
      Kv.comap (D.points (SplitBC.size b n)).toMulEquiv.toMonoidHom =
        GeneralLinearGroup.integralSubgroup (SplitBC.Index b n)
          (ValuativeRel.valuation P.Carrier).integer) ∧
    ∀ (Q : PadicField.{u} p) [Algebra P.Carrier Q.Carrier]
      [Algebra.IsQuadraticExtension P.Carrier Q.Carrier] [IsScalarTower (Padic p) P.Carrier Q.Carrier]
      (w : FinitePlacesAbove L v) (eQ : Q.Carrier ≃+* placeCompletion L (.inr w.val))
      (B : Module.Basis (Fin 2) P.Carrier Q.Carrier)
      (h : IsFieldAt β σ (.inr v) eP w eQ B (QuasiSplitUnitary.conjugation P Q)),
      Kv.comap (finitePointsHomeomorph (b := b) (n := n) v P Q eP he he'
        h.presentation).toMulEquiv.toMonoidHom = QuasiSplitUnitary.integralModel P Q b n

end Langlands.Global.UnitaryMatrixModel
