import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.Global.AdelicGaloisTwistMap
import Langlands.GroupScheme.AffinePointBaseChangeSmooth
import Langlands.GroupScheme.MultiplicativePointTopology

/-! # Scalar ideles and open tensor levels -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 600000

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Langlands.TraceFormula
open AdelicGaloisUnit

variable {k : Type} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))}

local notation "R" => CommRingCat.of k
local notation "T" => CommGroupScheme.toGrp (Gm (Spec R))

/-- The coefficient point of a scalar morphism evaluated at an actual unit. -/
def similitudeScalarCoefficientPoint (i : T ⟶ G) (A : CommAlgCat R) : Aˣ →* G.affinePoints A :=
  (GroupScheme.affinePointsTarget T i A).comp (Gm.affineUnitsEquiv R A).symm.toMonoidHom

/-- Transporting a scalar coefficient point acts on its scalar by the same coefficient map. -/
theorem similitudeScalarCoefficientPoint_naturality (i : T ⟶ G) {A C : CommAlgCat R}
    (f : A ⟶ C) (x : Aˣ) :
    G.affinePointMap f (similitudeScalarCoefficientPoint i A x) =
      similitudeScalarCoefficientPoint i C (Units.map f.hom.toRingHom.toMonoidHom x) := by
  have h := (Gm.affineUnitsEquiv R C).eq_symm_apply.mpr
    (Gm.affineUnitsEquiv_naturality R f ((Gm.affineUnitsEquiv R A).symm x) |>.trans
      (congrArg (Units.map f.hom.toRingHom.toMonoidHom) ((Gm.affineUnitsEquiv R A).apply_symm_apply x)))
  change G.affinePointMap f (GroupScheme.affinePointsTarget T i A ((Gm.affineUnitsEquiv R A).symm x)) =
    GroupScheme.affinePointsTarget T i C _
  rw [← MonoidHom.comp_apply, GroupScheme.affinePointsTarget_naturality T, MonoidHom.comp_apply, h]
  rfl

variable [NumberField k]

private local instance adelicCoefficientTopology (E : Type) [Field E] [NumberField E]
    [Algebra k (Adeles E)] : TopologicalSpace (CommAlgCat.of k (Adeles E)) :=
  inferInstanceAs (TopologicalSpace (Adeles E))

private local instance adelicCoefficientPointTopology (E : Type) [Field E] [NumberField E]
    [Algebra k (Adeles E)] (J : GroupScheme (Spec R)) :
    TopologicalSpace (J.affinePoints (CommAlgCat.of k (Adeles E))) :=
  J.affinePointsTopologicalSpace (CommAlgCat.of k (Adeles E))

private def scalarIdelesInCoefficients (E : Type) [Field E] [NumberField E] [Algebra k (Adeles E)]
    (i : T ⟶ G) : Ideles E →ₜ* G.affinePoints (CommAlgCat.of k (Adeles E)) := by
  let : LocallyCompactSpace (Adeles E) := adeles_locallyCompactSpace E
  let : T2Space (Adeles E) := adeles_t2Space E
  let : SecondCountableTopology (Adeles E) := adeles_secondCountableTopology E
  let : LocallyCompactSpace (Ideles E) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  let A := CommAlgCat.of k (Adeles E)
  let : TopologicalSpace A := inferInstanceAs (TopologicalSpace (Adeles E))
  let : LocallyCompactSpace A := inferInstanceAs (LocallyCompactSpace (Adeles E))
  let : T2Space A := inferInstanceAs (T2Space (Adeles E))
  let : SecondCountableTopology A := inferInstanceAs (SecondCountableTopology (Adeles E))
  let : IsTopologicalRing A := inferInstanceAs (IsTopologicalRing (Adeles E))
  let T' : GroupScheme (Spec R) := T
  let : IsAffine T'.X.left := by
    have : IsAffine (Gm.relativeLaurent R).left := by
      dsimp [Gm.relativeLaurent]
      infer_instance
    exact IsAffine.of_isIso (Gm.relativeLaurentIso R).hom.left
  let : IsTopologicalGroup (T'.affinePoints A) := T'.affinePointsIsTopologicalGroup A
  let : LocallyCompactSpace (T'.affinePoints A) := T'.affinePointsLocallyCompactSpace A
  let : SecondCountableTopology (T'.affinePoints A) := T'.affinePointsSecondCountableTopology A
  let e : T'.affinePoints A ≃* Ideles E := Gm.affineUnitsEquiv R A
  have he : Continuous e := Gm.continuous_affineUnitsEquiv R A
  exact ⟨similitudeScalarCoefficientPoint i A,
    (GroupScheme.continuous_affinePointsTarget T A i).comp
      (e.toEquiv.continuous_symm_iff.mpr (e.toMonoidHom.isOpenMap_of_sigmaCompact e.surjective he))⟩

/-- The actual adelic scalar map of a scalar morphism over the base field. -/
def similitudeBaseScalarIdeles (i : T ⟶ G) : Ideles k →ₜ* AdelicGroupPoints k G :=
  scalarIdelesInCoefficients k i

@[simp] theorem similitudeBaseScalarIdeles_diagonalUnits (i : T ⟶ G) (x : kˣ) :
    similitudeBaseScalarIdeles i (diagonalUnits k x) =
      rational k G (similitudeScalarCoefficientPoint i (CommAlgCat.of k k) x) := by
  exact (similitudeScalarCoefficientPoint_naturality i
    (CommAlgCat.ofHom (Algebra.ofId k (Adeles k))) x).symm

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (L : Type) [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]

local notation "G'" => AffineWeil.unitBaseChange k L G
local notation "W" => AffineWeil.groupScheme k L G'

section MixedCoefficients

private local instance mixedAdelicAlgebra : Algebra k (Adeles L) :=
  ((algebraMap L (Adeles L)).comp (algebraMap k L)).toAlgebra

private local instance mixedAdelicScalarTower : IsScalarTower k L (Adeles L) :=
  IsScalarTower.of_algebraMap_eq' rfl

local notation "pA" => affinePointsBaseChangeContinuousMulEquiv k L (Adeles L) G

/-- Scalar ideles of the extension in the adelic Weil restriction of the base change. -/
def similitudeRestrictedScalarIdeles (i : T ⟶ G) : Ideles L →ₜ* AdelicGroupPoints k W :=
  (ContinuousMonoidHom.toContinuousMonoidHom (weilAdelicEquiv k L G).symm).comp
    ((ContinuousMonoidHom.toContinuousMonoidHom pA).comp (scalarIdelesInCoefficients L i))

/-- The principal upper scalar is the rational image of the same coefficient point. -/
theorem similitudeRestrictedScalarIdeles_diagonalUnits_eq_rational (i : T ⟶ G) (x : Lˣ) :
    similitudeRestrictedScalarIdeles L i (diagonalUnits L x) =
      rational k W ((AdelicWeilRestriction.rationalPointsEquiv k L G').symm
        (affinePointsBaseChangeMulEquiv k L L G
          (similitudeScalarCoefficientPoint i (CommAlgCat.of k L) x))) := by
  let q := affinePointsBaseChangeMulEquiv k L L G
    (similitudeScalarCoefficientPoint i (CommAlgCat.of k L) x)
  let r := (AdelicWeilRestriction.rationalPointsEquiv k L G').symm q
  symm
  apply (weilAdelicEquiv k L G).injective
  change weilAdelicEquiv k L G (rational k W r) =
    weilAdelicEquiv k L G ((weilAdelicEquiv k L G).symm
      (pA (similitudeScalarCoefficientPoint i (CommAlgCat.of k (Adeles L)) (diagonalUnits L x))))
  rw [ContinuousMulEquiv.apply_symm_apply]
  change AdelicWeilRestriction.adelicPointsEquiv k L G' (rational k W r) = _
  rw [AdelicWeilRestriction.adelicPointsEquiv_rational]
  refine (congrArg (rational L G') ((AdelicWeilRestriction.rationalPointsEquiv k L G').apply_symm_apply q)).trans ?_
  change ((GroupScheme.baseChange (Spec.algebraMap k L)).obj G).affinePointMap
      (CommAlgCat.ofHom (Algebra.ofId L (Adeles L))) q =
    affinePointsBaseChangeMulEquiv k L (Adeles L) G
      (similitudeScalarCoefficientPoint i (CommAlgCat.of k (Adeles L)) (diagonalUnits L x))
  dsimp only [q]
  rw [affinePointsBaseChangeMulEquiv_naturality, similitudeScalarCoefficientPoint_naturality]
  rfl

end MixedCoefficients

/-- The upper scalar map sends principal units to actual rational points. -/
theorem similitudeRestrictedScalarIdeles_diagonalUnits (i : T ⟶ G) (x : Lˣ) :
    similitudeRestrictedScalarIdeles L i (diagonalUnits L x) ∈ rationalSubgroup k W :=
  ⟨_, (similitudeRestrictedScalarIdeles_diagonalUnits_eq_rational L i x).symm⟩

/-- In the adelic tensor description the scalar of a principal upper
idele is inserted in the left tensor factor. -/
theorem similitudeRestrictedScalarIdeles_diagonalUnits_tensor (i : T ⟶ G) (x : Lˣ) :
    AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k (Adeles k))
        (similitudeRestrictedScalarIdeles L i (diagonalUnits L x)) =
      similitudeScalarCoefficientPoint i (CommAlgCat.of k (L ⊗[k] Adeles k))
        (Units.map ((Algebra.TensorProduct.includeLeft (S := L) :
          L →ₐ[L] L ⊗[k] Adeles k).restrictScalars k).toMonoidHom x) := by
  let s := similitudeScalarCoefficientPoint i (CommAlgCat.of k L) x
  let q := (GaloisPointComparison.baseChangeCoeffEquiv k L G).symm s
  have hq : GaloisPointComparison.baseChangeCoeffEquiv k L G q = s :=
    (GaloisPointComparison.baseChangeCoeffEquiv k L G).apply_symm_apply s
  have ht : _ = tensorLeft k L G s :=
    (similitudeScalarCoefficientPoint_naturality i (CommAlgCat.ofHom
      ((Algebra.TensorProduct.includeLeft (S := L) : L →ₐ[L] L ⊗[k] Adeles k).restrictScalars k)) x).symm
  refine (show _ = tensorLeft k L G s from ?_).trans ht.symm
  apply (tensorAdelicEquiv k L G).injective
  rw [← weilAdelicEquiv_eq, similitudeRestrictedScalarIdeles_diagonalUnits_eq_rational]
  change AdelicWeilRestriction.adelicPointsEquiv k L G' (rational k W _) =
    tensorAdelicEquiv k L G (tensorLeft k L G s)
  rw [AdelicWeilRestriction.adelicPointsEquiv_rational]
  have hleft := tensorAdelicEquiv_tensorLeft k L G q
  rw [hq] at hleft
  rw [hleft]
  apply congrArg (rational L G')
  calc
    _ = affinePointsBaseChangeMulEquiv k L L G s :=
      (AdelicWeilRestriction.rationalPointsEquiv k L G').apply_symm_apply _
    _ = GaloisPointComparison.rationalCoeffEquiv L G' q := by
      rw [← hq, affinePointsBaseChangeMulEquiv_baseChangeCoeffEquiv]

variable {S : Finset (Langlands.Global.FinitePlace k)}

/-- The open subgroup imposing every local condition of a tensor level. -/
def SimilitudeTensorLevel.finiteOpenSubgroup (U : SimilitudeTensorLevel k G S) :
    OpenSubgroup (FiniteAdelicGroupPoints k G) where
  toSubgroup := finiteTensorTail k G ∅ (fun v => (U.level v).toSubgroup)
  isOpen' := by
    change IsOpen {x | ∀ v, v ∉ (∅ : Finset (Langlands.Global.FinitePlace k)) →
      finiteTensorProjection k G v x ∈ U.level v}
    simpa only [Finset.notMem_empty, not_false_eq_true, true_implies] using U.openProduct

@[simp] theorem SimilitudeTensorLevel.mem_finiteOpenSubgroup (U : SimilitudeTensorLevel k G S)
    (x : FiniteAdelicGroupPoints k G) :
    x ∈ U.finiteOpenSubgroup ↔ ∀ v, finiteTensorProjection k G v x ∈ U.level v := by
  change (∀ v, v ∉ (∅ : Finset (Langlands.Global.FinitePlace k)) →
    finiteTensorProjection k G v x ∈ U.level v) ↔ _
  simp only [Finset.notMem_empty, not_false_eq_true, true_implies]

end Langlands.BaseChange.Unitary
