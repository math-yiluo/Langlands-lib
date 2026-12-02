import Langlands.AbelianScheme.PolarizedFiniteLevel.Data
import Langlands.AlgebraicGeometry.Picard.FiniteWeilFunctorialityProof
import Langlands.AlgebraicGeometry.Picard.AlgClosedFieldPoincareTangentSectionsProof
import Langlands.AlgebraicGeometry.Modules.PullbackTransport

/-! # The two multiplication pullbacks of a Poincaré family -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (P : PolarizedFiniteLevel.Prerequisites.{u}) (D : PolarizedFiniteLevel.DualWitness A)
  (lam : A ⟶ D.dual P)

set_option quotPrecheck false

local notation "V" => (relativeSpace A.X.hom).obj A.X
local notation "F" => dualPointFamily A D.hasDual (groupHom lam).hom.hom
local notation "L" => (F).obj.carrier
local notation "m" n:arg => multiplication A n

/-- The pullbacks of the Poincaré family of a homomorphism to the dual along the
two multiplication maps on `A × A` have isomorphic underlying modules. -/
theorem nonempty_poincareMultiplicationIso (n : ℤ) :
    Nonempty ((Scheme.Modules.pullback ((homFamilySpaceMap (m n)).app A.X)).obj L ≅
      (Scheme.Modules.pullback ((relativeSpace A.X.hom).map (groupHom (m n)).hom.hom)).obj L) := by
  let p : A.X ⟶ dualScheme A D.hasDual := (groupHom lam).hom.hom
  let d := dualSchemeMap homPicardZeroPullback (m n) D.hasDual D.hasDual
  have hnatural : p ≫ d = (groupHom (m n)).hom.hom ≫ p := by
    have h := GroupScheme.multiplication_naturality (groupHom lam) n
    have hdual := relativeDualGroupSchemeMap_multiplication_groupHom P.preservation
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      D.hasDual D.inverseBundle D.evaluation n
    have hA : groupHom (m n) = GroupScheme.multiplication A.toGrp n :=
      groupHom_multiplication A n
    change Langlands.CommGroupScheme.groupHom (dualCommGroupSchemeMapFromEvaluation
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability D.hasDual D.hasDual D.inverseBundle D.evaluation D.inverseBundle D.evaluation
      (m n)) = GroupScheme.multiplication (D.dual P).toGrp n at hdual
    rw [← hA, ← hdual] at h
    exact (congrArg (fun f : A.toGrp ⟶ (D.dual P).toGrp ↦ f.hom.hom) h).symm
  obtain ⟨i⟩ := dualPointFamily_dualSchemeMap_nonempty P.stability D.hasDual D.hasDual (m n) p
  let j := dualPointFamilyPullbackIso A D.hasDual (groupHom (m n)).hom.hom p
  let k := i.symm ≪≫ eqToIso (congrArg (dualPointFamily A D.hasDual) hnatural) ≪≫ j.symm
  exact ⟨(LineBundle.forget _).mapIso ((RigidifiedLineBundle.forget _).mapIso k)⟩

/-- Primal unit rigidification of the family of a homomorphism to the dual. -/
def poincareHomPrimalUnitIso :
    (Scheme.Modules.pullback
      ((relativeSection A.X.hom (unitSection A) (unitSection_comp A)).app A.X)).obj L ≅
      structureModule A.X.left :=
  (F).obj.rigidification.symm

omit [QuasiSeparatedSpace S] in
/-- The family restricted to the parameter unit is trivial on the other factor. -/
theorem nonempty_poincareHomParameterUnitIso :
    let e : A.X.left ⟶ V :=
      pullback.lift (A.X.hom ≫ unitSection A) (𝟙 A.X.left) (by simp)
    Nonempty ((Scheme.Modules.pullback e).obj L ≅ structureModule A.X.left) := by
  dsimp only
  let T := Over.mk (𝟙 S)
  let e : T ⟶ A.X := 1
  let r : A.X.left ⟶ (relativeSpace A.X.hom).obj T :=
    pullback.lift A.X.hom (𝟙 A.X.left) (by simp [T])
  let v := (relativeSpace A.X.hom).map e
  have huv : r ≫ v =
      pullback.lift (A.X.hom ≫ unitSection A) (𝟙 A.X.left) (by simp) := by
    apply pullback.hom_ext
    · rw [Category.assoc, relativeSpace_map_fst, pullback.lift_fst, pullback.lift_fst_assoc]
      rfl
    · simp [v, r, T]
  have he : e ≫ (groupHom lam).hom.hom = dualOrigin A D.hasDual := by
    rw [show e ≫ (groupHom lam).hom.hom = 1 from MonObj.one_comp _]
    rfl
  obtain ⟨tr⟩ := nonempty_dualPointFamily_origin_iso A D.hasDual
  let d := dualPointFamilyPullbackIso A D.hasDual e (groupHom lam).hom.hom
  let i := d ≪≫ eqToIso (congrArg (dualPointFamily A D.hasDual) he)
  let j := (RigidifiedLineBundle.forget _).mapIso i ≪≫ tr
  exact ⟨(compIso r v _ huv L).symm ≪≫
    (Scheme.Modules.pullback r).mapIso ((LineBundle.forget _).mapIso j) ≪≫ pullbackUnitIso r⟩

end Langlands.AbelianScheme
