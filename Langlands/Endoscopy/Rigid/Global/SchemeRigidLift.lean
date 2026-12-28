import Langlands.Endoscopy.Rigid.Global.RigidLift
import Langlands.Endoscopy.Rigid.Global.SchemeLocalization
import Langlands.Endoscopy.Rigid.Global.LocalizationIndependenceProof
import Langlands.Endoscopy.Rigid.QuotientMapSurjective

/-! # Lifting on geometric points and localization of the prescribed cocycle

Kaletha, *Global rigid inner forms*, Lemma 3.6.1 and §4.3. The quotient
cocycle is fixed before choosing the single global lift.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  (E : PExtension ιF) {Z G Q : GroupScheme (Spec (CommRingCat.of F))}
  (i : Z ⟶ G) (q : G ⟶ Q)

local notation "K" => AlgebraicClosure F
local notation "A" => CommAlgCat.of F (AlgebraicClosure F)
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- A global rigid lift with equality to the given quotient cocycle on every element. -/
abbrev SchemeRigidLift (c : Cocycle Γ (Q.affinePoints A)) :=
  {z : RigidCocycle E (G.affinePoints A) (pointSubgroup K i) //
    ∀ e, G.affinePointsTarget q A (z.val.val e) = c.val (E.proj e)}

/-- The finite-coefficient transgression assertion supplies lifts through a
finite central quotient, with no change of the specified representative. -/
theorem nonempty_schemeRigidLift [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [Mono i.hom.hom] (hi : IsCentral i) (hf : IsFinite Z.X.hom)
    (hs : Function.Surjective (G.affinePointsTarget q A))
    (hk : ∀ g, G.affinePointsTarget q A g = 1 ↔ g ∈ pointSubgroup K i)
    (ht : ThetaSurjectivityStatement.{u,u}) {B : Tower F} (hB : B.Admissible ιF)
    (hE : E.toClass.FiniteCondition) (c : Cocycle Γ (Q.affinePoints A))
    (hc : IsLocallyConstant c.val) : Nonempty (SchemeRigidLift E i q c) := by
  have hinj : Function.Injective (Z.affinePointsTarget i A) := QuotientMap.affinePointsTarget_injective i
  let : CommGroup (Z.affinePoints A) :=
    { (inferInstance : Group (Z.affinePoints A)) with
      mul_comm := fun x y => by
        apply hinj
        rw [map_mul, map_mul]
        exact Subgroup.mem_center_iff.mp (pointSubgroup_le_center hi
          (show Z.affinePointsTarget i A y ∈ pointSubgroup K i from ⟨y, rfl⟩)) _ }
  have : Finite (Z.affinePoints A) :=
    Langlands.AlgebraicGeometry.PointTopology.finite_ringPoint_of_isFinite F Z.X K
  let D : CentralQuotient Γ (Z.affinePoints A) (G.affinePoints A) (Q.affinePoints A) :=
    { incl := Z.affinePointsTarget i A
      proj := G.affinePointsTarget q A
      injective := hinj
      surjective := hs
      exact := Subgroup.ext fun g => (hk g).symm
      central := pointSubgroup_le_center hi
      incl_smul := affinePointsTarget_smul i
      proj_smul := affinePointsTarget_smul q
      smooth := QuotientMap.smul_isLocallyConstant G }
  exact D.nonempty_rigidLift E ht hB hE c hc

variable {E i q} {c : Cocycle Gal(AlgebraicClosure F/F)
  (Q.affinePoints (CommAlgCat.of F (AlgebraicClosure F)))} {v : Place F}
  {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
  (z : SchemeRigidLift E i q c) (L : LocalizingMap v E W)

namespace SchemeRigidLift

/-- Localization of the chosen rigid lift itself. -/
def atPlace := localizeCocycle L (schemeCoefficientMap ιF v i) z.val

theorem atPlace_project (w : W.carrier) :
    (baseChanged F (Completion v) G).affinePointsTarget (atCompletion v q)
        (CommAlgCat.of (Completion v) (AlgebraicClosure (Completion v))) ((z.atPlace L).val.val w) =
      localizePoint ιF v Q (c.val (decomp ιF v (W.proj w))) := by
  exact (localizePoint_target ιF v q (z.val.val.val (L.map w))).symm.trans
    (congrArg (localizePoint ιF v Q) ((z.property (L.map w)).trans (congrArg c.val (L.proj_map w))))

theorem atPlace_modCenter (hv : LocalBandH1Vanishes ιF v) (L' : LocalizingMap v E W) :
    Quotient.mk (centralSetoid W (pointSubgroup (AlgebraicClosure (Completion v))
      (atCompletion v i))) (z.atPlace L) = Quotient.mk _ (z.atPlace L') :=
  localizationModCenter_congr (schemeCoefficientMap ιF v i)
    (bandConjugate_of_localBandH1Vanishes hv L L') z.val

end SchemeRigidLift

end Langlands.Endoscopy.Rigid.Global
