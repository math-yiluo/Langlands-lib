import Langlands.Endoscopy.Rigid.Global.TwistCompletion
import Langlands.Endoscopy.Rigid.Global.SchemePush
import Langlands.Endoscopy.Rigid.Global.CanonicalGerbe
import Langlands.Endoscopy.Rigid.Global.LocalVanishingProof
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # Coherent local twists from a global quotient cocycle

Kaletha, *Global rigid inner forms*, §4.3. The local cocycles all come from
one global lift. Localizing maps may be varied independently at each place.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {Z C D G H Q : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "A" => CommAlgCat.of F (AlgebraicClosure F)

/-- A geometric isomorphism and its ordinary quotient cocycle. In §4.3 `C` is
simply connected, `f` maps into the quasi-split group and `q` to its adjoint
quotient. The discrepancy must hold for every geometric preimage of `c σ`. -/
structure InnerRepresentative (f : C ⟶ G) (q : C ⟶ Q) (H : GroupScheme (Spec (CommRingCat.of F))) where
  source : IsConnectedReductive G
  target : IsConnectedReductive H
  iso : LocalGroupIso G H (pointTest F K)
  c : Cocycle Gal(AlgebraicClosure F/F) (Q.affinePoints A)
  lc : IsLocallyConstant c.val
  discrepancy : ∀ σ x, C.affinePointsTarget q A x = c.val σ →
    TwistDiscrepancy iso σ (C.affinePointsTarget f A x)

variable {f : C ⟶ G} {q : C ⟶ Q} {i : Z ⟶ C} {j : D ⟶ G} {r : Z ⟶ D}
  {E : PExtension ιF} {W : LocalExtensions F} {ψ : InnerRepresentative f q H}

/-- The choices for an entire family. Only the maps are indexed by places. -/
structure CoherentTwists (ψ : InnerRepresentative f q H) (i : Z ⟶ C)
    (E : PExtension ιF) (W : LocalExtensions F) where
  lift : SchemeRigidLift E i q ψ.c
  maps : ∀ v, LocalizingMap v E (W v)

namespace CoherentTwists

/-- Finite central lifting and the canonical class comparison supply all
choices for the family at once. -/
theorem nonempty [IsAffineHom C.X.hom] [LocallyOfFiniteType C.X.hom] [Mono i.hom.hom]
    (hi : IsCentral i) (hf : IsFinite Z.X.hom)
    (hs : Function.Surjective (C.affinePointsTarget q A))
    (hk : ∀ x, C.affinePointsTarget q A x = 1 ↔ x ∈ pointSubgroup K i)
    (ht : ThetaSurjectivityStatement.{u,u}) {B : Tower F} (hB : B.Admissible ιF)
    (hE : E.toClass.IsCanonical B) (hW : W.IsCanonical) (ψ : InnerRepresentative f q H) :
    Nonempty (CoherentTwists ψ i E W) := by
  obtain ⟨z⟩ := nonempty_schemeRigidLift E i q hi hf hs hk ht hB hE.finite ψ.c ψ.lc
  exact ⟨z, fun v => hE.localizingMap E.represents_toClass v (hW v)⟩

variable (t : CoherentTwists ψ i E W) (sq : i ≫ f = r ≫ j) (v : Place F)

/-- The rigid inner twist with target the prescribed base change of `H`. -/
def twistAt : RigidInnerTwist (W v) (baseChanged F (Completion v) G) (atCompletion v j) where
  target := baseChanged F (Completion v) H
  iso := completedIso ιF v ψ.iso
  cocycle := t.lift.pushedAtPlace sq (t.maps v)
  twist w := by
    have := ψ.source.smooth
    have := ψ.target.isAffineHom
    rw [t.lift.pushedAtPlace_apply sq (t.maps v) w]
    apply TwistDiscrepancy.completed ιF v ((W v).proj w)
    apply ψ.discrepancy
    rw [t.lift.property, (t.maps v).proj_map]

/-- Its rigid cohomology class is localization of the single global push. -/
theorem twistAt_class : (t.twistAt sq v).cohomologyClass =
    schemeLocalization j (t.maps v) (RigidH1.mk E (schemePush sq t.lift.val)) := by
  exact congrArg (Rigid.RigidH1.mk (W v)) (localize_schemePush sq (t.maps v) t.lift.val).symm

/-- Changing all localizing maps leaves each twist unchanged up to isomorphism. -/
theorem twistAt_isIsomorphic (L : ∀ v, LocalizingMap v E (W v)) :
    (t.twistAt sq v).IsIsomorphic (({ t with maps := L } : CoherentTwists ψ i E W).twistAt sq v) := by
  apply RigidInnerTwist.isIsomorphic_of_cohomologyClass_eq
    (connectedReductiveFieldExtensionStatement F (Completion v) G ψ.source)
  exact congrArg forgetCentralQuotient
    (t.lift.pushedAtPlace_modCenter sq (t.maps v) (localBandH1Vanishes v) (L v))

end CoherentTwists

end Langlands.Endoscopy.Rigid.Global
