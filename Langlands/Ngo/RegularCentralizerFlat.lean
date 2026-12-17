import Langlands.Ngo.RegularCentralizer
import Langlands.Ngo.RegularOrbitProof
import Langlands.GroupScheme.SectionOrbitStabilizerProof
import Langlands.GroupScheme.SectionStabilizerExtensionProof
import Langlands.GroupScheme.Lie.AffineCoordinates
import Langlands.GroupScheme.Lie.VectorSchemeProof

/-! # The regular centralizer is affine, smooth and flat over the invariant quotient -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme

universe u

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

/-- The pullback of the stabilizer of the adjoint action along any section is
affine over the parameter scheme. -/
instance isAffineHom_regularCentralizer (b : SchemeAction G (Lie.vectorScheme G))
    {C : Over (Spec (CommRingCat.of k))} (ε : C ⟶ Lie.vectorScheme G) :
    IsAffineHom (regularCentralizer b ε).X.hom := by
  have : IsAffineHom (Lie.vectorScheme G).hom := (Lie.vectorPoints_spec G).1
  have := ActionStabilizer.isAffineHom_stabilizerGroup b
  exact isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _)
    inferInstance

/-- The regular centralizer is smooth over the invariant quotient. -/
theorem smooth_regularCentralizer (p : SplitPinning G) (hc : GoodCharacteristic k p.base)
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum) (hχ : IsCharacteristicMap p χ)
    (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G) (hε : IsKostantSection p χ ε) :
    Smooth (regularCentralizer b ε).X.hom :=
  ActionStabilizer.smooth_sectionStabilizer b χ ε (hχ.adjoint_hom b hb) hε.1
    (regularOrbit k G p hc b hb χ hχ ε hε).2.smooth

/-- The regular centralizer is flat over the invariant quotient. -/
theorem flat_regularCentralizer (p : SplitPinning G) (hc : GoodCharacteristic k p.base)
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum) (hχ : IsCharacteristicMap p χ)
    (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G) (hε : IsKostantSection p χ ε) :
    Flat (regularCentralizer b ε).X.hom := by
  have := smooth_regularCentralizer p hc b hb χ hχ ε hε
  infer_instance

/-- The coordinate algebra of the regular centralizer is flat over the invariants. -/
theorem flat_coordinateAlgebra_regularCentralizer (p : SplitPinning G)
    (hc : GoodCharacteristic k p.base)
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum) (hχ : IsCharacteristicMap p χ)
    (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G) (hε : IsKostantSection p χ ε) :
    Module.Flat (toralInvariants k p.rootDatum)
      (Lie.coordinateAlgebra (R := CommRingCat.of (toralInvariants k p.rootDatum))
        (regularCentralizer b ε)) := by
  have hJ := flat_regularCentralizer p hc b hb χ hχ ε hε
  set J := regularCentralizer b ε
  have h := (Lie.coordinateIso (R := CommRingCat.of (toralInvariants k p.rootDatum)) J).hom.w
  have hf : Flat ((algSpec (CommRingCat.of (toralInvariants k p.rootDatum))).obj
      (op (Lie.coordinateAlgebra (R := CommRingCat.of (toralInvariants k p.rootDatum)) J))).hom := by
    rw [← h]
    infer_instance
  rw [algSpec_obj_hom, Flat.SpecMap_iff] at hf
  exact (RingHom.flat_algebraMap_iff).mp hf

end Langlands.Ngo
