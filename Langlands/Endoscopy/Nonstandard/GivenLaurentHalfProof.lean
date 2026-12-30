import Langlands.Endoscopy.Nonstandard.AmbientUnitSectionProof
import Langlands.Endoscopy.Nonstandard.GivenLaurentFrameProof
import Langlands.Endoscopy.Nonstandard.LaurentPinnedProof
import Langlands.Endoscopy.Nonstandard.LaurentCameralProof
import Langlands.Endoscopy.Nonstandard.FullLeviUnitSumProof
import Langlands.Endoscopy.Weighted.PairedAtTransferProof

/-! # The pinned orbital integral of a supplied Laurent family -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard RootInduction
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Lie LaurentTangent
open scoped ValuativeRel _root_.CategoryTheory.MonObj
open ToralTwist
open private Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.affine_of_model from Langlands.Endoscopy.Nonstandard.LaurentPinnedProof

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra laurentSepAlgebra
attribute [local instance] RelativeVector.affine cameral_isAffine cameral_locallyOfFiniteType

/-- Realize the stable full-row value of the given family using its own
model, chart and quotient measures. -/
theorem givenLaurentHalf : GivenLaurentHalfStatement := by
  intro D Γ _ _ σ S h hS k _ _ hk hσ π E _ _ _ e U p _ _ hp hu P q hq M W' b X C dt hdt huse
  subst S
  let F := LaurentSeries k
  let K := SeparableClosure (LaurentSeries k)
  have hp' : ¬ p ∣ Nat.card D.datum.weylGroup := fun hd => hp (dvd_mul_of_dvd_left hd _)
  obtain ⟨fr⟩ := givenLaurentFrame k σ h hσ π e U p hp' hu P q hq
  let A := U.Ci (full h)
  let Y := U.Ui (full h)
  let r := (U.A (full h)).restrict
  let f := Spec.algebraMap k ↥𝒪[F]
  have hchar : GoodCharacteristic k fr.pin.base := by
    unfold GoodCharacteristic
    rw [← coxeterBound_map fr.e, fr.based]
    exact hk
  let _ : IsAffineHom fr.B.bundle.X.hom :=
    Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.affine_of_model fr.model
  obtain ⟨I⟩ := (relativeVectorAffine.2 A.B.group).1
  obtain ⟨Z⟩ := (relativeVectorAffine.2 A.G).1
  obtain ⟨V⟩ := (relativeVectorAffine.2 fr.H).1
  obtain ⟨W⟩ := (relativeVectorBaseChange.2.1 f V).1
  obtain ⟨L⟩ := (relativeVectorAffine.2 fr.B.bundle).1
  obtain ⟨d, hd, _⟩ := relativeVectorBaseChange.1 fr.model L I
  obtain ⟨a, ha, _⟩ := chevalleyRestriction k fr.H fr.pin hchar
  let χ := characteristicMapOf fr.pin a
  have hχ : IsCharacteristicMap fr.pin χ := ⟨a, ha, rfl⟩
  obtain ⟨ε, hε, _⟩ := kostantSection k fr.H fr.pin hchar χ hχ
  let pair := ToralTwist.pinnedPairOfLift fr.pin fr.e fr.β fr.action M fr.B V W L hchar hχ hε
  let charMap := d.inv ≫ pair.pair.characteristic
  let v := Y.y (U.parameter b.val (full h))
  let x := targetMapLinear A.i F v
  let c := genericPoint A.B I Z x ≫ charMap
  have horbit : toralOrbit Set.univ X = b.val.val := by
    obtain ⟨X', hX', _⟩ := b.val.property.1
    exact (r.orbit_eq_iff.mp (C.hx.trans (r.map_rep hX').symm)).trans hX'
  have hgeom : M.space.chart q (toralPointMorphism X) ≫ M.cover =
      geometricProjection (laurentPoint k) K ≫ c := by
    refine LaurentFrame.characteristic fr M V W L I Z d hd pair x
      (C.g ≫ A.i.hom.hom) C.z.ξ ?_ X ?_
    · have he : (GeometricLie.extend K A.G x).val = targetMapLinear A.i K
          (GeometricLie.extend K A.M v).val :=
        (lieKernelHomLinear_map A.i (Algebra.ofId F K) v).symm
      rw [he, ← lieKernelHomLinear_adjoint, C.hg]
      exact congrArg Additive.ofMul (Subtype.ext (Category.assoc _ _ _))
    · intro a
      have hval := C.z.tangent (A.L.weight (r.e.symm a))
      rw [C.hz, A.L.coordinates_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply] at hval
      exact hval
  obtain ⟨hreg, section₀, hext⟩ := laurentExtension σ k π P q M b X horbit c hgeom
  obtain ⟨J, chart, φ, hφ⟩ := laurentCameral σ k hk π P q hq M W' X c hgeom hreg C.T C.hm.1
    (U.coordinates C) (U.toralChart C)
  obtain ⟨j, hf, dt', ht, hmap, hint⟩ := ambientUnitSection Y I Z (U.parameter b.val (full h)) C
    J.torus.isTorus φ dt hdt (huse (full h))
  let s := LieSection.ofTangent (J := J.group) A.redG A.B I Z x j hf
  refine ⟨section₀, c, hgeom, J, s, ?_, chart, φ, dt', ht, hext, hreg, hφ, hmap, ?_⟩
  · refine {
      G := fr.H
      p := fr.pin
      e := fr.e
      based := fr.based
      β := fr.β
      action := fr.action
      B := fr.B
      model := fr.model
      V := V
      V' := W
      U := L
      differential := d
      natural := hd
      χ := χ
      split := hχ
      characteristic := charMap
      descent := ?_
      parameter := rfl }
    dsimp only [charMap]
    rw [Iso.hom_inv_id_assoc]
    exact pair.pair.characteristic_chart
  · exact (fullLeviUnitSum U b.val X C).trans
      (congrArg (fun a : ℂ => (toralDiscriminantFactor X : ℂ) * a) hint)

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
