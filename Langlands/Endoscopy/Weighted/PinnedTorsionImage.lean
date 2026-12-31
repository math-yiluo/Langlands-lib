import Langlands.Endoscopy.Weighted.PinnedCentralizerCut
import Langlands.Endoscopy.Cover.CommonSplittingFieldProof
import Langlands.GroupScheme.Reductive.PinningLattice

/-! # The geometric image of torsion from the finite transfer chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard GeometricLie
open DiagramOriginalDirection
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600

attribute [local instance] DiagramOriginalDirection.affineH DiagramOriginalDirection.finiteH
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "β" => algebraBaseMap F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace ShiftedClass.PinnedChart
variable {M : DiagramPinned F (SeparableClosure F)} {X : M.lie}
  {T₁ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (P : B.PinnedChart T₁)
local notation "T₀" => CategoryTheory.Functor.obj (𝕋) B.m.pin.torus

/-- Realize the character map of the finite transfer chart after extension
of scalars, without a rational torus embedding into the first centralizer. -/
def firstIso : (𝕋).obj P.S ≅ T₀ :=
  (B.m.pin.isSplitTorus.isoOfCharacterEquiv
    (Cover.CommonSplittingField.isSplitTorus_of_algHom P.S P.m.split
      (IsScalarTower.toAlgHom F P.L Ω))
    (P.R.coord.trans (DiagramRootChart.extendCharacters Ω P.m.split))).symm

theorem firstIso_pull (χ : B.m.datum.X) :
    DiagramRootChart.extendCharacters Ω P.m.split (P.R.coord χ) = P.firstIso.hom ≫ χ := by
  exact (B.m.pin.isSplitTorus.homOfCharacterMap_comp
    (P.R.coord.trans (DiagramRootChart.extendCharacters Ω P.m.split)).toAddMonoidHom χ).symm

/-- The point whose ordinary adjoint action can be compared with the
endoscopic Jordan action. -/
def torsionImage : rationalPoints (T₀).toGrp :=
  rationalPoints.map (CommGroupScheme.groupHom P.firstIso.hom) (rationalExtend F Ω P.S.toGrp P.m.ε)

theorem torsionImage_value (χ : B.m.datum.X) :
    (Lie.characterValue χ (rationalCoeffEquiv Ω (T₀).toGrp P.torsionImage) : Ω) =
      algebraMap P.L Ω ((P.R.point P.m.ε χ).toMul : P.L) := by
  have h := DiagramRootChart.extend_value (K := Ω) P.m.split (P.R.coord χ) P.m.ε
  rw [P.firstIso_pull χ] at h
  unfold torusValue at h
  rw [Lie.characterValue_comp] at h
  rw [torsionImage, rationalCoeffEquiv_map, affinePointsTarget_apply]
  exact h

theorem torsionImage_one (χ : B.m.datum.X) :
    Lie.characterValue χ (rationalCoeffEquiv Ω (T₀).toGrp P.torsionImage) = 1 ↔
      (P.R.point P.m.ε χ).toMul = 1 := by
  rw [← Units.val_inj, ← Units.val_inj (a := (P.R.point P.m.ε χ).toMul),
    Units.val_one, Units.val_one, P.torsionImage_value, ← map_one (algebraMap P.L Ω),
    (algebraMap P.L Ω).injective.eq_iff]

theorem firstIso_eq (r : P.FirstRealization) : P.firstIso = r.c := by
  apply Iso.ext
  apply B.m.pin.isSplitTorus.hom_ext_of_characters
  intro χ
  exact (P.firstIso_pull χ).symm.trans (r.pullback χ)

theorem torsionImage_eq (r : P.FirstRealization) : P.torsionImage = P.torsionPoint r := by
  rw [torsionImage, P.firstIso_eq r]
  rfl

variable [CharZero F] {D : DiagramReference F} (k : B.m.group ⟶ D.H)

/-- Geometric endoscopic representative given by the finite transfer chart. -/
def endoscopicTorsion : D.H.affinePoints 𝔸 :=
  baseChangeCoeffEquiv F Ω D.H
    (rationalPoints.map ((𝔹).map (B.m.pin.inclusion ≫ k)) P.torsionImage)

variable {k} (V : DiagramPinned.ReferenceTorus D B.m k) {α : Aut D.H}

include V in
/-- Agreement of the adjoint actions detects precisely the ordinary
centralizer roots, even when the torsion representatives differ. -/
theorem first_root_iff
    (ha : D.H.affinePointsTarget α.asIso.hom 𝔸 = (MulAut.conj (P.endoscopicTorsion k)).toMonoidHom)
    (hk : IsConnectedFixed α k) (χ : B.m.datum.X) :
    χ ∈ Set.range B.m.datum.datum.root ↔
      characterLattice.congr V.d χ ∈ Set.range (referencePin D).rootDatum.root ∧
      (P.R.point P.m.ε χ).toMul = 1 := by
  rw [← P.torsionImage_one]
  exact V.root_iff ha P.torsionImage rfl hk χ

end ShiftedClass.PinnedChart
end Langlands.Endoscopy.Weighted
