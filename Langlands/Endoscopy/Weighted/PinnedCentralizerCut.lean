import Langlands.Endoscopy.Weighted.DiagramAmbientPairs
import Langlands.Endoscopy.Weighted.DiagramTangentTower
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Reductive.RootDatumExistence

/-! # The ordinary centralizer cut in a pinned Lie chart -/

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
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
local notation "Ω" => SeparableClosure F
local notation "β" => algebraBaseMap F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace DiagramPinned
variable {M : DiagramPinned F (SeparableClosure F)}

/-- Identify the torus of a pinned subgroup with the reference torus
by a compatible geometric isomorphism of the ambient group. -/
structure ReferenceTorus (D : DiagramReference F) (M : DiagramPinned F (SeparableClosure F))
    (k : M.group ⟶ D.H) where
  d : (𝕋).obj M.pin.torus ≅ (𝕋).obj D.U
  f : (𝔹).obj D.H ≅ (𝔹).obj D.H
  square : (𝔹).map (M.pin.inclusion ≫ k) ≫ f.hom = CommGroupScheme.groupHom d.hom ≫ (𝔹).map D.u

namespace ReferenceTorus
variable {k : M.group ⟶ D.H} (V : ReferenceTorus D M k)
local notation "i₀" => CategoryTheory.Functor.map (𝔹) (M.pin.inclusion ≫ k)
local notation "r₀" => referencePin D
local notation "T₀" => CategoryTheory.Functor.obj (𝕋) M.pin.torus

include V in
theorem maximal : IsMaximalTorus (T := T₀) (i₀) := by
  apply (IsMaximalTorus.comp_iso_iff _ V.f).mp
  rw [V.square]
  exact (r₀).isMaximalTorus.iso_comp (CommGroupScheme.groupIso V.d)

variable {α : Aut D.H} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

private theorem inner
    (ha : D.H.affinePointsTarget α.asIso.hom 𝔸 = (MulAut.conj ε).toMonoidHom)
    (u : rationalPoints (T₀).toGrp)
    (hu : baseChangeCoeffEquiv F Ω D.H (rationalPoints.map (i₀) u) = ε) :
    (𝔹).map α.asIso.hom =
    (((𝔹).obj D.H).innerIso (rationalPoints.map (i₀) u)).hom := by
  apply DiagramCompactTorusProof.ext_points (r₀).isConnectedReductive (r₀).isConnectedReductive
  intro x
  apply (baseChangeCoeffEquiv F Ω D.H).injective
  rw [rationalPoints_map_innerIso]
  let y := rationalPoints.map (i₀) u
  change _ = baseChangeCoeffEquiv F Ω D.H (y * x * y⁻¹)
  unfold y
  rw [map_mul, map_mul, map_inv, baseChangeCoeffEquiv_map, hu, ha]
  rfl

/-- The first pinned roots are exactly the endoscopic roots fixed by the
ordinary torsion element. The torus can be ramified. -/
theorem root_iff
    (ha : D.H.affinePointsTarget α.asIso.hom 𝔸 = (MulAut.conj ε).toMonoidHom)
    (u : rationalPoints (T₀).toGrp)
    (hu : baseChangeCoeffEquiv F Ω D.H (rationalPoints.map (i₀) u) = ε)
    (hk : IsConnectedFixed α k) (χ : M.datum.X) :
    χ ∈ Set.range M.datum.datum.root ↔
      characterLattice.congr V.d χ ∈ Set.range (r₀).rootDatum.root ∧
      Lie.characterValue χ (rationalCoeffEquiv Ω (T₀).toGrp u) = 1 := by
  have hm := V.maximal
  obtain ⟨J, _, P, hP, _⟩ := rootDatumExistence Ω _ (r₀).isConnectedReductive _
    M.pin.isSplitTorus _ hm
  obtain ⟨e, hw, _⟩ := exists_rootDatumEquiv_of_torusCompatibleIso
    (r₀).isConnectedReductive (r₀).isConnectedReductive M.pin.isSplitTorus (r₀).isSplitTorus
    hm (r₀).isMaximalTorus V.f V.d V.square hP (r₀).isRootDatum
  have key (j : (r₀).rootIndex) : characterLattice.congr V.d (P.root (e.indexEquiv j)) =
      (r₀).rootDatum.root j := by
    change V.d.inv ≫ P.root (e.indexEquiv j) = _
    rw [← RootPairing.Hom.root_weightMap_apply _ _ j e.toHom, hw, Iso.inv_hom_id_assoc]
  have cut := DiagramEndoscopicCut.inner_pairs (r₀).isConnectedReductive M.pin.isSplitTorus
    (i₀) hm ((𝔹).map M.pin.inclusion) ((𝔹).map k) ((𝔹).map_comp M.pin.inclusion k).symm
    u (hk.baseChange (β)) (inner ha u hu) hP M.pin.isRootDatum
  constructor
  · rintro ⟨j, rfl⟩
    have h : (M.pin.rootDatum.root j, M.pin.rootDatum.coroot j) ∈
        Set.range (fun b => (M.pin.rootDatum.root b, M.pin.rootDatum.coroot b)) := ⟨j, rfl⟩
    rw [cut] at h
    obtain ⟨⟨b, hb⟩, hval⟩ := h
    obtain ⟨i, rfl⟩ := e.indexEquiv.surjective b
    exact ⟨⟨i, (key i).symm.trans (congrArg (characterLattice.congr V.d) (congrArg Prod.fst hb))⟩,
      hval⟩
  · rintro ⟨⟨j, hj⟩, hval⟩
    have hχ := (characterLattice.congr V.d).injective ((key j).trans hj)
    have h : (χ, P.coroot (e.indexEquiv j)) ∈
        Set.range (fun b => (M.pin.rootDatum.root b, M.pin.rootDatum.coroot b)) := by
      rw [cut]
      exact ⟨⟨_, Prod.ext hχ rfl⟩, hval⟩
    obtain ⟨i, hi⟩ := h
    exact ⟨i, congrArg Prod.fst hi⟩

end ReferenceTorus
end DiagramPinned

namespace ShiftedClass.PinnedChart
variable {M : DiagramPinned F (SeparableClosure F)} {X : M.lie}
  {T₁ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (P : B.PinnedChart T₁)

/-- Realize the quotient characters on the pinned torus over the separable closure. -/
abbrev FirstRealization := DiagramTorusRealization (S := P.S) B.m
  (P.R.coord.trans (DiagramRootChart.extendCharacters Ω P.m.split))

variable (r : P.FirstRealization)
local notation "T₀" => CategoryTheory.Functor.obj (𝕋) B.m.pin.torus

/-- The geometric image of the finite chart's rational torsion point. -/
def torsionPoint : rationalPoints (T₀).toGrp :=
  rationalPoints.map (CommGroupScheme.groupHom r.c.hom) (rationalExtend F Ω P.S.toGrp P.m.ε)

omit [CharZero F] in
theorem torsionValue (χ : B.m.datum.X) :
    (Lie.characterValue χ (rationalCoeffEquiv Ω (T₀).toGrp (P.torsionPoint r)) : Ω) =
      algebraMap P.L Ω ((P.R.point P.m.ε χ).toMul : P.L) := by
  have h := DiagramRootChart.extend_value (K := Ω) P.m.split (P.R.coord χ) P.m.ε
  have hr : DiagramRootChart.extendCharacters Ω P.m.split (P.R.coord χ) = r.c.hom ≫ χ :=
    r.pullback χ
  rw [hr] at h
  unfold torusValue at h
  rw [Lie.characterValue_comp] at h
  rw [torsionPoint, rationalCoeffEquiv_map, affinePointsTarget_apply]
  exact h

omit [CharZero F] in
theorem torsionValue_one (χ : B.m.datum.X) :
    Lie.characterValue χ (rationalCoeffEquiv Ω (T₀).toGrp (P.torsionPoint r)) = 1 ↔
      (P.R.point P.m.ε χ).toMul = 1 := by
  rw [← Units.val_inj, ← Units.val_inj (a := (P.R.point P.m.ε χ).toMul),
    Units.val_one, Units.val_one, P.torsionValue, ← map_one (algebraMap P.L Ω),
    (algebraMap P.L Ω).injective.eq_iff]

end ShiftedClass.PinnedChart
end Langlands.Endoscopy.Weighted
