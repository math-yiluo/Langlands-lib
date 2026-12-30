import Langlands.Endoscopy.Weighted.DiagramFrameEndoscopic
import Langlands.Endoscopy.Weighted.PinnedCentralizerCut
import Langlands.Endoscopy.Weighted.DiagramWeylChangeIdentities
import Langlands.Endoscopy.Weighted.DiagramStandardTorus
import Langlands.Endoscopy.Weighted.JordanNeutral
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection

/-! # Placing the endoscopic torus of a rational frame at the first pinning -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame
open GroupScheme GaloisPointComparison GeometricLie CharZeroLocalField Langlands.Endoscopy.Weighted.Unramified
open DiagramWeylChange DiagramOriginalDirection
attribute [local instance] diagramTopology affineH DiagramOriginalDirection.finiteH
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option maxRecDepth 3600

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F} {P : DiagramFrame D}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))} {I : DiagramJordan D gamma}
  {M : DiagramPinned F (SeparableClosure F)} {k : M.group ⟶ D.H}
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The frame torus inside a pinned connected centralizer and the geometric
transport to the pinned torus. The torsion point has geometric coordinates. -/
structure PinTorus (P : DiagramFrame D) (I : DiagramJordan D gamma)
    (M : DiagramPinned F Ω) (k : M.group ⟶ D.H) where
  α : Aut D.H
  action : D.H.affinePointsTarget α.asIso.hom 𝔸 = (MulAut.conj I.ε).toMonoidHom
  fixed : IsConnectedFixed α k
  t : affinePoints P.U.toGrp 𝔸
  image : affinePointsTarget P.U.toGrp P.b 𝔸 t = I.ε
  j : P.U.toGrp ⟶ M.group
  maximal : IsMaximalTorus j
  square : j ≫ k = P.b
  a : M.group.affinePoints 𝔸
  c : (𝕋).obj P.U ≅ (𝕋).obj M.pin.torus
  conj : ConjugatesTori Ω j M.pin.inclusion a c

namespace PinTorus
variable (V : P.PinTorus I M k)

/-- Both transports start on the same frame torus. -/
def reference : DiagramPinned.ReferenceTorus D M k := by
  have h := conjugatesTori_map V.conj k
  rw [V.square] at h
  have q := conjugatesTori_trans (conjugatesTori_symm h) P.endoscopic
  exact ⟨V.c.symm ≪≫ P.d, ((𝔹).obj D.H).innerIso (sectionOver Ω _), q.symm⟩

/-- The geometric character coordinates of the frame torus. -/
def coord : M.datum.X ≃+ characterLattice ((𝕋).obj P.U) := characterLattice.congr V.c.symm

def realization : DiagramTorusRealization (S := P.U) M V.coord where
  j := V.j
  mono := V.maximal.2.1.mono_overHom
  a := V.a
  c := V.c
  conjugates := V.conj
  pullback _ := rfl

/-- The section of the pinned torus obtained from the torsion coordinate. -/
def point : rationalPoints ((𝕋).obj M.pin.torus).toGrp :=
  rationalPoints.map (CommGroupScheme.groupHom V.c.hom)
    ((baseChangeCoeffEquiv F Ω P.U.toGrp).symm V.t)

def values : M.datum.X →+ Additive Ωˣ := LocalExp.pointValue (T := (𝕋).obj M.pin.torus)
  (rationalCoeffEquiv Ω ((𝕋).obj M.pin.torus).toGrp V.point)

theorem point_image : baseChangeCoeffEquiv F Ω D.H
    (rationalPoints.map ((𝔹).map (M.pin.inclusion ≫ k)) V.point) = I.ε := by
  have h := conjugatesTori_map V.conj k
  rw [V.square] at h
  rw [baseChangeCoeffEquiv_map]
  refine (DiagramTorsionCoordinate.conjugatesTori_apply h V.t).trans ?_
  rw [V.image]
  let x := M.group.affinePointsTarget k 𝔸 V.a
  have hc : I.ε * x * I.ε⁻¹ = x := by
    change (MulAut.conj I.ε).toMonoidHom x = _
    rw [← V.action]
    unfold x
    rw [← DiagramGeometricClassProof.affinePointsTarget_comp, V.fixed.comp_eq]
  exact mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp hc).symm

theorem root_iff (χ : M.datum.X) : χ ∈ Set.range M.datum.datum.root ↔
    characterLattice.congr V.reference.d χ ∈ Set.range (referencePin D).rootDatum.root ∧
      (V.values χ).toMul = 1 :=
  V.reference.root_iff V.action V.point V.point_image V.fixed χ

end PinTorus

variable {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}

/-- Any actual matching frame admits these placements for every pinning
of the connected centralizer, with no unramified model assumption. -/
theorem exists_pinTorus (I : DiagramJordan D gamma) (M : DiagramPinned F Ω) (k : M.group ⟶ D.H)
    (hb : WaldspurgerGroupBound F D.H) (h : P.Joins O gamma δ) (α : Aut D.H)
    (ha : D.H.affinePointsTarget α.asIso.hom 𝔸 = (MulAut.conj I.ε).toMonoidHom)
    (hk : IsConnectedFixed α k) : Nonempty (P.PinTorus I M k) := by
  obtain ⟨L⟩ := P.exists_logarithm I hb h
  obtain ⟨_, _, x, _, hx⟩ := L.joins h
  rw [DiagramGeometricClassProof.affinePointsTarget_comp] at hx
  let C : I.Centralizer := ⟨α, ha, M.group, k, hk⟩
  obtain ⟨red, _⟩ := C.lift hb
  obtain ⟨j, hj, he⟩ := DiagramCompactTorusProof.exists_factor hk red D.redH
    (ε := I.ε) (fun u => DFunLike.congr_fun ha u) P.maxU (fun u => by
      rw [hx]
      change _ * _ = _ * _
      rw [← map_mul, ← map_mul, DiagramGeometricClassProof.points_mul_comm P.U])
  obtain ⟨a, c, hc⟩ := DiagramIsogenyExp.exists_conjugatesTori j M.pin.inclusion red hj
    (IsMaximalTorus.of_baseChange M.closed_torus M.pin.isMaximalTorus)
  exact ⟨⟨α, ha, hk, _, hx.symm, j, hj, he, a, c, hc⟩⟩

end Langlands.Endoscopy.Weighted.DiagramFrame
