import Langlands.Endoscopy.Weighted.FrameLeviCover
import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestriction
import Langlands.Endoscopy.Weighted.CoverCentralLie
import Langlands.GroupScheme.Lie.BracketBaseChange

/-! # Ambient centrality of the transported toral shift -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie LocalDuality Nonstandard CentralProjection
open DiagramLieCoverTorus DiagramLieCoverClass
open scoped GroupScheme.Lie.FieldLie
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DiagramShiftData
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p} (D : DiagramShiftData I n)
  {G : GroupScheme (Spec (CommRingCat.of F))} (i : n.group ⟶ G)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)

/-- Centrality of the barred central cocharacters in the actual
ambient group, through the lower torus and the given Levi map. -/
def CentralOver : Prop :=
  ∀ z : centralLattice g.datum, IsCentral (CommGroupScheme.groupHom (D.center z).val ≫
    n.pin.toSplitPinning.inclusion ≫ (𝔹).map i)

theorem centralOver_of_torus {s : DiagramPinned F K} (j : n.group ⟶ s.group)
    (e : n.datum.Y →ₗ[ℤ] s.datum.Y) (he : IsLeviTorusMap (p := n) (n := s) j e)
    (hc : ∀ z, e (D.center z).val ∈ centralLattice s.datum) : D.CentralOver j := by
  intro z
  rw [he]
  exact isCentral_cocharacter s.pin (hc z)

/-- Check the lower stable class in ambient coordinates while retaining
the restriction on the conjugating element. -/
theorem mem_via_ambient {s : DiagramPinned F K} (j : n.group ⟶ s.group) [Mono j.hom.hom]
    (e : n.datum.Y →ₗ[ℤ] s.datum.Y) (he : IsLeviTorusMap (p := n) (n := s) j e)
    (u : K ⊗[ℤ] b.datum.Y) (v : DiagramCenter K h.datum) (w : DiagramCenter K g.datum)
    (x : n.lie) :
    x ∈ stableToralClass n.pin (D.point u v w) ↔
      ∃ r : Lie.AffinePoints n.group K, adjoint s.group K (r ≫ j.hom.hom)
        (lieKernelMapLinear s.group (Algebra.ofId F K) (Lie.targetMapLinear j F x)) =
          vec s.pin (diagramToralPoint s.datum K
            ((e.comp D.inner.toLinearMap).baseChange K
              (diagramSecondCoordinates K L.C (u, v, w)))) := by
  rw [mem_iff_vec]
  apply exists_congr
  intro r
  rw [lieKernelMapLinear_targetMapLinear, adjoint_target, LinearMap.baseChange_comp,
    LinearMap.comp_apply, DiagramLeviCoverProof.vec_torus (a := n.pin) (d := s.pin)
      (f := j) (e := e) he]
  exact (Lie.targetMapLinear_injective j K).eq_iff.symm

variable [IsAffineHom G.X.hom]
local instance aff : IsAffineHom ((𝔹).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

theorem centralOver_of_roots (hG : IsConnectedReductive G)
    (hr : ∀ z : centralLattice g.datum, ∀ α ∈ relativeRoots
      (n.pin.toSplitPinning.inclusion ≫ (𝔹).map i),
      latticePairing n.pin.toSplitPinning.torus α (D.center z).val = 0) :
    D.CentralOver i := by
  have h : IsConnectedReductive ((𝔹).obj G) := hG.baseChange_fieldPoint _
  have := h.smooth
  have := h.connectedSpace
  intro z
  exact rootAnnihilatorCentrality K _ _ n.pin.isSplitTorus _ _ (hr z)

variable [LocallyOfFiniteType G.X.hom]
local instance lft : LocallyOfFiniteType ((𝔹).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

private theorem bracket_one (hc : D.CentralOver i) (z : centralLattice g.datum)
    (y : Additive (lieKernel G K)) :
    ⁅Lie.targetMapLinear i K (vec n.pin (diagramToralPoint n.datum K
      ((1 : K) ⊗ₜ[ℤ] (D.center z).val))), y⁆ = 0 := by
  let e := Lie.kernelBaseChangeLinearEquiv F K G K
  let χ := CommGroupScheme.groupHom (D.center z).val ≫ n.pin.toSplitPinning.inclusion ≫ (𝔹).map i
  have h : Lie.targetMapLinear ((𝔹).map i) K
      (Ngo.toralVector n.pin.toSplitPinning (Lie.cocharacterTangent (D.center z).val)) =
      Lie.targetMapLinear χ K (Additive.ofMul (Lie.gmInfinitesimal (1 : K))) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change (((Lie.gmInfinitesimal (1 : K)).val ≫
        (CommGroupScheme.groupHom (D.center z).val).hom.hom) ≫
        n.pin.toSplitPinning.inclusion.hom.hom) ≫ ((𝔹).map i).hom.hom =
      (Lie.gmInfinitesimal (1 : K)).val ≫ χ.hom.hom
    simp only [χ, Grp.comp_hom_hom, Category.assoc]
  rw [vec_cocharacter, ← Lie.kernelBaseChangeLinearEquiv_target, h,
    ← e.apply_symm_apply y, ← Lie.kernelBaseChangeLinearEquiv_lie]
  rw [CoverDifferential.central_differential (z := χ) (hc z), map_zero]

theorem bracket (hc : D.CentralOver i) (w : DiagramCenter K g.datum)
    (y : Additive (lieKernel G K)) :
    ⁅Lie.targetMapLinear i K (vec n.pin (diagramCentralVector n.pin
      (D.center.baseChange K w))), y⁆ = 0 := by
  let f : DiagramCenter K g.datum →ₗ[K] Additive (lieKernel G K) :=
    Lie.targetMapLinear i K ∘ₗ vec n.pin ∘ₗ diagramToralPoint n.datum K ∘ₗ
      (centralLattice n.datum).subtype.baseChange K ∘ₗ D.center.baseChange K
  change ⁅f w, y⁆ = 0
  induction w using TensorProduct.inductionOn with
  | tmul c z =>
    rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, smul_lie]
    simp only [f, LinearMap.comp_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply]
    rw [D.bracket_one i hc, smul_zero]
  | add u v hu hv => rw [map_add, add_lie, hu, hv, add_zero]

theorem ambient_central [CharZero F] (hG : IsConnectedReductive G)
    (hc : D.CentralOver i) (w : DiagramCenter K g.datum) {Z : n.lie}
    (hz : IsDiagramCentralLie n.pin (D.center.baseChange K w) Z) :
    Lie.elementCentralizer G (Lie.targetMapLinear i F Z).toMul = ⊤ := by
  apply FrameLeviCover.central hG
  apply (LieModule.mem_maxTrivSubmodule F (Space G) (Space G) _).mpr
  intro y
  rw [← lie_skew, neg_eq_zero]
  apply Lie.lieKernelMapLinear_base_injective F K G
  rw [Lie.lieKernelMapLinear_lie, map_zero, lieKernelMapLinear_targetMapLinear, central_eq hz]
  exact D.bracket i hc w _

end DiagramShiftData

theorem DiagramForwardRestrictedShift.centralOver
    {F K : Type} [Field F] [Field K] [Algebra F K]
    {m a h b g p n r s : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} {D : DiagramShiftData I n} {E : DiagramForwardEllipticFace I r}
    (T : DiagramForwardRestrictedShift D E s) :
    T.small.CentralOver T.face.incl := by
  apply T.small.centralOver_of_torus (s := n) T.face.incl T.face.push.toLinearMap T.face.torus
  intro z
  change T.face.push (T.small.center z).val ∈ centralLattice n.datum
  rw [T.center]
  exact (D.center z).property

end Langlands.Endoscopy.Weighted
