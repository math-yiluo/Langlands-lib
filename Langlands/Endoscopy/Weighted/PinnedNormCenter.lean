import Langlands.Endoscopy.Weighted.DiagramOrbitRegular
import Langlands.Endoscopy.Weighted.DiagramCycleDifferential
import Langlands.Endoscopy.Weighted.DiagramPinnedOriginProof
import Langlands.Endoscopy.Weighted.PinnedDiagram
import Langlands.GroupScheme.Rational.CentralPointRoots

/-! # The central correction on the norm characters -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] twistedLeviTopology

namespace DiagramRootCycle
open Ngo.Local
variable {K : Type} [Field K] [IsAlgClosed K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} (C : DiagramRootCycle (datumOfPinning p))

theorem orbitCharacter_central (u : rationalPoints p.torus.toGrp)
    (hu : rationalPoints.map p.inclusion u ∈ Subgroup.center (rationalPoints G))
    (i : p.rootIndex) (n : ℕ) :
    Lie.characterValue (C.orbitCharacter i n) (rationalCoeffEquiv K p.torus.toGrp u) = 1 := by
  have := p.isConnectedReductive.smooth
  have hc := mem_center_of_commute_rationalPoints (rationalPoints.map p.inclusion u)
    (fun y => (Subgroup.mem_center_iff.mp hu y).symm)
  have he : G.constantPoint (rationalPoints.map p.inclusion u) _ =
      rationalCoeffEquiv K p.torus.toGrp u ≫ p.inclusion.hom.hom := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, rationalCoeffEquiv_left]
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ (u.left ≫ p.inclusion.hom.hom.left) = _
    simp
  have hv (j : p.rootIndex) : Lie.characterValue (p.rootDatum.root j)
      (rationalCoeffEquiv K p.torus.toGrp u) = 1 := by
    apply characterValue_root_eq_one_of_mem_center p.inclusion
    · rw [← he]
      exact (center G).comp_mem (T := Over.mk (𝟙 _)) (Over.homMk _ (by simp)) hc
    · rw [← p.isRootDatum.2.1]
      exact ⟨j, rfl⟩
  change LocalExp.pointValue (T := p.torus) (rationalCoeffEquiv K p.torus.toGrp u)
    (C.orbitCharacter i n) = 0
  rw [orbitCharacter, map_sum]
  exact Finset.sum_eq_zero fun k _ => congrArg Additive.ofMul (hv _)

end DiagramRootCycle

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m}
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

namespace DiagramOriginalPinning
open DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient
variable (E : DiagramOriginalPinning T)

/-- The orbit convention uses the action on roots after the pinning. -/
def cycle : DiagramRootCycle E.datum where
  θ := E.θ
  based i := by
    change i ∈ E.pin.base.support ↔ E.θ.indexEquiv i ∈ (E.pin.base.support : Set E.pin.rootIndex)
    conv_rhs => rw [← E.based]
    exact ⟨fun hi => ⟨i, hi, rfl⟩, fun ⟨_, hj, he⟩ => E.θ.indexEquiv.injective he ▸ hj⟩

variable {E} {i : E.datum.I}
  {χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj D.U)}

theorem NormCharacter.pull (h : E.NormCharacter i χ) :
    E.chart.inv ≫ D.quotientMap ≫ χ =
      E.cycle.orbitCharacter i (Function.minimalPeriod E.cycle.perm i) := by
  apply E.pin.isSplitTorus.isPerfPair_latticePairing.bijective_left.1
  apply LinearMap.ext
  intro x
  refine Eq.trans ?_ ((h x).trans (E.cycle.orbitCharacter_apply i x).symm)
  rw [latticePairing_apply, latticePairing_apply]
  change gmEndEquiv Ω (x ≫ E.chart.inv ≫ D.quotientMap ≫ χ) =
    gmEndEquiv Ω (((x ≫ E.chart.inv) ≫ D.quotientMap) ≫ χ)
  simp only [Category.assoc]

theorem NormCharacter.central (h : E.NormCharacter i χ) (z : affinePoints D.T.toGrp 𝔸)
    (hz : affinePointsTarget D.T.toGrp (D.t ≫ m) 𝔸 z ∈ Subgroup.center (G.affinePoints 𝔸)) :
    diagramCharacterValue χ (diagramExtensionPoints D.ξ z) = 1 := by
  let u := rationalPoints.map (CommGroupScheme.groupHom E.chart.hom)
    ((baseChangeCoeffEquiv F Ω D.T.toGrp).symm z)
  have hmap : baseChangeCoeffEquiv F Ω G (rationalPoints.map E.pin.inclusion u) =
      affinePointsTarget D.T.toGrp (D.t ≫ m) 𝔸 z := by
    rw [show rationalPoints.map E.pin.inclusion u = rationalPoints.map ((𝔹).map (D.t ≫ m))
        ((baseChangeCoeffEquiv F Ω D.T.toGrp).symm z) from by
      rw [Functor.map_comp, ← E.torus, rationalPoints.map_comp_apply]
      rfl]
    rw [baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply]
  have hu : rationalPoints.map E.pin.inclusion u ∈
      Subgroup.center (rationalPoints (baseChanged F Ω G)) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply (baseChangeCoeffEquiv F Ω G).injective
    rw [map_mul, map_mul, hmap]
    exact Subgroup.mem_center_iff.mp hz _
  have hev := E.cycle.orbitCharacter_central u hu i (Function.minimalPeriod E.cycle.perm i)
  rw [← h.pull] at hev
  refine (DiagramReferenceRegular.pull D.quotientMap χ z).symm.trans ?_
  rw [← E.chart.hom_inv_id_assoc (D.quotientMap ≫ χ)]
  unfold diagramCharacterValue
  erw [Lie.characterValue_comp]
  exact congrArg Units.val hev

end DiagramOriginalPinning

namespace Unramified.PinnedLevi.Correction
open DiagramPinnedOriginProof
attribute [local instance] PinnedField.topology
variable {L : PinnedField T} (C : Correction L)

theorem ambient_center (σ : Ω ≃ₐ[F] Ω) :
    affinePointsTarget D.T.toGrp (D.t ≫ m) 𝔸 (C.Z.z.val σ) ∈ Subgroup.center (G.affinePoints 𝔸) := by
  have he : affinePointsTarget D.T.toGrp (D.t ≫ m) 𝔸 C.t = correction T := by
    have h := C.compatible.correction
    rw [C.inverse, map_inv, inv_inj, L.geometric_correction] at h
    rw [target_comp]
    exact h
  rw [C.coboundary, map_mul, map_inv, target_smul, he]
  exact correction_central T σ

variable {E : DiagramOriginalPinning T} {R M L₁ A N : BasedDatum.{0,0,0}}
  {Z : DiagramTorusMaps R M L₁ A N} (W : E.OrbitCoordinates Z)

theorem norm_cocycle (σ : Ω ≃ₐ[F] Ω) {a : R.I} {ξ : M.X} (hn : IsDiagramNorm Z a ξ) :
    diagramCharacterValue (W.d ξ) (diagramExtensionPoints D.ξ (C.Z.z.val σ)) = 1 :=
  ((W.norm a ξ).mpr hn).central _ (C.ambient_center σ)

end Unramified.PinnedLevi.Correction
end Langlands.Endoscopy.Weighted
