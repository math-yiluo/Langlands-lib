import Langlands.Endoscopy.Weighted.DiagramFrameRational
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # The endoscopic connected centralizer in an arbitrary rational frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame
open GroupScheme CharZeroLocalField GaloisPointComparison
open Langlands.Endoscopy.Weighted.Unramified
open DiagramGeometricClassProof DiagramTwistedPointProof DescentLeviTransportProof
open scoped GeometricLie
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
attribute [local instance] diagramTopology affineS affineU affineH

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma}
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)

/-- An endoscopic coordinate need only be rational modulo the prescribed
central cocycle for its inner automorphism to descend. -/
theorem exists_adjoint (h : Z.RationalH gamma) :
    ∃ α : Aut D.H, (MulAut.conj gamma).toMonoidHom = D.H.affinePointsTarget α.asIso.hom 𝔸 := by
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField Ω
  have : Smooth D.H.X.hom := D.redH.smooth
  let e := baseChangeCoeffEquiv F Ω D.H
  let c := (baseChanged F Ω D.H).innerIso (e.symm gamma)
  have hc (x : D.H.affinePoints 𝔸) : e (rationalPoints.map c.hom (e.symm x)) =
      gamma * x * gamma⁻¹ := by
    unfold c
    rw [rationalPoints_map_innerIso]
    change e (e.symm gamma * e.symm x * (e.symm gamma)⁻¹) = _
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  obtain ⟨f, hf⟩ := DiagramExistence.descend_of_points c.hom (fun σ x => by
    rw [hc, hc, smul_mul', smul_mul', smul_inv', h σ]
    let z := affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ (Z.z.val σ))
    have hz : MulAut.conj z = 1 := by
      apply MulEquiv.ext
      intro g
      change z * g * z⁻¹ = g
      rw [← Subgroup.mem_center_iff.mp (Z.centerH σ) g, mul_inv_cancel_right]
    change MulAut.conj gamma (σ • x) = MulAut.conj (z * gamma) (σ • x)
    rw [map_mul, hz, one_mul])
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F Ω
  have : IsIso ((𝔹).map f) := by rw [hf]; infer_instance
  have : IsIso f := isIso_of_baseChange (algebraBaseMap F Ω) f
  refine ⟨Aut.of (asIso f), MonoidHom.ext fun x => ?_⟩
  have ht := hc x
  rw [← hf, baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply] at ht
  exact ht.symm

/-- The endoscopic centralizer and its split component, with both
inclusions expressed in the original frame. -/
structure Endoscopic (P : DiagramFrame D) (I : DiagramJordan D gamma) where
  adj : Aut D.H
  acts : (MulAut.conj I.ε).toMonoidHom = D.H.affinePointsTarget adj.asIso.hom 𝔸
  E : GroupScheme (Spec (CommRingCat.of F))
  k : E ⟶ D.H
  fixed : IsConnectedFixed adj k
  closed : IsClosedSubgroup k
  red : IsConnectedReductive E
  b : P.U.toGrp ⟶ E
  maximal : IsMaximalTorus b
  square : b ≫ k = P.b
  A : CommGroupScheme (Spec (CommRingCat.of F))
  z : A.toGrp ⟶ P.U.toGrp
  split : IsSplitSubtorus z
  component : IsSplitComponent (z ≫ b)

namespace Logarithm
variable (L : P.Logarithm I)

include L in
theorem exists_endoscopic (hb : WaldspurgerGroupBound F D.H) (h : P.Joins O gamma δ) :
    Nonempty (P.Endoscopic I) := by
  have : Smooth D.H.X.hom := D.redH.smooth
  obtain ⟨hr, -, t, -, ht⟩ := L.joins h
  obtain ⟨α, hα⟩ := exists_adjoint hr
  obtain ⟨n, hn, hp, he⟩ := I.torsion
  have hpow : α ^ n = 1 := DiagramTwistedPointProof.aut_pow_eq_one _ α hα (by
    rw [← map_pow, he, map_one])
  obtain ⟨⟨E, k, hk⟩, hfix⟩ := primeToFixed F D.H D.redH hb α n hn hp hpow
  obtain ⟨hc, hE, -⟩ := hfix E k hk
  obtain ⟨b, hm, hbk⟩ := DiagramCompactTorusProof.exists_factor hk hE D.redH
    (ε := I.ε) (fun x => DFunLike.congr_fun hα.symm x) P.maxU (fun x => by
      rw [ht, affinePointsTarget_comp]
      change _ * _ = _ * _
      rw [← map_mul, ← map_mul, points_mul_comm P.U])
  obtain ⟨A, z, hz⟩ := (splitComponentStatement F E hE).1
  have hle : SubgroupFunctor.range z ≤ SubgroupFunctor.range b := by
    rw [← maximalTorusCentralizer F E hE P.U b hm]
    exact ((isCentral_iff_range_le_center z).mp hz.1.2).trans (center_le_torusCentralizer b)
  have hrb : (SubgroupFunctor.range b).IsRepresentedBy b := ⟨hm.2.1.mono_overHom, rfl⟩
  let a := hrb.factorHom z hle
  have ha : a ≫ b = z := hrb.factorHom_comp z hle
  exact ⟨⟨α, hα, E, k, hk, hc, hE, b, hm, hbk, A, a,
    ⟨hz.1.1.1, IsClosedSubgroup.of_comp hm.2.1 (ha.symm ▸ hz.1.1.2)⟩, ha.symm ▸ hz⟩⟩

end Logarithm

namespace Endoscopic
variable (Q : P.Endoscopic I) (L : P.Logarithm I)
local instance affE : IsAffineHom Q.E.X.hom := Q.red.isAffineHom

/-- The vector in the Lie algebra of the connected endoscopic centralizer. -/
def parameter := Lie.targetMapLinear Q.b F L.Y

theorem image : Lie.targetMapLinear Q.k F (Q.parameter L) = Lie.targetMapLinear P.b F L.Y := by
  rw [← Q.square, Lie.targetMapLinear_comp]
  rfl

theorem regular (hb : WaldspurgerGroupBound F D.H) (h : P.Joins O gamma δ) :
    (Lie.elementCentralizer Q.E (Q.parameter L).toMul).IsRepresentedBy Q.b := by
  have := Q.red.smooth
  have : Smooth D.H.X.hom := D.redH.smooth
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField Ω
  obtain ⟨C, c, hc, hcl⟩ := Lie.elementCentralizer_isClosedRepresentable Q.E (Q.parameter L).toMul
  have : Smooth C.X.hom := affineCartierSmooth F C hcl.isAffineHom hcl.locallyOfFiniteType
  refine ⟨Q.maximal.2.1.mono_overHom, le_antisymm (Lie.range_le_elementCentralizer_target Q.b L.Y.toMul) ?_⟩
  rw [← hc.2]
  apply DiagramExistence.range_le_of_points (K := Ω) c Q.b Q.maximal.2.1
  intro x
  let g := C.affinePointsTarget c 𝔸 x
  let d := Q.E.affinePointsTarget Q.k 𝔸 g
  have hg : g • lieKernelMapLinear Q.E (Algebra.ofId F Ω) (Q.parameter L) =
      lieKernelMapLinear Q.E (Algebra.ofId F Ω) (Q.parameter L) := by
    have hmem : g ∈ (SubgroupFunctor.range c).carrier ((algSpec (CommRingCat.of F)).obj
        (op (CommAlgCat.of F Ω))) := SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩
    rw [hc.2, Lie.mem_elementCentralizer_adjoint_iff] at hmem
    exact hmem
  have hd : d • (GeometricLie.extend Ω D.H (Lie.targetMapLinear P.b F L.Y)).val =
      (GeometricLie.extend Ω D.H (Lie.targetMapLinear P.b F L.Y)).val := by
    rw [← Q.image]
    change d • leviLieTransport Ω Q.k (Q.parameter L) = leviLieTransport Ω Q.k (Q.parameter L)
    rw [transport_eq, ← target_adjoint, hg]
  obtain ⟨⟨e⟩, -, hex⟩ := diagramGeometricExp D.H inferInstance
  have hnat := (exponentialNaturality F D.H).1 P.U.toGrp P.b
  have hv := (e.graph _ _).mp (((hex D.redH hb).1 _ _).mpr
    ⟨hnat.1 _ L.nilpotent, hnat.2.1 _ _ L.exponential⟩)
  rw [L.image] at hv
  have hu := e.conjugate d _ hv.1
  rw [hd, hv.2] at hu
  have he : I.ε * d * I.ε⁻¹ = d := by
    change (MulAut.conj I.ε).toMonoidHom d = d
    rw [Q.acts, ← affinePointsTarget_comp, Q.fixed.comp_eq]
  have hmem : d ∈ Subgroup.centralizer ({gamma} : Set _) := by
    rw [Subgroup.mem_centralizer_singleton_iff, I.product, ← mul_assoc,
      (mul_inv_eq_iff_eq_mul.mp hu.symm), mul_assoc, (mul_inv_eq_iff_eq_mul.mp he).symm, mul_assoc]
  obtain ⟨-, -, t, -, ht⟩ := h
  rw [affinePointsTarget_comp] at ht
  have hγ := DiagramCompactTorusProof.centralizer_eq D.redH P.maxU
    (h := 1) (t := affinePointsTarget P.S.toGrp P.π 𝔸 t) (by rw [ht, map_one, MulAut.one_apply]) I.centralizer
  rw [hγ, geometricTwist_mem_map_conj_iff, inv_one, one_mul, mul_one] at hmem
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u, affinePointsTarget_injective Q.k Q.closed ?_⟩
  rw [← affinePointsTarget_comp, Q.square]
  exact hu

end Endoscopic
end Langlands.Endoscopy.Weighted.DiagramFrame
