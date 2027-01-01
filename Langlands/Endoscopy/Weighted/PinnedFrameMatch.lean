import Langlands.Endoscopy.Weighted.DiagramOrbitRegular
import Langlands.Endoscopy.Weighted.DiagramFramePinTorus
import Langlands.Endoscopy.Weighted.DiagramExponentialProductProof
import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinateProof
import Langlands.Endoscopy.Weighted.DiagramGeometricMatch

/-! # Signed tests on the actual torus of a frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame.PinTorus
open GroupScheme GaloisPointComparison GeometricLie CharZeroLocalField Nonstandard
open DiagramOriginalDirection Langlands.Endoscopy.Weighted.Unramified
attribute [local instance] diagramTopology twistedLeviTopology DiagramOriginalDirection.affineH
  DiagramOriginalDirection.finiteH affineU
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F} {P : DiagramFrame D}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))} {I : DiagramJordan D gamma}
  {M a h b g : DiagramPinned F (SeparableClosure F)} {k : M.group ⟶ D.H}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m}
  (V : P.PinTorus I M k)
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- The torsion point multiplied by the rational exponential, before
transport to the pinned torus. -/
def product (A : P.Logarithm I) : affinePoints P.U.toGrp 𝔸 :=
  V.t * twistRationalMap F P.U.toGrp A.u

theorem product_image (A : P.Logarithm I) :
    affinePointsTarget P.U.toGrp P.b 𝔸 (V.product A) = gamma := by
  rw [product, map_mul, V.image, ← DiagramIsogenyExp.twistRationalMap_map,
    A.image, ← I.commute.eq, ← I.product]

theorem torsion : DiagramTorsion (residueChar F) V.t := by
  obtain ⟨n, hn, hc, he⟩ := I.torsion
  refine ⟨n, hn, hc, ?_⟩
  apply DiagramGeometricClassProof.affinePointsTarget_injective (K := Ω) P.b P.maxU.2.1
  rw [map_pow, V.image, he, map_one]

theorem rational_iff : (∃ ε, twistRationalMap F P.U.toGrp ε = V.t) ↔
    ∀ σ : Ω ≃ₐ[F] Ω, σ • I.ε = I.ε := by
  constructor
  · rintro ⟨ε, he⟩ σ
    rw [← V.image, ← he, ← DiagramIsogenyExp.twistRationalMap_map]
    exact ((GaloisPoint.mem_range_extend_iff_algebraic F Ω D.H _).mp
      ⟨rationalCoeffEquiv F D.H (rationalPoints.map P.b ε), rfl⟩) σ
  · intro he
    apply DiagramTorsionCoordinate.exists_rational _ P.maxU.1.isConnectedReductive_of_fieldSplitting
    intro σ
    apply DiagramGeometricClassProof.affinePointsTarget_injective (K := Ω) P.b P.maxU.2.1
    rw [DiagramCompactTorusProof.affinePointsTarget_smul, V.image, he]

/-- Evaluate the diagram characters in the frame, even on points with
twisted Galois descent. -/
def evaluate (z : affinePoints P.U.toGrp 𝔸) : M.datum.X →+ Additive Ωˣ :=
  (diagramGeometricValue Ω P.U z).comp V.coord.toAddMonoidHom

theorem evaluate_mul (z w : affinePoints P.U.toGrp 𝔸) (χ : M.datum.X) :
    ((V.evaluate (z * w) χ).toMul : Ω) =
      (V.evaluate z χ).toMul * (V.evaluate w χ).toMul :=
  DiagramExponentialProductProof.diagramGeometricValue_mul Ω P.U z w (V.coord χ)

theorem evaluate_t : V.evaluate V.t = V.values := by
  apply AddMonoidHom.ext
  intro χ
  apply Additive.toMul.injective
  change Lie.characterValue (V.c.hom ≫ χ)
    (rationalCoeffEquiv Ω _ ((baseChangeCoeffEquiv F Ω P.U.toGrp).symm V.t)) =
    Lie.characterValue χ (rationalCoeffEquiv Ω _ V.point)
  rw [Lie.characterValue_comp, point, rationalCoeffEquiv_map, affinePointsTarget_apply]

variable {E : DiagramOriginalPinning T} {L : DiagramLieData M a h b g}
  {V}

/-- Compare the original torus coordinates with the frame at the
torsion point, using the actual connected fixed group at a lift. -/
structure OrbitMatch (V : P.PinTorus I M k) (E : DiagramOriginalPinning T)
    (L : DiagramLieData M a h b g) where
  coord : E.OrbitCoordinates L.T
  quotient : ∀ χ, coord.d χ = characterLattice.congr V.reference.d χ
  ν : affinePoints D.T.toGrp 𝔸
  image : diagramExtensionPoints D.ξ ν =
    diagramExtensionPoints (CommGroupScheme.groupHom P.d.hom) V.t
  fixed : coord.FixedEmbedding L.C ν

namespace OrbitMatch
variable (Q : V.OrbitMatch E L)

theorem transport (z : affinePoints P.U.toGrp 𝔸) :
    Q.coord.quotientValue (diagramExtensionPoints (CommGroupScheme.groupHom P.d.hom) z) =
      V.evaluate z := by
  apply AddMonoidHom.ext
  intro χ
  apply Additive.toMul.injective
  apply Units.ext
  change diagramCharacterValue (Q.coord.d χ)
    (diagramExtensionPoints (CommGroupScheme.groupHom P.d.hom) z) =
    diagramCharacterValue (V.coord χ) z
  rw [Q.quotient, ← DiagramReferenceRegular.pull, characterLattice.congr_apply]
  change diagramCharacterValue (P.d.hom ≫ (P.d.inv ≫ V.c.hom) ≫ χ) z = _
  rw [Category.assoc P.d.inv, P.d.hom_inv_id_assoc]
  rfl

variable (lift : E.Lift) (hs : DiagramTwistedSupportStatement) (hr : E.AmbientRegular gamma)
  (A : P.Logarithm I)

include Q lift hs in
theorem roots : HasDiagramCentralizerRoots L.C V.values := by
  apply Q.fixed.roots lift hs
  intro _ χ _
  rw [Q.image]
  exact congrArg (fun t : M.datum.X →+ Additive Ωˣ => ((t χ).toMul : Ω))
    ((Q.transport V.t).trans V.evaluate_t)

include Q lift hs hr in
theorem regular : DiagramGroupRegular L.C (V.evaluate (V.product A)) := by
  rw [← Q.transport]
  let r := D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸 P.h
  apply Q.coord.regular lift hs (hr.toral lift) g.pin.isSplitTorus Q.fixed.j
    (LinearEquiv.refl ℤ _) Q.fixed.coord _ r⁻¹
  rw [DiagramReferenceRegular.conj P.endoscopic, V.product_image, map_inv]
  exact ((MulAut.conj r).symm_apply_apply gamma).symm

variable {R : DiagramRootChart L.C (SeparableClosure F) P.U}

theorem evaluate_rational (hc : R.coord = V.coord) (z : rationalPoints P.U.toGrp) :
    V.evaluate (twistRationalMap F P.U.toGrp z) = R.point z := by
  have he : (baseChangeCoeffEquiv F Ω P.U.toGrp).symm (twistRationalMap F P.U.toGrp z) =
      rationalExtend F Ω P.U.toGrp z := by
    rw [MulEquiv.symm_apply_eq, baseChangeCoeffEquiv_rationalExtend]
    rfl
  apply AddMonoidHom.ext
  intro χ
  change Additive.ofMul (Lie.characterValue (V.coord χ)
    (rationalCoeffEquiv Ω _ ((baseChangeCoeffEquiv F Ω P.U.toGrp).symm _))) = _
  rw [he, ← hc]
  rfl

include Q lift hs hr in
theorem rational_tests (hc : R.coord = V.coord) {ε : rationalPoints P.U.toGrp}
    (hε : twistRationalMap F P.U.toGrp ε = V.t) :
    HasDiagramCentralizerRoots L.C (R.point ε) ∧ DiagramGroupRegular L.C (R.point (ε * A.u)) := by
  rw [← evaluate_rational hc, ← evaluate_rational hc, map_mul, hε, V.evaluate_t]
  exact ⟨Q.roots lift hs, Q.regular lift hs hr A⟩

end OrbitMatch
end Langlands.Endoscopy.Weighted.DiagramFrame.PinTorus
