import Langlands.Endoscopy.Weighted.PinnedFrameMatch
import Langlands.Endoscopy.Weighted.DiagramToralExpProof
import Langlands.Endoscopy.Weighted.DiagramFiniteShift

/-! # The Lie parameter of a frame with geometric torsion -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct
namespace Langlands.Endoscopy.Weighted.DiagramFrame.PinTorus
open GroupScheme GaloisPointComparison CharZeroLocalField Nonstandard LocalDuality
open Langlands.Endoscopy.Weighted.Unramified DiagramLieCoverLattice CentralProjection
open scoped GeometricLie
open private LocalExp.tangent_fst from Langlands.Endoscopy.Weighted.LocalExponential.TorusValues
attribute [local instance] diagramTopology twistedLeviTopology DiagramFrame.affineH affineU
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F} {P : DiagramFrame D}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))} {I : DiagramJordan D gamma}
  {M a h b g : DiagramPinned F (SeparableClosure F)} {k : M.group ⟶ D.H}
  (V : P.PinTorus I M k) (A : P.Logarithm I)
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- The differential in pinned characters of the endoscopic centralizer. -/
def tangent : ToralPoint M.datum Ω :=
  (AddMonoidHom.mk' (fun ξ => torusDifferential Ω P.U (V.coord ξ) A.Y) (by
    intro ξ ψ
    unfold torusDifferential
    rw [V.coord.map_add, IndependentWeightProduct.characterValue_add, Units.val_mul,
      TrivSqZeroExt.snd_mul, LocalExp.tangent_fst, LocalExp.tangent_fst,
      one_smul, MulOpposite.op_one, one_smul, add_comm])).toIntLinearMap

theorem scalar (hb : WaldspurgerGroupBound F D.H) :
    ∃ f : Ω → Ω, f 0 = 1 ∧ ∀ χ, ((V.evaluate (V.product A) χ).toMul : Ω) =
      (V.values χ).toMul * f (V.tangent A χ) := by
  have red := P.maxU.1.isConnectedReductive_of_fieldSplitting
  have := red.smooth
  have := D.redH.smooth
  have hg := (diagramGeometricExp P.U.toGrp inferInstance).2.2 red
    (hb.of_closedSubgroup P.maxU.2.1)
  have he := (hg.1 A.Y A.u).mpr ⟨A.nilpotent, A.exponential⟩
  have hd := (diagramGeometricExp D.H inferInstance).2.1 _ P.b _ _ he
  obtain ⟨z, hz, -, f, h0, hf⟩ := diagramToralExp P.b D.redH P.maxU _ _ hd
  have heq := DiagramGeometricClassProof.affinePointsTarget_injective (K := Ω)
    P.b P.maxU.2.1 hz
  subst z
  refine ⟨f, h0, fun χ => ?_⟩
  rw [product, evaluate_mul, evaluate_t]
  exact congrArg (fun y : Ω => ((V.values χ).toMul : Ω) * y) (hf (V.coord χ)).2

/-- Coordinates for the given logarithm and one splitting of the
fixed-to-quotient isogeny, retaining regularity for every last center. -/
structure RegularTangent (L : DiagramLieData M a h b g) where
  x : Ω ⊗[ℤ] a.datum.Y
  y : DiagramCenter Ω M.datum
  coord : V.tangent A = L.sourcePoint x y
  s : (Ω ⊗[ℤ] a.datum.Y) ≃ₗ[Ω] Ω ⊗[ℤ] b.datum.Y
  z : DiagramCenter Ω M.datum ≃ₗ[Ω] DiagramCenter Ω h.datum × DiagramCenter Ω g.datum
  split : IsDiagramSplitting Ω L.C s z
  regular : ToralRegular (L.sourcePoint x y)
  barred : ToralRegular (L.barredPoint (s x) (z y).1)
  ambient : ∀ w, ToralRegular (diagramToralPoint g.datum Ω
    (diagramSecondCoordinates Ω L.C (s x, (z y).1, w)))

variable {V A} {L : DiagramLieData M a h b g}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m} {E : DiagramOriginalPinning T}

theorem OrbitMatch.exists_regularTangent (Q : V.OrbitMatch E L) (A : P.Logarithm I)
    (lift : E.Lift) (hs : DiagramTwistedSupportStatement) (hr : E.AmbientRegular gamma)
    (hb : WaldspurgerGroupBound F D.H) : Nonempty (V.RegularTangent A L) := by
  obtain ⟨v, hv⟩ := (toral_bijective (K := Ω) (D := M.datum)).2 (V.tangent A)
  obtain ⟨x, y, hxy⟩ := DiagramExponentialProductProof.exists_firstCoordinates L v
  have hc : V.tangent A = L.sourcePoint x y := by
    rw [DiagramLieData.sourcePoint, hxy, hv]
  obtain ⟨⟨s, z⟩, hz, -⟩ := (diagramCenters L.T L.P L.C L.first L.second Ω).2.2.exists
  obtain ⟨f, h0, hf⟩ := V.scalar A hb
  rw [hc] at hf
  obtain ⟨h1, h2, h3⟩ := (diagramAmbientRegular L.T L.P L.C).2 _ _
    (Q.roots lift hs) (Q.regular lift hs hr A) f h0 s z hz x y hf
  exact ⟨x, y, hc, s, z, hz, h1, h2, h3⟩

namespace RegularTangent
variable (R : V.RegularTangent A L)

abbrev u := R.s R.x
abbrev v := (R.z R.y).1
abbrev w := (R.z R.y).2

theorem member : Lie.targetMapLinear V.j F A.Y ∈ stableToralClass M.pin (L.sourcePoint R.x R.y) :=
  V.realization.mem A.Y _ fun χ => DFunLike.congr_fun R.coord χ

/-- The unique rational parameter has the prescribed barred class and
central coordinate. It realizes every allowed nonstandard isogeny. -/
theorem parameter (hb : IsQuasiSplit b.group) :
    ∃! q, L.IsParameter (Lie.targetMapLinear V.j F A.Y) q ∧ q.1.Nonempty ∧
      q.1 = stableToralClass h.pin (L.barredPoint R.u R.v) ∧
      IsDiagramCentralLie g.pin R.w q.2 ∧
      ∀ ψ, IsDiagramIsogeny L.P ψ →
        L.Realizes ψ (Lie.targetMapLinear V.j F A.Y) q R.x R.y R.u R.v R.w := by
  obtain ⟨⟨ψ, hψ⟩, -, hparam⟩ := diagramLieParameter L hb
  obtain ⟨⟨q, hq, huniq⟩, hr⟩ := hparam _ R.regular _ R.member
  obtain ⟨hne, -, -, hreal⟩ := hr q hq
  have real := fun φ hφ => hreal φ hφ R.s R.z R.split R.x R.y rfl
  obtain ⟨-, he, hc, -⟩ := real ψ hψ
  exact ⟨q, ⟨hq, hne, he, hc, real⟩, fun q' hq' => huniq q' hq'.1⟩

end RegularTangent
end Langlands.Endoscopy.Weighted.DiagramFrame.PinTorus
