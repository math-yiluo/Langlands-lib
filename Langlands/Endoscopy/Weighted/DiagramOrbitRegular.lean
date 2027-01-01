import Langlands.Endoscopy.Weighted.DiagramOrbitFixed
import Langlands.Endoscopy.Weighted.DiagramGroupRegularity
import Langlands.Endoscopy.Weighted.LocalExponential.TorusValues

/-! # Signed regularity on geometric quotient-torus coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard RealTorusSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option maxRecDepth 3800
attribute [local instance] twistedLeviTopology

namespace DiagramOriginalPinning
open DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient DiagramOriginalDirection.affineH
  DiagramOriginalDirection.finiteH

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m} {E : DiagramOriginalPinning T}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

private theorem linear_zero {k A B : Type} [Field k] [AddCommGroup A] [AddCommGroup B]
    [Module k A] [Module k B] (f : A →ₗ[k] B) : f 0 = 0 := map_zero f

/-- No nonzero weight for any split subtorus of the pinning torus can
occur on a regular translated fixed Lie algebra. -/
theorem ToralRegular.empty_split (h : E.ToralRegular gamma)
    {S : CommGroupScheme (Spec (CommRingCat.of Ω))} (hS : IsSplitTorus S.toGrp)
    (j : S ⟶ E.pin.torus) (ν : affinePoints D.T.toGrp 𝔸) (r : D.H.affinePoints 𝔸)
    (hr : gamma = MulAut.conj r (affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ ν))) :
    diagramFixedWeights (CommGroupScheme.groupHom j ≫ E.pin.inclusion) (E.translate ν) = ∅ := by
  have ht := E.pin.isMaximalTorus.1.isConnectedReductive_of_fieldSplitting
  have := ht.smooth
  let := ht.isAffineHom
  have : IsClosedImmersion E.pin.inclusion.hom.hom.left := E.pin.isMaximalTorus.2.1
  have : Mono E.pin.inclusion.hom.hom := Over.mono_of_mono_left _
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨χ, ⟨hχ, x, hx, hw, hf⟩, rfl⟩
  obtain ⟨y, rfl⟩ := h ν r hr x hf
  have hy := (lieKernelHomLinear_mem_weightSpace_iff E.pin.inclusion
    (CommGroupScheme.groupHom j) χ y).mp hw
  have hroot : χ ∈ roots (CommGroupScheme.groupHom j) := by
    refine ⟨hχ, fun hz => hx ?_⟩
    rw [hz, Submodule.mem_bot] at hy
    rw [hy]
    exact linear_zero (Lie.targetMapLinear E.pin.inclusion Ω)
  rw [roots_eq_empty_of_isCommMonObj (G := E.pin.torus.toGrp) hS] at hroot
  exact hroot

namespace OrbitCoordinates
variable {R M L A N H J : BasedDatum.{0,0,0}} {Z : DiagramTorusMaps R M L A N}
  {P : DiagramRootTable Z} {C : DiagramAmbient P H J}
  (W : E.OrbitCoordinates Z)

/-- Evaluation after identifying the diagram characters with those of the
geometric quotient of the original torus. -/
def quotientValue (u : affinePoints D.U.toGrp 𝔸) : M.X →+ Additive Ωˣ :=
  (LocalExp.pointValue (T := (CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj D.U)
    (rationalCoeffEquiv Ω (baseChanged F Ω D.U.toGrp)
      ((baseChangeCoeffEquiv F Ω D.U.toGrp).symm u))).comp W.d.toAddMonoidHom

/-- The fixed torus map is needed only on cocharacters. Neither the
quotient point nor a lift to the original torus needs to be rational. -/
theorem regular (h : E.Lift) (hs : DiagramTwistedSupportStatement) (hr : E.ToralRegular gamma)
    {S : CommGroupScheme (Spec (CommRingCat.of Ω))} (hS : IsSplitTorus S.toGrp)
    (j : S ⟶ E.pin.torus) (c : J.Y ≃ₗ[ℤ] cocharacterLattice S)
    (hj : ∀ y, cocharacterMapInt j (c y) = W.e.coweightEquiv.symm (C.g y))
    (u : affinePoints D.U.toGrp 𝔸) (r : D.H.affinePoints 𝔸)
    (hu : gamma = MulAut.conj r (affinePointsTarget D.U.toGrp D.u 𝔸 u)) :
    DiagramGroupRegular C (W.quotientValue u) := by
  obtain ⟨ν, rfl⟩ := D.quotient.1 u
  have hi : Function.Injective (cocharacterMapInt j) := by
    intro x y
    obtain ⟨x, rfl⟩ := c.surjective x
    obtain ⟨y, rfl⟩ := c.surjective y
    rw [hj, hj]
    exact fun he => congrArg c (C.inj_g (W.e.coweightEquiv.symm.injective he))
  have him (x : E.datum.Y) : x ∈ LinearMap.range (cocharacterMapInt j) ↔
      E.θ.coweightEquiv.symm x = x := by
    obtain ⟨y, rfl⟩ := W.e.coweightEquiv.symm.surjective x
    change _ ↔ diagramTwist (D := E.datum) E.θ _ = _
    rw [← W.twist, W.e.coweightEquiv.symm.injective.eq_iff, ← C.fixed]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := c.surjective z
      exact ⟨z, W.e.coweightEquiv.symm.injective ((hj z).symm.trans hz)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨c z, hj z⟩
  let t := rationalPoints.map (CommGroupScheme.groupHom E.chart.hom)
    ((baseChangeCoeffEquiv F Ω D.T.toGrp).symm ν)
  have he := hs Ω _ E.pin h.σ E.θ E.based h.action S hS j hi him t
  dsimp only at he
  rw [h.group, Functor.mapIso_hom] at he
  have hem := hr.empty_split hS j ν r hu
  change diagramFixedWeights _ (E.translate ν) = _ at he
  rw [he] at hem
  intro a χ hn hv
  let ψ : characterLattice E.pin.torus := E.chart.inv ≫ D.quotientMap ≫ W.d χ
  have hp (x : E.datum.Y) : latticePairing _ ψ x = diagramRootSum (D := E.datum) E.θ
      (Function.minimalPeriod E.θ.indexEquiv (W.e.indexEquiv a)) (W.e.indexEquiv a) x := by
    refine Eq.trans ?_ ((W.norm a χ).mpr hn x)
    rw [latticePairing_apply, latticePairing_apply]
    change gmEndEquiv Ω (x ≫ E.chart.inv ≫ D.quotientMap ≫ W.d χ) =
      gmEndEquiv Ω (((x ≫ E.chart.inv) ≫ D.quotientMap) ≫ W.d χ)
    simp only [Category.assoc]
  have hv' : (Lie.characterValue ψ (rationalCoeffEquiv Ω E.pin.torus.toGrp t) : Ω) =
      diagramRootSign C Ω a := by
    refine Eq.trans ?_ ((DiagramReferenceRegular.pull D.quotientMap (W.d χ) ν).trans hv)
    rw [← E.chart.hom_inv_id_assoc (D.quotientMap ≫ W.d χ)]
    unfold diagramCharacterValue
    erw [Lie.characterValue_comp]
  have hsign : (if ∃ b, ∀ y, E.datum.datum.root' (W.e.indexEquiv a) (cocharacterMapInt j y) =
      2 * E.datum.datum.root' b (cocharacterMapInt j y) then (-1 : Ω) else 1) =
      diagramRootSign C Ω a := by
    unfold diagramRootSign DiagramHasHalfRoot
    rw [W.e.indexEquiv.surjective.exists]
    simp only [c.surjective.forall, hj, W.e.root'_coweightEquiv]
  exact (Set.eq_empty_iff_forall_notMem.mp hem _)
    ⟨W.e.indexEquiv a, ⟨ψ, hp, hv'.trans hsign.symm⟩, rfl⟩

end OrbitCoordinates
end DiagramOriginalPinning
end Langlands.Endoscopy.Weighted
