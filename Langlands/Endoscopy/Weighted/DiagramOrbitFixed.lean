import Langlands.Endoscopy.Weighted.DiagramOrbitCoordinates
import Langlands.Endoscopy.Weighted.DiagramTranslatedAction
import Langlands.Endoscopy.Weighted.DiagramAmbientRegularProof

/-! # The twisted centralizer at a geometric lift of the endoscopic point -/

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

namespace DiagramOriginalPinning.OrbitCoordinates
open DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient DiagramOriginalDirection.affineH
  DiagramOriginalDirection.finiteH

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m} {E : DiagramOriginalPinning T}
  {R M L A N H : BasedDatum.{0,0,0}} {Z : DiagramTorusMaps R M L A N}
  {P : DiagramRootTable Z} {J : DiagramPinned F (SeparableClosure F)}
  {C : DiagramAmbient P H J.datum} (W : E.OrbitCoordinates Z)
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "S₀" => CategoryTheory.Functor.obj (𝕋) J.pin.torus

/-- A compatible connected fixed group over the geometric field. The torus
inclusion induces the prescribed map on the full cocharacter lattice. -/
structure FixedEmbedding (W : E.OrbitCoordinates Z) (C : DiagramAmbient P H J.datum)
    (ν : affinePoints D.T.toGrp 𝔸) where
  adj : Aut (baseChanged F Ω G)
  action : adj.asIso.hom = E.translate ν
  k : baseChanged F Ω J.group ⟶ baseChanged F Ω G
  fixed : IsConnectedFixed adj k
  j : (𝕋).obj J.pin.torus ⟶ E.pin.torus
  square : (GroupScheme.baseChange (algebraBaseMap F Ω)).map J.pin.inclusion ≫ k =
    CommGroupScheme.groupHom j ≫ E.pin.inclusion
  coord : ∀ y, cocharacterMapInt j y = W.e.coweightEquiv.symm (C.g y)

variable {ν : affinePoints D.T.toGrp (CommAlgCat.of F (SeparableClosure F))}

private def pull (χ : M.X) : characterLattice E.pin.torus :=
  E.chart.inv ≫ D.quotientMap ≫ W.d χ

private theorem pair {a : R.I} {χ : M.X} (h : IsDiagramNorm Z a χ) (x : E.datum.Y) :
    latticePairing _ (W.pull χ) x = diagramRootSum (D := E.datum) E.θ
      (Function.minimalPeriod E.θ.indexEquiv (W.e.indexEquiv a)) (W.e.indexEquiv a) x := by
  refine Eq.trans ?_ ((W.norm a χ).mpr h x)
  rw [pull, latticePairing_apply, latticePairing_apply]
  change gmEndEquiv Ω (x ≫ E.chart.inv ≫ D.quotientMap ≫ W.d χ) =
    gmEndEquiv Ω (((x ≫ E.chart.inv) ≫ D.quotientMap) ≫ W.d χ)
  simp only [Category.assoc]

private def lifted (E : DiagramOriginalPinning T) (ν : affinePoints D.T.toGrp 𝔸) :
    rationalPoints E.pin.torus.toGrp :=
  rationalPoints.map (CommGroupScheme.groupHom E.chart.hom)
    ((baseChangeCoeffEquiv F Ω D.T.toGrp).symm ν)

private theorem evaluate (ν : affinePoints D.T.toGrp 𝔸) (χ : M.X) :
    (Lie.characterValue (W.pull χ) (rationalCoeffEquiv Ω E.pin.torus.toGrp (lifted E ν)) : Ω) =
      diagramCharacterValue (W.d χ) (diagramExtensionPoints D.ξ ν) := by
  have h := DiagramReferenceRegular.pull D.quotientMap (W.d χ) ν
  refine Eq.trans ?_ h
  rw [← E.chart.hom_inv_id_assoc (D.quotientMap ≫ W.d χ)]
  unfold diagramCharacterValue
  erw [Lie.characterValue_comp]

namespace FixedEmbedding
variable {W} (V : W.FixedEmbedding C ν)

private theorem inj : Function.Injective (cocharacterMapInt V.j) := by
  intro x y h
  rw [V.coord, V.coord] at h
  exact C.inj_g (W.e.coweightEquiv.symm.injective h)

private theorem image (x : E.datum.Y) : x ∈ LinearMap.range (cocharacterMapInt V.j) ↔
    E.θ.coweightEquiv.symm x = x := by
  obtain ⟨y, rfl⟩ := W.e.coweightEquiv.symm.surjective x
  change _ ↔ diagramTwist (D := E.datum) E.θ _ = _
  rw [← W.twist, W.e.coweightEquiv.symm.injective.eq_iff, ← C.fixed]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, W.e.coweightEquiv.symm.injective ((V.coord z).symm.trans hz)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, V.coord z⟩

private theorem root (a : R.I) : (E.datum.datum.root' (W.e.indexEquiv a)).comp
    (cocharacterMapInt V.j) = diagramRestriction C a := by
  ext y
  exact (congrArg (E.datum.datum.root' (W.e.indexEquiv a)) (V.coord y)).trans
    (W.e.root'_coweightEquiv a (C.g y))

private theorem sign (a : R.I) :
    (if ∃ b, ∀ y, E.datum.datum.root' (W.e.indexEquiv a) (cocharacterMapInt V.j y) =
      2 * E.datum.datum.root' b (cocharacterMapInt V.j y) then (-1 : Ω) else 1) =
    diagramRootSign C Ω a := by
  unfold diagramRootSign DiagramHasHalfRoot
  rw [W.e.indexEquiv.surjective.exists]
  simp only [V.coord, W.e.root'_coweightEquiv]
  rfl

include V in
private theorem weights : Set.range J.datum.datum.root' =
    diagramFixedWeights (S := (𝕋).obj J.pin.torus)
      (CommGroupScheme.groupHom V.j ≫ E.pin.inclusion) (E.translate ν) := by
  rw [← V.square, ← V.action]
  exact DiagramFixedWeights.root_range V.fixed _ J.pin.isRootDatum

include V in
/-- Transport the signed weight computation into the coordinates of the Lie
 diagram. The comparison of evaluations is needed only for orbit norms. -/
theorem roots (h : E.Lift) (hs : DiagramTwistedSupportStatement) (ε : M.X →+ Additive Ωˣ)
    (hv : ∀ a χ, IsDiagramNorm Z a χ →
      diagramCharacterValue (W.d χ) (diagramExtensionPoints D.ξ ν) = ((ε χ).toMul : Ω)) :
    HasDiagramCentralizerRoots C ε := by
  have hr := hs Ω _ E.pin h.σ E.θ E.based h.action (S₀) J.pin.isSplitTorus V.j
    V.inj V.image (lifted E ν)
  dsimp only at hr
  rw [h.group, Functor.mapIso_hom] at hr
  refine V.weights.trans (hr.trans ?_)
  ext y
  constructor
  · rintro ⟨b, ⟨ψ, hp, he⟩, hy⟩
    obtain ⟨a, rfl⟩ := W.e.indexEquiv.surjective b
    obtain ⟨χ, hn, -⟩ := DiagramAmbientRegular.existsUnique_norm Z a
    have hu : W.pull χ = ψ := by
      have : (latticePairing E.pin.torus).IsPerfPair := E.pin.isSplitTorus.isPerfPair_latticePairing
      apply (LinearMap.IsPerfPair.bijective_left (latticePairing _)).injective
      exact LinearMap.ext fun x => (W.pair hn x).trans (hp x).symm
    subst ψ
    exact ⟨a, ⟨χ, hn, (hv a χ hn).symm.trans
      ((W.evaluate ν χ).symm.trans (he.trans (V.sign a)))⟩, (V.root a).symm.trans hy⟩
  · rintro ⟨a, ⟨χ, hn, he⟩, hy⟩
    exact ⟨W.e.indexEquiv a, ⟨_, W.pair hn, (W.evaluate ν χ).trans
      ((hv a χ hn).trans (he.trans (V.sign a).symm))⟩, (V.root a).trans hy⟩

end FixedEmbedding
end DiagramOriginalPinning.OrbitCoordinates
end Langlands.Endoscopy.Weighted
