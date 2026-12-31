import Langlands.Endoscopy.Weighted.DiagramOrbitFixed
import Langlands.Endoscopy.Weighted.DiagramLeviSupport

/-! # Signed orbit witnesses from a fixed Levi subgroup -/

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
  {P : DiagramRootTable Z} {J : BasedDatum.{0,0,0}} {C : DiagramAmbient P H J}
  {M₀ : DiagramPinned F (SeparableClosure F)} {ν : affinePoints D.T.toGrp (CommAlgCat.of F (SeparableClosure F))}
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "S₀" => CategoryTheory.Functor.obj (𝕋) M₀.pin.torus

/-- A fixed subgroup of full torus rank in the connected centralizer.
The cocharacter identification records the coordinates of its torus. -/
structure FixedLevi (W : E.OrbitCoordinates Z) (C : DiagramAmbient P H J)
    (ν : affinePoints D.T.toGrp 𝔸) (M₀ : DiagramPinned F Ω) (δ : J.Y ≃ₗ[ℤ] M₀.datum.Y) where
  k : baseChanged F Ω M₀.group ⟶ baseChanged F Ω G
  mono : Mono k.hom.hom
  fixed : k ≫ E.translate ν = k
  j : (𝕋).obj M₀.pin.torus ⟶ E.pin.torus
  square : (GroupScheme.baseChange (algebraBaseMap F Ω)).map M₀.pin.inclusion ≫ k =
    CommGroupScheme.groupHom j ≫ E.pin.inclusion
  coord : ∀ y, cocharacterMapInt j (δ y) = W.e.coweightEquiv.symm (C.g y)

namespace FixedLevi
variable {W : E.OrbitCoordinates Z} {δ : J.Y ≃ₗ[ℤ] M₀.datum.Y}
  (V : W.FixedLevi C ν M₀ δ)

private theorem inj : Function.Injective (cocharacterMapInt V.j) := by
  intro x y
  obtain ⟨a, rfl⟩ := δ.surjective x
  obtain ⟨b, rfl⟩ := δ.surjective y
  rw [V.coord, V.coord]
  exact fun h => congrArg δ (C.inj_g (W.e.coweightEquiv.symm.injective h))

private theorem image (x : E.datum.Y) : x ∈ LinearMap.range (cocharacterMapInt V.j) ↔
    E.θ.coweightEquiv.symm x = x := by
  obtain ⟨y, rfl⟩ := W.e.coweightEquiv.symm.surjective x
  change _ ↔ diagramTwist (D := E.datum) E.θ _ = _
  rw [← W.twist, W.e.coweightEquiv.symm.injective.eq_iff, ← C.fixed]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, rfl⟩ := δ.surjective z
    exact ⟨u, W.e.coweightEquiv.symm.injective ((V.coord u).symm.trans hz)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨δ z, V.coord z⟩

private theorem sign (a : R.I) :
    (if ∃ b, ∀ y : M₀.datum.Y, E.datum.datum.root' (W.e.indexEquiv a) (cocharacterMapInt V.j y) =
      2 * E.datum.datum.root' b (cocharacterMapInt V.j y) then (-1 : Ω) else 1) =
    diagramRootSign C Ω a := by
  unfold diagramRootSign DiagramHasHalfRoot
  rw [W.e.indexEquiv.surjective.exists]
  simp only [δ.surjective.forall, V.coord, W.e.root'_coweightEquiv]

/-- A root vector in the Levi gives a nonzero fixed vector of the
ambient group with the same torus weight. -/
theorem weight (i : M₀.datum.I) : M₀.datum.datum.root' i ∈
    diagramFixedWeights (S := (S₀)) (CommGroupScheme.groupHom V.j ≫ E.pin.inclusion) (E.translate ν) := by
  have := V.mono
  have hi : M₀.datum.datum.root i ∈ roots (M₀.pin.toSplitPinning.inclusion) := by
    erw [← M₀.pin.isRootDatum.2.1]
    exact ⟨i, rfl⟩
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi.2
  rw [← V.square]
  refine ⟨_, ⟨hi.1, Lie.targetMapLinear V.k Ω x, ?_, lieKernelHomLinear_mem_weightSpace V.k _ _ hx,
    ?_⟩, ?_⟩
  · exact fun e => hx' (Lie.targetMapLinear_injective V.k _ (e.trans (map_zero _).symm))
  · rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, V.fixed]
  · change _ = M₀.pin.rootDatum.toLinearMap (M₀.datum.datum.root i)
    rw [M₀.pin.isRootDatum.1]

private def pull (W : E.OrbitCoordinates Z) (χ : M.X) : characterLattice E.pin.torus :=
  E.chart.inv ≫ D.quotientMap ≫ W.d χ

private theorem pair {a : R.I} {χ : M.X} (h : IsDiagramNorm Z a χ) (x : E.datum.Y) :
    latticePairing _ (pull W χ) x = diagramRootSum (D := E.datum) E.θ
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
    (Lie.characterValue (pull W χ) (rationalCoeffEquiv Ω E.pin.torus.toGrp (lifted E ν)) : Ω) =
      diagramCharacterValue (W.d χ) (diagramExtensionPoints D.ξ ν) := by
  have h := DiagramReferenceRegular.pull D.quotientMap (W.d χ) ν
  refine Eq.trans ?_ h
  rw [← E.chart.hom_inv_id_assoc (D.quotientMap ≫ W.d χ)]
  unfold diagramCharacterValue
  erw [Lie.characterValue_comp]

include V in
/-- The twisted support formula is needed only on the image of the Levi
roots, even if the connected fixed group has additional roots. -/
theorem signed (h : E.Lift) (hs : DiagramTwistedSupportStatement) (ε : M.X →+ Additive Ωˣ)
    (hv : ∀ a χ, IsDiagramNorm Z a χ →
      diagramCharacterValue (W.d χ) (diagramExtensionPoints D.ξ ν) = ((ε χ).toMul : Ω))
    (i : M₀.datum.I) (j : J.I)
    (hi : ∀ y, M₀.datum.datum.root' i (δ y) = J.datum.root' j y) : C.SignedRoot ε j := by
  have hr := hs Ω _ E.pin h.σ E.θ E.based h.action (S₀) M₀.pin.isSplitTorus V.j
    V.inj V.image (lifted E ν)
  dsimp only at hr
  rw [h.group, Functor.mapIso_hom] at hr
  have hw := V.weight i
  erw [hr] at hw
  obtain ⟨b, ⟨ψ, hp, he⟩, hy⟩ := hw
  obtain ⟨a, rfl⟩ := W.e.indexEquiv.surjective b
  obtain ⟨χ, hn, -⟩ := DiagramAmbientRegular.existsUnique_norm Z a
  have hu : pull W χ = ψ := by
    have : (latticePairing E.pin.torus).IsPerfPair := E.pin.isSplitTorus.isPerfPair_latticePairing
    apply (LinearMap.IsPerfPair.bijective_left (latticePairing _)).injective
    exact LinearMap.ext fun x => (pair hn x).trans (hp x).symm
  subst ψ
  refine ⟨a, χ, hn, (hv a χ hn).symm.trans
    ((evaluate ν χ).symm.trans (he.trans (V.sign a))), ?_⟩
  apply LinearMap.ext
  intro y
  have ht := (LinearMap.congr_fun hy (δ y)).trans (hi y)
  rw [LinearMap.comp_apply, V.coord] at ht
  exact (W.e.root'_coweightEquiv a (C.g y)).symm.trans ht

end FixedLevi
end DiagramOriginalPinning.OrbitCoordinates
end Langlands.Endoscopy.Weighted
