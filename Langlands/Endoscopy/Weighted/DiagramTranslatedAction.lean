import Langlands.Endoscopy.Weighted.DiagramReferencePairs
import Langlands.Endoscopy.Weighted.DiagramTwistedSupport
import Langlands.GroupScheme.IntegralModel.TorusModelPowerIntegrality

/-! # Twisted tangent weights and regularity on the original torus -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

attribute [local instance] twistedLeviTopology

universe v w z

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {iM : D.G ⟶ G} {T : TwistedLeviModel A U iM}
  {H : Type z} [Group H] [TopologicalSpace H] {r : rationalPoints G →* H} {j : Y → H}
  {Q : DiagramUnramified O ε} {P : CentralizerPoint T r j}

local notation "Ω" => SeparableClosure F
local notation "β" => algebraBaseMap F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramOriginalPinning
open DiagramOriginalDirection RealTorusSpace
open scoped Classical
attribute [local instance] affineEndo finiteEndo finiteAmbient
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "W₀" => CategoryTheory.Functor.obj (𝕋) Q.torus.W
local notation "T₀" => CategoryTheory.Functor.obj (𝕋) D.T

variable (E : DiagramOriginalPinning T)

local instance affinePin : IsAffineHom E.pin.torus.X.hom :=
  E.pin.isMaximalTorus.1.isConnectedReductive_of_fieldSplitting.isAffineHom

/-- Compatibility with the original geometric pinned group automorphism. -/
structure Lift where
  σ : E.pin.Iso E.pin
  group : σ.groupIso = (𝔹).mapIso T.pinning.θ.asIso
  action : ∀ x, E.θ.coweightEquiv.symm x = x ≫ σ.torusIso.hom

/-- Translate the pinned action by the given torus point. -/
def translate (ν : affinePoints D.T.toGrp 𝔸) : baseChanged F Ω G ⟶ baseChanged F Ω G :=
  (𝔹).map T.pinning.θ.asIso.hom ≫ (((𝔹).obj G).innerIso
    (rationalPoints.map E.pin.inclusion (rationalPoints.map (CommGroupScheme.groupHom E.chart.hom)
      ((baseChangeCoeffEquiv F Ω D.T.toGrp).symm ν)))).hom

/-- For each torus lift of a conjugate of the target, every fixed tangent
vector belongs to the Lie algebra of the original torus. -/
def ToralRegular (gamma : D.H.affinePoints 𝔸) : Prop :=
  ∀ (ν : affinePoints D.T.toGrp 𝔸) (r : D.H.affinePoints 𝔸),
    gamma = MulAut.conj r (affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ ν)) →
    ∀ x, Lie.targetMapLinear (E.translate ν) Ω x = x →
      x ∈ LinearMap.range (Lie.targetMapLinear E.pin.inclusion Ω)

variable (Q)

def fixedMap : (W₀) ⟶ E.pin.torus :=
  Additive.ofMul ((𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom) ≫ E.chart.hom

private abbrev initBase (Q : DiagramUnramified O ε) := (firstPin Q).base
local notation "g₀" => DiagramReferenceCoordinates.fixed (E.refCoords Q (initBase Q)) Q

theorem fixedMap_eq : cocharacterMapInt (E.fixedMap Q) = (g₀) := by
  symm
  apply LinearMap.ext
  intro y
  refine (E.coord_chart _).trans ?_
  change E.coord (E.coord.symm (diagramPush
    ((𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom) y)) ≫ E.chart.hom = _
  rw [LinearEquiv.apply_symm_apply]
  exact Category.assoc _ _ _

local notation "i₀" => CommGroupScheme.groupHom (E.fixedMap Q) ≫ E.pin.inclusion

variable {E} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

private theorem linear_zero {k A B : Type} [Field k] [AddCommGroup A] [AddCommGroup B]
    [Module k A] [Module k B] (f : A →ₗ[k] B) : f 0 = 0 := map_zero f

theorem ToralRegular.empty (h : E.ToralRegular gamma) (ν : affinePoints D.T.toGrp 𝔸)
    (r : D.H.affinePoints 𝔸)
    (hr : gamma = MulAut.conj r (affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ ν))) :
    diagramFixedWeights (i₀) (E.translate ν) = ∅ := by
  have ht := E.pin.isMaximalTorus.1.isConnectedReductive_of_fieldSplitting
  have := ht.smooth
  let := ht.isAffineHom
  have : IsClosedImmersion E.pin.inclusion.hom.hom.left := E.pin.isMaximalTorus.2.1
  have : Mono E.pin.inclusion.hom.hom := Over.mono_of_mono_left _
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨χ, ⟨hχ, x, hx, hw, hf⟩, rfl⟩
  obtain ⟨y, rfl⟩ := h ν r hr x hf
  have hy := (lieKernelHomLinear_mem_weightSpace_iff E.pin.inclusion
    (CommGroupScheme.groupHom (E.fixedMap Q)) χ y).mp hw
  have hroot : χ ∈ roots (CommGroupScheme.groupHom (E.fixedMap Q)) := by
    refine ⟨hχ, fun hz => hx ?_⟩
    rw [hz, Submodule.mem_bot] at hy
    rw [hy]
    exact linear_zero (Lie.targetMapLinear E.pin.inclusion Ω)
  rw [roots_eq_empty_of_isCommMonObj (G := E.pin.torus.toGrp)
    (GaloisPinningData.isSplitTorus_separableClosure _ Q.torus.maximal.1)] at hroot
  exact hroot

variable (E)

def active (ν : affinePoints D.T.toGrp 𝔸) (a : E.datum.I) : Prop :=
  ∃ χ : characterLattice (T₀),
    (∀ x, latticePairing _ χ (E.coord x) = diagramRootSum (D := E.datum) E.θ
      (Function.minimalPeriod E.θ.indexEquiv a) a x) ∧
    diagramCharacterValue χ ν =
      if ∃ b, ∀ y, E.datum.datum.root' a ((g₀) y) = 2 * E.datum.datum.root' b ((g₀) y)
      then -1 else 1

private theorem pairing (χ : characterLattice E.pin.torus) (x : E.datum.Y) :
    latticePairing _ (E.chart.hom ≫ χ) (E.coord x) = latticePairing _ χ x := by
  rw [latticePairing_apply, latticePairing_apply, ← Category.assoc, ← E.coord_chart]

private theorem value (χ : characterLattice E.pin.torus) (ν : affinePoints D.T.toGrp 𝔸) :
    diagramCharacterValue (E.chart.hom ≫ χ) ν =
    (Lie.characterValue χ (rationalCoeffEquiv Ω E.pin.torus.toGrp
      (rationalPoints.map (CommGroupScheme.groupHom E.chart.hom)
        ((baseChangeCoeffEquiv F Ω D.T.toGrp).symm ν))) : Ω) := by
  unfold diagramCharacterValue
  erw [Lie.characterValue_comp]

variable {E}

theorem Lift.support (L : E.Lift) (hs : DiagramTwistedSupportStatement)
    (ν : affinePoints D.T.toGrp 𝔸) : diagramFixedWeights (i₀) (E.translate ν) =
      (fun a => (E.datum.datum.root' a).comp (g₀)) '' {a | E.active Q ν a} := by
  let c := Classical.choice (diagramUnramifiedCoordinates Q (E.refCoords Q (initBase Q)))
  have h := hs Ω _ E.pin L.σ E.θ E.based L.action (W₀)
    (GaloisPinningData.isSplitTorus_separableClosure _ Q.torus.maximal.1) (E.fixedMap Q)
    (by rw [E.fixedMap_eq]; exact c.injective) (by rw [E.fixedMap_eq]; exact c.image)
    (rationalPoints.map (CommGroupScheme.groupHom E.chart.hom)
      ((baseChangeCoeffEquiv F Ω D.T.toGrp).symm ν))
  dsimp only at h
  rw [L.group, Functor.mapIso_hom, E.fixedMap_eq] at h
  refine h.trans ?_
  apply congrArg (Set.image _)
  ext a
  constructor
  · rintro ⟨χ, hχ, hv⟩
    exact ⟨E.chart.hom ≫ χ, fun x => (E.pairing χ x).trans (hχ x), (E.value χ ν).trans hv⟩
  · rintro ⟨χ, hχ, hv⟩
    let ψ := E.chart.inv ≫ χ
    have he : E.chart.hom ≫ ψ = χ := E.chart.hom_inv_id_assoc _
    rw [← he] at hχ hv
    exact ⟨ψ, fun x => (E.pairing ψ x).symm.trans (hχ x), (E.value ψ ν).symm.trans hv⟩

variable {Q} (V : DiagramOriginalDirection Q P)

/-- The signed chart test from geometric tangent support and toral regularity. -/
theorem Lift.signed (L : E.Lift) (hs : DiagramTwistedSupportStatement) (hr : E.ToralRegular gamma)
    (hc : Set.range (V.targetPinned V.secondPin.base).datum.datum.root' =
      diagramFixedWeights (i₀) (E.translate Q.coordinate.ν)) :
    E.Signed (V.targetPinned V.secondPin.base).datum (g₀) Q.coordinate.ν gamma := by
  refine ⟨hc.trans (L.support Q hs Q.coordinate.ν), ?_⟩
  intro u r h a χ hχ hv
  obtain ⟨ν, rfl⟩ := D.quotient.1 u
  have hit : E.active Q ν a :=
    ⟨D.quotientMap ≫ χ, hχ, (DiagramReferenceRegular.pull D.quotientMap χ ν).trans hv⟩
  have hem := hr.empty Q ν r h
  rw [L.support Q hs ν] at hem
  exact Set.notMem_empty _ (hem ▸
    (show (E.datum.datum.root' a).comp (g₀) ∈
      (fun b => (E.datum.datum.root' b).comp (g₀)) '' {b | E.active Q ν b} from ⟨a, hit, rfl⟩))

end DiagramOriginalPinning
end Langlands.Endoscopy.Weighted
