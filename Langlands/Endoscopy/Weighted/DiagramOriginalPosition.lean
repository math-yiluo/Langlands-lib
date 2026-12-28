import Langlands.Endoscopy.Weighted.DiagramGroupRegularity

/-! # The based action on the original torus from the geometric pinning -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
attribute [local instance] twistedLeviTopology

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {T : TwistedLeviModel A U m}

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The original pinning in good position with the torus and parabolic,
preserved by the geometric twist. -/
structure DiagramOriginalPosition (T : TwistedLeviModel A U m) where
  pin : SplitPinning (baseChanged F Ω G)
  chart : (𝕋).obj D.T ≅ pin.torus
  torus : CommGroupScheme.groupHom chart.hom ≫ pin.inclusion = (𝔹).map D.t ≫ (𝔹).map m
  contained : Dynamic.parabolic pin.positiveGm ≤
    (SubgroupFunctor.range ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map T.p ≫
      T.ambient.genericIso.hom)).baseChange (algebraBaseMap F Ω)
  σ : pin.Iso pin
  group : σ.groupIso = (𝔹).mapIso T.pinning.θ.asIso

namespace DiagramOriginalPosition
variable (p : DiagramOriginalPosition T)
  (ha : m ≫ T.pinning.θ.asIso.hom = D.θ.asIso.hom ≫ m)

/-- The forward permutation of roots is the one induced by the pinned
isomorphism. The dual equivalence on cocharacters is contravariant. -/
theorem exists_action :
    ∃ θ : p.pin.rootDatum.Aut, θ.indexEquiv '' p.pin.base.support = p.pin.base.support ∧
      ∀ x, θ.coweightEquiv.symm x = x ≫ p.σ.torusIso.hom := by
  obtain ⟨e, -, he⟩ := exists_rootDatumEquiv_of_torusCompatibleIso
    p.pin.isConnectedReductive p.pin.isConnectedReductive p.pin.isSplitTorus p.pin.isSplitTorus
    p.pin.isMaximalTorus p.pin.isMaximalTorus p.σ.groupIso p.σ.torusIso p.σ.square
    p.pin.isRootDatum p.pin.isRootDatum
  have hidx (a : p.pin.rootIndex) : e.indexEquiv.symm a = p.σ.indexEquiv a := by
    apply p.pin.rootDatum.coroot.injective
    rw [← RootPairing.Hom.coroot_coweightMap_apply _ _ a e.toHom, he]
    exact p.σ.coroot_eq a
  refine ⟨e.symm, ?_, ?_⟩
  · ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      change e.indexEquiv.symm b ∈ _
      rw [hidx]
      exact (p.σ.simple_iff b).mp hb
    · intro ha
      refine ⟨e.indexEquiv a, ?_, e.indexEquiv.symm_apply_apply a⟩
      apply (p.σ.simple_iff _).mpr
      rw [← hidx, Equiv.symm_apply_apply]
      exact ha
  · intro x
    apply e.symm.coweightEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    change x = e.coweightEquiv.symm (x ≫ p.σ.torusIso.hom)
    rw [← he]
    exact (e.coweightEquiv.symm_apply_apply x).symm

local notation "α₀" => (Additive.ofMul (CategoryTheory.Functor.map (𝔹) D.α.asIso.hom) :
  CategoryTheory.Functor.obj (𝕋) D.T ⟶ CategoryTheory.Functor.obj (𝕋) D.T)

include ha in
theorem torus_action : p.σ.torusIso.hom ≫ p.chart.inv = p.chart.inv ≫ α₀ := by
  have : IsClosedImmersion p.pin.inclusion.hom.hom.left := p.pin.isMaximalTorus.2.1
  have : Mono p.pin.inclusion.hom.hom := Over.mono_of_mono_left _
  have h : p.chart.hom ≫ p.σ.torusIso.hom = α₀ ≫ p.chart.hom := by
    apply DiagramPinnedNormalizerProof.groupHom_injective
    apply FixedLeviCentralizerProof.cancel_mono_hom p.pin.inclusion
    change (CommGroupScheme.groupHom p.chart.hom ≫ CommGroupScheme.groupHom p.σ.torusIso.hom) ≫
      p.pin.inclusion = ((𝔹).map D.α.asIso.hom ≫ CommGroupScheme.groupHom p.chart.hom) ≫
        p.pin.inclusion
    rw [Category.assoc, ← p.σ.square, ← Category.assoc, p.torus, Category.assoc, p.group]
    change (𝔹).map D.t ≫ (𝔹).map m ≫ (𝔹).map T.pinning.θ.asIso.hom = _
    rw [← Functor.map_comp, ha, Functor.map_comp, ← Category.assoc, ← Functor.map_comp,
      D.restrict, Functor.map_comp, Category.assoc, Category.assoc, p.torus]
  erw [← cancel_epi p.chart.hom, ← Category.assoc, h, Category.assoc, p.chart.hom_inv_id,
    Category.comp_id, ← Category.assoc, p.chart.hom_inv_id, Category.id_comp]
  rfl

/-- The geometric position with its induced based action. -/
def original (ha : m ≫ T.pinning.θ.asIso.hom = D.θ.asIso.hom ≫ m) : DiagramOriginalPinning T where
  pin := p.pin
  chart := p.chart
  torus := p.torus
  contained := p.contained
  θ := p.exists_action.choose
  based := p.exists_action.choose_spec.1
  action x := by
    rw [p.exists_action.choose_spec.2, Category.assoc, p.torus_action ha, ← Category.assoc]
    rfl

def lift : (p.original ha).Lift where
  σ := p.σ
  group := p.group
  action := p.exists_action.choose_spec.2

end DiagramOriginalPosition
end Langlands.Endoscopy.Weighted
