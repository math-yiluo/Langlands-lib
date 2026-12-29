import Langlands.Stabilization.Geometric.UnipotentHeckeProducts
import Langlands.Stabilization.Geometric.UnipotentIdentityProjection

/-! # Detection of every added index by matching Hecke pairs -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open Langlands.Stabilization.Geometric.Descent PlaceProjection OrbitalLift
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}

namespace GlobalCentralTorus.UnramifiedProduct.Indexed

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {P : GlobalCentralTorus.UnramifiedProduct D E} (I : P.Indexed)
    (hs : finiteHecke ζ (W \ V) ≤ P.tests)

/-- Restriction of the bounded orbital measures to the finite Hecke space. -/
def heckeOrbital (P : GlobalCentralTorus.UnramifiedProduct D E)
    (hs : finiteHecke ζ (W \ V) ≤ P.tests) (k : Z.unramifiedClasses V W) :
    finiteHecke ζ (W \ V) →ₗ[ℂ] ℂ := (P.orbital k).comp (Submodule.inclusion hs)

theorem detects (hi : LinearIndependent ℂ (heckeOrbital P hs)) (l : I.Stable)
    (hl : ∃ g, I.stableOrbital l g ≠ 0) :
    ∃ g : finiteHecke ζ (W \ V), I.stableOrbital l (Submodule.inclusion hs g) ≠ 0 := by
  by_contra! hz
  have he : Finsupp.linearCombination ℂ (heckeOrbital P hs) (I.transferRow l) = 0 := by
    ext g
    have h := hz g
    rw [I.transfer_law,Finsupp.sum] at h
    rw [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply]
    exact h
  have hr : I.transferRow l = 0 := hi (he.trans (map_zero _).symm)
  obtain ⟨g,hg⟩ := hl
  exact hg (by rw [I.transfer_law,hr]; simp)

end GlobalCentralTorus.UnramifiedProduct.Indexed

open GlobalCentralTorus.UnramifiedProduct.Indexed

namespace CoefficientSystem.Resolved.RawFamilies

variable {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {A : CoefficientCase.{0,0,0,0} F} {Y : A.Enlargement W}
    (H : X.RawFamilies) (ha : A ∈ X.cases) (hc : ConjugacyMeasureStatement.{0})
    (hs : finiteHecke A.ζ (W \ A.V) ≤ Y.P.tests)
    (m : ∀ k, MeasuredClass k (heckeOrbital Y.P hs k))

include H ha hc m in
theorem heckeIndependent : LinearIndependent ℂ (heckeOrbital Y.P hs) := by
  exact (H.source ha).independent hc (fun v => (Finset.mem_sdiff.mp v.property).2)
    Y.P.stabilizer le_rfl (heckeOrbital Y.P hs) m

include H ha hc m in
theorem heckeDetection (ho : Y.OrdinaryProducts) (d : A.D.ΔE) (l : Y.I.Stable) :
    ∃ g : finiteHecke A.ζ (W \ A.V), Y.I.stableOrbital l (Submodule.inclusion hs g) ≠ 0 := by
  have hi := (H.source ha).independent hc (fun v => (Finset.mem_sdiff.mp v.property).2)
    Y.P.stabilizer hs Y.P.orbital m
  exact Y.I.detects hs (H.heckeIndependent ha hc hs m) l (ho.stable_ne_zero hi d l)

end CoefficientSystem.Resolved.RawFamilies

namespace RealizedTransfer.Level

variable {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c} {B : A.Level E}
    (P : GlobalCentralTorus.UnramifiedProduct D E) (Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis)
    (H : A.data.Hypotheses) (hs : finiteHecke ζ (W \ V) ≤ P.tests)
    (ht : finiteHecke A.setup.targetCharacter (W \ V) ≤ Q.tests)

include H hs ht in
theorem source_hecke :
    (insertedPairs P Q).map (P.tests.subtype.comp (LinearMap.fst ℂ P.tests Q.tests)) =
      finiteHecke ζ (W \ V) := by
  rw [insertedPairs_source P Q H hs ht]
  exact LocalLabels.insertedHecke_eq _ _ (fun w hw => (Finset.mem_sdiff.mp hw).2 (T.arch w))
    fun p hp => (A.data.sourceGood p (fun e => (Finset.mem_sdiff.mp hp).2 (A.good e))).1

include H ht in
theorem normalized_pair (I : P.Indexed) (l : I.Stable)
    (hl : ∃ g : finiteHecke ζ (W \ V), I.stableOrbital l (Submodule.inclusion hs g) ≠ 0) :
    ∃ t ∈ insertedPairs P Q, I.stableOrbital l t.1 = 1 := by
  obtain ⟨g,hg⟩ := hl
  have hm := (source_hecke P Q H hs ht).ge g.property
  obtain ⟨t,ht',he⟩ := hm
  have he' : t.1 = Submodule.inclusion hs g := Subtype.ext he
  let a := I.stableOrbital l t.1
  have hn : a ≠ 0 := by unfold a; rwa [he']
  refine ⟨a⁻¹ • t,Submodule.smul_mem _ _ ht',?_⟩
  change I.stableOrbital l (a⁻¹ • t.1) = 1
  rw [map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ hn

end RealizedTransfer.Level
end Langlands.Stabilization.Geometric
