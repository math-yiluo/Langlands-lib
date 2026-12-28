import Langlands.Stabilization.Geometric.Descent.DerivedOrbit
import Langlands.Stabilization.Geometric.Descent.StableSliceLift

/-! # Comparing the two derived label maps through a common central extension -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G H Q : GlobalKGroup F} {M : CoefficientSystem.{0,0,0,0} F}
    {P : DerivedSystem M} {W : M.Resolved} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {A : DistributionBasis ζ S T}
    {h : G.toMultipleGroup.IsQuasiSplit} {hH : H.toMultipleGroup.IsQuasiSplit}
    {U : GeometricTests (globalCharacter H) S} {D : DistributionBasis (globalCharacter H) S U}

/-- One central datum downstairs and its lift. Both lifted settings in a
 comparison will use the same trivial-datum basis `D` upstairs. -/
structure DerivedLift (P : DerivedSystem M) (l : GlobalCentralExtension H G)
    (q : GlobalCentralExtension H Q) (hH : H.toMultipleGroup.IsQuasiSplit)
    (B : DerivedBasis A) (D : DistributionBasis (globalCharacter H) S U)
    (src : (⟨H, globalTorus H, globalCharacter H, S, U, D⟩ : GeometricSetting F) ∈ M.settings) where
  character : q.globalKernel.Character
  tests : GeometricTests character S
  basis : DistributionBasis character S tests
  transport : EllipticTransport M A basis
  identity : ∀ p, ζ.IsUnipotentPart S p → character.IsUnipotentPart S (transport.basis.part p)
  matching : DerivedMatching (P.basis ⟨_, src⟩ hH) (P.basis ⟨_, transport.tgt⟩ hH)
  aligned : matching.Aligned
  image : ∀ v ∈ B.image, v.comp transport.basis.test.symm.toLinearMap ∈
    (P.basis ⟨_, transport.tgt⟩ hH).image

namespace DerivedLift

variable {l : GlobalCentralExtension H G} {q : GlobalCentralExtension H Q} {B : DerivedBasis A}
    {src : (⟨H, globalTorus H, globalCharacter H, S, U, D⟩ : GeometricSetting F) ∈ M.settings}
    (L : DerivedLift P l q hH B D src)

def pair : DerivedPair P L.basis hH :=
  ⟨L.transport.tgt, U, D, src, L.matching, L.aligned⟩

def above (a : ↥B.labels) : ↥L.pair.fixed.labels := by
  let u := L.transport.basis.onUnipotents L.identity a.val
  have he : L.basis.stableUnip u = (B.vector a).val.comp
      L.transport.basis.test.symm.toLinearMap := by
    apply LinearMap.ext
    intro f
    obtain ⟨g, rfl⟩ := L.transport.basis.test.surjective f
    exact (L.transport.basis.onUnipotents_apply L.identity a.val g).trans
      (congrArg (B.vector a).val (L.transport.basis.test.symm_apply_apply g).symm)
  refine ⟨u, ?_⟩
  change L.basis.stableUnip u ∈ L.pair.fixed.image
  rw [he]
  exact L.image _ (B.vector a).property

/-- Take a lifted stable coordinate back to the common plain basis. -/
def plain (a : ↥B.labels) : ↥L.pair.plain.labels := L.pair.bijection.symm (L.above a)

theorem eval (a : ↥B.labels) (f : U.space) (g : T.space)
    (hf : L.pair.fixed.sameGerm L.matching.plain f (L.transport.basis.test g)) :
    D.stableUnip (L.plain a).val f = A.stableUnip a.val g := by
  have he : L.pair.bijection (L.plain a) = L.above a := L.pair.bijection.apply_symm_apply _
  exact ((L.matching.labels_iff L.aligned (L.plain a) _).mp he f _ hf).trans
    (L.transport.basis.onUnipotents_apply L.identity a.val g)

theorem compare (h : G.toMultipleGroup.IsQuasiSplit) (ht : InvariantLeviTransportStatement)
    (hl : L.transport.HasLeviExpansion l W.b) (hc : L.pair.Compares W) (a : ↥B.labels) :
    (L.transport.left W.b).bEll h a.val.val =
      (L.pair.plainC W).bEll hH (L.plain a).val.val := by
  have he : L.pair.bijection (L.plain a) = L.above a := L.pair.bijection.apply_symm_apply _
  have hb := hc (L.plain a)
  rw [he] at hb
  exact (L.transport.stable_unip hl ht W.solves h a.val).trans hb.symm

end DerivedLift

namespace DerivedPair

/-- The two pullbacks by a common extension and compatibility of all three
 derived germ correspondences on tests. -/
structure Extension (J : DerivedPair P A h) where
  H : GlobalKGroup F
  l : GlobalCentralExtension H G
  Q : GlobalKGroup F
  q : GlobalCentralExtension H Q
  quasi : H.toMultipleGroup.IsQuasiSplit
  tests : GeometricTests (globalCharacter H) S
  basis : DistributionBasis (globalCharacter H) S tests
  src : (⟨H, globalTorus H, globalCharacter H, S, tests, basis⟩ : GeometricSetting F) ∈ M.settings
  left : DerivedLift P l l quasi J.plain basis src
  right : DerivedLift P l q quasi J.fixed basis src
  germs : ∀ f : tests.space, ∃ t u,
    J.fixed.sameGerm J.matching.plain t u ∧
    left.pair.fixed.sameGerm left.matching.plain f (left.transport.basis.test t) ∧
    right.pair.fixed.sameGerm right.matching.plain f (right.transport.basis.test u)

namespace Extension

variable {J : DerivedPair P A h} (L : J.Extension)

theorem common (a : ↥J.plain.labels) :
    (L.left.plain a).val = (L.right.plain (J.bijection a)).val := by
  apply L.basis.stableUnip.injective
  apply LinearMap.ext
  intro f
  obtain ⟨t, u, htu, ht, hu⟩ := L.germs f
  exact (L.left.eval a f t ht).trans (((J.matching.labels_iff J.aligned a (J.bijection a)).mp
    rfl t u htu).trans (L.right.eval (J.bijection a) f u hu).symm)

/-- Deduce (2.12) from the two comparisons upstairs and invariant Levi
 transport. No choice of a correspondence of the upstairs labels is needed. -/
theorem compares (ht : InvariantLeviTransportStatement)
    (hl : L.left.transport.HasLeviExpansion L.l W.b)
    (hr : L.right.transport.HasLeviExpansion L.l W.b)
    (h₁ : L.left.pair.Compares W) (h₂ : L.right.pair.Compares W) : J.Compares W := by
  intro a
  refine (L.left.compare h ht hl h₁ a).trans (Eq.trans ?_
    (L.right.compare h ht hr h₂ (J.bijection a)).symm)
  exact congrArg (fun b : ↥L.basis.Δunip => (L.left.pair.plainC W).bEll L.quasi b.val) (L.common a)

end Extension
end DerivedPair
end Langlands.Stabilization.Geometric.Descent
