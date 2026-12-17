import Langlands.Ngo.Endoscopy.Components
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.LinearAlgebra.RootDatumFaceTransport

/-! The Borel pair induced on the connected dual centralizer. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData

universe u

section Pinned

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

/-- The dynamic parabolic in the chamber of the positive roots of the pinning. -/
abbrev positiveBorelHom := Dynamic.Affine.parabolicHom p.positiveGm

theorem positiveBorelPair : IsBorelPair (positiveBorelHom p) p.inclusion := by
  have hB := Dynamic.Affine.isRepresentedBy_parabolicHom p.positiveGm
  have hT : (Dynamic.centralizer p.positiveGm).IsRepresentedBy p.inclusion := by
    let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
    refine ⟨Over.mono_of_mono_left _, ?_⟩
    rw [p.centralizer_positiveGm]
  exact ⟨(regularCocharacterBorel k G p.isConnectedReductive p.torus p.inclusion
    p.isSplitTorus p.isMaximalTorus).1 p.positiveCocharacter
    p.isGenericCocharacter_positiveCocharacter _ _ (Dynamic.Affine.isClosedSubgroup_parabolicHom _)
    hB, p.isMaximalTorus, Dynamic.centralizerToParabolic hB hT,
    Dynamic.centralizerToParabolic_comp hB hT⟩

theorem positiveBorel_range :
    SubgroupFunctor.range (positiveBorelHom p) = Dynamic.parabolic p.positiveGm :=
  (Dynamic.Affine.isRepresentedBy_parabolicHom p.positiveGm).2

end Pinned

section Dual

variable (D : BasedDatum.{0,0,0})

local notation "pin" => fun E => splitPinning (dualDatum E) ℂ

/-- The positive Borel of the pinned complex dual group. -/
abbrev dualBorelHom := positiveBorelHom (pin D)

theorem dualBorelPair : IsBorelPair (dualBorelHom D) (dualTorusInclusion D) :=
  positiveBorelPair (pin D)

theorem dualPositive_iff (a : D.I) :
    0 < latticePairing (Tk (X := D.Y) ℂ) (charOf ℂ (D.datum.coroot a))
      (pin D).positiveCocharacter ↔ D.base.flip.IsPos a := by
  have h := (pin D).latticePairing_root_positiveCocharacter_pos_iff a
  change 0 < latticePairing (Tk (X := D.Y) ℂ)
    ((chevDatum ℂ D.datum.flip).root a) (pin D).positiveCocharacter ↔ _ at h
  rw [chevDatum_root] at h
  exact h.trans (Langlands.LinearAlgebra.RootDatumFaceTransport.isPos_map_iff
    (chevDatumEquiv ℂ D.datum.flip) D.base.flip a)

variable (κ : DualTorus D) (b : (kappaRootDatum D κ).Base)

theorem dualBorel_restrict (hb : IsKappaBase D κ b) :
    SubgroupFunctor.range (dualBorelHom (kappaDatum D κ b)) =
      Dynamic.parabolic (CommGroupScheme.groupHom (pin D).positiveCocharacter ≫
        dualTorusInclusion (kappaDatum D κ b)) := by
  let H := kappaDatum D κ b
  let p := pin H
  refine (positiveBorel_range p).trans ?_
  apply ((regularCocharacterBorel ℂ _ p.isConnectedReductive p.torus p.inclusion
    p.isSplitTorus p.isMaximalTorus).2.1 p.positiveCocharacter (pin D).positiveCocharacter
      p.isGenericCocharacter_positiveCocharacter ?_).mpr
  · intro α hα
    rw [← p.isRootDatum.2.1] at hα
    obtain ⟨a, rfl⟩ := hα
    change KappaRoot D κ at a
    change 0 < latticePairing _ ((chevDatum ℂ H.datum.flip).root a)
      p.positiveCocharacter ↔ 0 < latticePairing _ ((chevDatum ℂ H.datum.flip).root a)
        (pin D).positiveCocharacter
    erw [chevDatum_root]
    exact (dualPositive_iff H a).trans (((hb a).2).trans (dualPositive_iff D a.val).symm)
  · intro α hα
    rw [← p.isRootDatum.2.1] at hα
    obtain ⟨a, rfl⟩ := hα
    change KappaRoot D κ at a
    change latticePairing _ ((chevDatum ℂ H.datum.flip).root a)
      (pin D).positiveCocharacter ≠ 0
    erw [chevDatum_root]
    have h := (pin D).latticePairing_root_positiveCocharacter_ne_zero a.val
    change latticePairing _ ((chevDatum ℂ D.datum.flip).root a.val)
      (pin D).positiveCocharacter ≠ 0 at h
    rw [chevDatum_root] at h
    exact h

/-- On every test scheme the Borel of the connected centralizer is the inverse
image of the ambient Borel under the neutral embedding. -/
theorem dualBorel_comap (hb : IsKappaBase D κ b)
    (i : complexDual (kappaDatum D κ b) ⟶ complexDual D)
    (hi : IsDualNeutralEmbedding D κ b i) :
    SubgroupFunctor.range (dualBorelHom (kappaDatum D κ b)) =
      (SubgroupFunctor.range (dualBorelHom D)).comap i := by
  have hclosed : IsClosedSubgroup i := by
    obtain ⟨_, C, j, _, hj, hs, ha, e, rfl⟩ := hi
    exact (IsClosedSubgroup.of_iso e).comp
      ((IdentityComponent.isClosedSubgroup_identityComponentι C).comp hj)
  erw [dualBorel_restrict D κ b hb,
    Dynamic.parabolic_eq_comap_of_isClosedSubgroup _ i hclosed, Category.assoc, hi.1]
  exact congrArg (SubgroupFunctor.comap i) (positiveBorel_range (pin D)).symm

end Dual

end Langlands.Ngo
