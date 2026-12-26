import Langlands.Endoscopy.LieKernel.TwistDifferential
import Langlands.Endoscopy.TransferFactor.SplittingInvariant
import Langlands.Ngo.ToralCentralizer

/-! # Differentials of conjugating isomorphisms of tori

Let `G` be a group over a field `F`, `K` an algebraically closed extension of `F`, and `d` Galois
pinning data for `G`, with split torus `T̄` of `G_K`. An isomorphism `e : T̄ ≅ T_K` onto the base
change of a torus `i : T → G` is conjugating by `h ∈ G(K)` (`IsConjugatingIso`) when
`i(e(t̄)) = h t̄ h⁻¹` on `K`-points. This file shows that the identity then holds as an identity of
homomorphisms of group schemes over `K`: `i_K ∘ e = Int(h) ∘ incl`. Differentiating, the
differential of `i_K ∘ e` is `Ad(h)` applied to the toral vectors of the pinning. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor

open Langlands.GroupScheme Langlands.Endoscopy.LieKernel

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)

local instance conjugatingIso_baseChangeAffine (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom M.X.hom] : IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

local instance conjugatingIso_baseChangeFiniteType (M : GroupScheme (Spec (CommRingCat.of F)))
    [LocallyOfFiniteType M.X.hom] : LocallyOfFiniteType ((BC).obj M).X.hom := by
  change LocallyOfFiniteType (pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

local instance conjugatingIso_commBaseChangeAffine (M : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom M.toGrp.X.hom] :
    IsAffineHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj M).toGrp.X.hom := by
  change IsAffineHom (pullback.snd M.toGrp.X.hom (algebraBaseMap F K))
  infer_instance

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData F K G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {h : affinePoints G (CommAlgCat.of F K)}
  {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}

/-- **Conjugating isomorphisms as morphisms.** Over an algebraically closed field, a conjugating
isomorphism `e` of tori satisfies `i_K ∘ e = Int(h) ∘ incl` as homomorphisms of group schemes. -/
theorem IsConjugatingIso.hom_eq [IsAlgClosed K] (hc : IsConjugatingIso d i h e) :
    CommGroupScheme.groupHom e.hom ≫ (BC).map i =
      d.toSplitPinning.inclusion ≫
        (((BC).obj G).innerIso (Weighted.GeometricLie.sectionOver K h)).hom := by
  have hs := d.toSplitPinning.isSplitTorus.smooth
  have : IsReduced d.toSplitPinning.torus.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      d.toSplitPinning.torus.toGrp.X.hom
  apply hom_ext_of_basePoints
  intro p
  apply (basePoints F K G).injective
  rw [hc p, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_base,
    map_mul, map_mul, map_inv, basePoints_sectionOver]

/-- **Differentials of conjugating isomorphisms.** If `e` is conjugating by `h`, the differential
of `i_K ∘ e` sends a tangent vector `ξ` of the pinned torus to `Ad(h)` of its toral vector. -/
theorem IsConjugatingIso.targetMapLinear_eq [IsAlgClosed K] [IsAffineHom T.toGrp.X.hom]
    [IsAffineHom d.toSplitPinning.torus.toGrp.X.hom] (hc : IsConjugatingIso d i h e)
    (ξ : Additive (lieKernel d.toSplitPinning.torus.toGrp K)) :
    Lie.targetMapLinear ((BC).map i) K
        (Lie.targetMapLinear (CommGroupScheme.groupHom e.hom) K ξ) =
      adjoint ((BC).obj G) K
        (((BC).obj G).constantPoint (Weighted.GeometricLie.sectionOver K h) _)
        (Ngo.toralVector d.toSplitPinning ξ.toMul) := by
  have h1 := congrArg (fun f => Lie.targetMapLinear f K ξ) hc.hom_eq
  simp only [Lie.targetMapLinear_comp, LinearMap.comp_apply, Lie.targetMapLinear_innerIso] at h1
  exact h1.trans rfl

end Langlands.Endoscopy.TransferFactor
