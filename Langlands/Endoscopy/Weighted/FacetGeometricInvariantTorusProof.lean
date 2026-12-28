import Langlands.Endoscopy.Weighted.FacetInvariantPoints
import Langlands.Endoscopy.Weighted.FacetInvariantWeights
import Langlands.Endoscopy.Weighted.FacetTorusFrobeniusDescent
import Langlands.Endoscopy.Weighted.FacetGeometricFixer
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Dynamic.PresentationComparison

/-! # The split torus of invariant directions in a descended grading -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open scoped CategoryTheory.MonObj GeometricLie RationalLie GroupScheme.Lie.FieldLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

namespace InvariantTorus
open GeometricFixer

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W} {M : Residual t v}
  (L : M.Grading) (Γ : GeometricGrading t v w)
  {S : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "kbar" => AlgebraicClosure k
local notation "bK" => algebraBaseMap k kbar
local notation "bc" => GroupScheme.baseChange bK
local notation "bcC" => CommGroupScheme.baseChange bK
local notation "β" G => Lie.affineBaseChangeEquiv k kbar G kbar

/-- Compute the point transfer for a map to the geometric extension of the fixed group. -/
theorem transfer (ψ : (bc).obj L.G ≅ (bc).obj Γ.S.G)
    (a : (bcC).obj S ⟶ Γ.S.p.toSplitPinning.torus)
    (f : (bc).obj S.toGrp ⟶ (bc).obj L.C)
    (he : f ≫ (bc).map L.j ≫ ψ.hom = CommGroupScheme.groupHom a ≫ Γ.S.p.toSplitPinning.inclusion)
    (z : GeometricLie.Points kbar S.toGrp) :
    pointTransfer L Γ ψ ((β L.C) ((β S.toGrp).symm z ≫ f.hom.hom) ≫ L.j.hom.hom) =
      Γ.S.point (imagePoint Γ.S a z) := by
  rw [pointTransfer_apply, ← affineBaseChangeEquiv_comp_baseChange k kbar L.j,
    MulEquiv.symm_apply_apply, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
    ← Grp.comp_hom_hom, he]
  unfold SplitChart.point imagePoint
  rw [Grp.comp_hom_hom, Category.assoc]

/-- Descend the embedding, using the full fixed group before passing to its identity component. -/
theorem descend (ψ : (bc).obj L.G ≅ (bc).obj Γ.S.G) (ψC : (bc).obj L.C ≅ Γ.C)
    (hj : (bc).map L.j ≫ ψ.hom = ψC.hom ≫ Γ.j)
    (hF : ∀ z : GeometricLie.Points kbar L.G, pointTransfer L Γ ψ (arithmeticFrobenius k • z) =
      Γ.twistPoints (arithmeticFrobenius k • pointTransfer L Γ ψ z))
    (hS : IsSplitTorus S.toGrp) (a : (bcC).obj S ⟶ Γ.S.p.toSplitPinning.torus)
    (ha : IsClosedSubgroup (CommGroupScheme.groupHom a))
    (h : ∀ z : GeometricLie.Points kbar S.toGrp,
      Γ.S.autPoints Γ.θ (Γ.S.point (imagePoint Γ.S a z)) = Γ.S.point (imagePoint Γ.S a z) ∧
      Γ.twistPoints (arithmeticFrobenius k • Γ.S.point (imagePoint Γ.S a z)) =
        Γ.S.point (imagePoint Γ.S a (arithmeticFrobenius k • z))) :
    ∃ s : S.toGrp ⟶ identityComponent L.C, IsSplitSubtorus s ∧
      (bc).map (s ≫ identityComponentι L.C ≫ L.j) ≫ ψ.hom =
        CommGroupScheme.groupHom a ≫ Γ.S.p.toSplitPinning.inclusion := by
  obtain ⟨c, hc⟩ := factor Γ (S := S) _ (fixed Γ hS a (fun z => (h z).1))
  let f := c ≫ ψC.inv
  have he : f ≫ (bc).map L.j ≫ ψ.hom = CommGroupScheme.groupHom a ≫ Γ.S.p.toSplitPinning.inclusion := by
    unfold f
    rw [hj, Category.assoc, Iso.inv_hom_id_assoc, hc]
  have hf : IsClosedSubgroup f := by
    apply IsClosedSubgroup.of_comp ((L.closed.baseChange bK).comp_iso ψ)
    rw [he]
    exact ha.comp Γ.S.p.toSplitPinning.isMaximalTorus.2.1
  have hfr (z : GeometricLie.Points kbar S.toGrp) :
      (β L.C) ((β S.toGrp).symm (arithmeticFrobenius k • z) ≫ f.hom.hom) =
        arithmeticFrobenius k • (β L.C) ((β S.toGrp).symm z ≫ f.hom.hom) := by
    apply comp_j_injective L
    apply pointTransfer_injective L Γ ψ
    dsimp only
    rw [← frobenius_comp, hF, transfer L Γ ψ a f he, transfer L Γ ψ a f he, (h z).2]
  obtain ⟨g, hg, hg'⟩ := splitTorusHom_descent hS f hf hfr
  have : ConnectedSpace S.toGrp.X.left := hS.connectedSpace
  obtain ⟨s, hs, _⟩ := IdentityComponent.existsUnique_factor L.C g
  refine ⟨s, ⟨hS, IsClosedSubgroup.of_comp (IdentityComponent.isClosedSubgroup_identityComponentι L.C)
    (by rw [hs]; exact hg)⟩, ?_⟩
  rw [← Category.assoc, hs, Functor.map_comp, hg', Category.assoc, he]

/-- Compose a geometric cocharacter of the source torus with the embedding.
Its pairings are constant on tame orbits. -/
theorem direction (a : (bcC).obj S ⟶ Γ.S.p.toSplitPinning.torus)
    (q : D.X →ₗ[ℤ] characterLattice S) (hq : ∀ τ χ, q (t.weight τ χ) = q χ)
    (ha : ∀ χ, a ≫ Γ.S.L.weight χ = characterLattice.baseChange bK S (q χ))
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ S.toGrp) :
    ∃ (nu : cocharacterLattice Γ.S.p.toSplitPinning.torus) (ℓ : D.X →ₗ[ℤ] ℤ),
      CommGroupScheme.groupHom nu = Dynamic.baseChangeCocharacter bK ν ≫ CommGroupScheme.groupHom a ∧
      (∀ τ χ, ℓ (t.weight τ χ) = ℓ χ) ∧ (∀ χ, latticePairing _ (Γ.S.L.weight χ) nu = ℓ χ) := by
  let u : cocharacterLattice ((bcC).obj S) := Additive.ofMul (Dynamic.baseChangeCocharacter bK ν)
  let nu : cocharacterLattice Γ.S.p.toSplitPinning.torus := u ≫ a
  let ℓ := ((latticePairing Γ.S.p.toSplitPinning.torus).flip nu).comp Γ.S.L.weight.toLinearMap
  refine ⟨nu, ℓ, rfl, ?_, fun _ => rfl⟩
  intro τ χ
  change latticePairing _ (Γ.S.L.weight (t.weight τ χ)) (u ≫ a) =
    latticePairing _ (Γ.S.L.weight χ) (u ≫ a)
  rw [latticePairing_apply, latticePairing_apply, Category.assoc, Category.assoc, ha, ha, hq]

end InvariantTorus

/-- The identity component of the residual fixed group contains the split torus
of the invariant rank with the prescribed weight tests on each graded piece. -/
theorem geometricInvariantTorus : GeometricInvariantTorusStatement.{i,x,y,r} := by
  intro D W R k _ _ t v w Γ hΓ M L hL
  obtain ⟨ψ, ψC, _, hLie, hj, hF⟩ := hL
  obtain ⟨S, q, hsurj, hq, I, hI, e, hrank⟩ := InvariantTorus.exists_quotient t
  have hS : IsSplitTorus S.toGrp := ⟨I, hI, e⟩
  obtain ⟨a, hclosed, ha⟩ := InvariantTorus.realize Γ.S hS q hsurj
  obtain ⟨s, hs, he⟩ := InvariantTorus.descend L Γ ψ ψC hj hF hS a hclosed
    (InvariantTorus.actions Γ hΓ a q hq ha)
  refine ⟨S, s, hs, ⟨I, hI, e, hrank⟩, ?_⟩
  intro ν
  obtain ⟨nu, ℓ, hnu, hℓ, hn⟩ := InvariantTorus.direction Γ a q hq ha ν
  refine ⟨ℓ, hℓ, InvariantWeights.comparison L Γ ψ hLie _ nu ?_ ℓ hn⟩
  rw [Dynamic.baseChangeCocharacter_comp_hom, Category.assoc, he, hnu, Category.assoc]

end Langlands.Endoscopy.Weighted.Facet
