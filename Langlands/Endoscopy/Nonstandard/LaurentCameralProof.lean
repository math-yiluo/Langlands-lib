import Langlands.Endoscopy.Nonstandard.LaurentHalfReduction
import Langlands.Endoscopy.Nonstandard.PairedFrameProof
import Langlands.Endoscopy.Weighted.ToralOrbit
import Langlands.Ngo.CameralLatticeProof
import Langlands.Ngo.CameralTorusProof
import Langlands.Ngo.Nonstandard.TorusRealizationProof

/-! # The torus of a Laurent chart in cameral coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme
open scoped ValuativeRel _root_.CategoryTheory.MonObj
open ToralTwist ToralTwist.CameralTorus

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra laurentSepAlgebra
attribute [local instance] finite_weylGroup

namespace LaurentCameral

section Descent

variable {F : Type} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
  {X : Type} [AddCommGroup X]
local notation "Ω" => SeparableClosure F
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

open private Langlands.Ngo.Nonstandard.exists_torusHom from Langlands.Ngo.Nonstandard.TorusRealizationProof

private theorem hom_of_action (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (e : X ≃ₗ[ℤ] geometricCharacters T) (d : X ≃ₗ[ℤ] geometricCharacters U)
    (h : ∀ τ, latticeAction e τ = latticeAction d τ) :
    ∃ f : T ⟶ U, ∀ x, (BC).map f ≫ d x = e x := by
  let g := d.symm.trans e
  have hg : ∀ (τ : Ω ≃ₐ[F] Ω) χ, g.toLinearMap (characterLattice.galoisRepresentation F Ω U τ χ) =
      characterLattice.galoisRepresentation F Ω T τ (g.toLinearMap χ) := by
    intro τ χ
    obtain ⟨x, rfl⟩ := d.surjective χ
    change e (latticeAction d τ x) = characterLattice.galoisRepresentation F Ω T τ (e (d.symm (d x)))
    rw [← h, LinearEquiv.symm_apply_apply]
    exact e.apply_symm_apply _
  obtain ⟨f, hf⟩ := Langlands.Ngo.Nonstandard.exists_torusHom hT hU g.toLinearMap hg
  exact ⟨f, fun x => (hf (d x)).trans (congrArg e (d.symm_apply_apply x))⟩

theorem iso_of_action (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (e : X ≃ₗ[ℤ] geometricCharacters T) (d : X ≃ₗ[ℤ] geometricCharacters U)
    (h : ∀ τ, latticeAction e τ = latticeAction d τ) :
    ∃ φ : T ≅ U, d = e.trans (chartPullback ((BC).mapIso φ.symm)) := by
  obtain ⟨f, hf⟩ := hom_of_action hT hU e d h
  obtain ⟨g, hg⟩ := hom_of_action hU hT d e (fun τ => (h τ).symm)
  refine ⟨⟨f, g, ?_, ?_⟩, LinearEquiv.ext (fun x => (hg x).symm)⟩
  · apply torusHom_ext hT hT
    intro χ
    obtain ⟨x, rfl⟩ := e.surjective χ
    rw [Functor.map_comp, Category.assoc, hg, hf, (BC).map_id, Category.id_comp]
  · apply torusHom_ext hU hU
    intro χ
    obtain ⟨x, rfl⟩ := d.surjective χ
    rw [Functor.map_comp, Category.assoc, hf, hg, (BC).map_id, Category.id_comp]

end Descent

/-- Character descent for one automorphism and one translation of the pointing. -/
theorem galois_char_of_move {k F : Type} [Field k] [Field F] {D : BasedDatum.{0,0,0}}
    {Γ : Type} [Group Γ] {S : Scheme.{0}} {P : EtaleRightTorsor S Γ}
    {f : S ⟶ Spec (CommRingCat.of k)} {σ : Γ →* D.datum.Aut} {M : ToralTwist f P σ}
    {W : M.Weyl} {r : Spec (CommRingCat.of F) ⟶ S}
    {c : Over.mk r ⟶ M.base.bundle} (J : CameralTorus W c)
    {K : Type} [Field K] [Algebra F K]
    (s : P.F.obj (op ((Over.map r).obj (Over.mk (algebraBaseMap F K)))))
    (x : LiftOver c (Over.mk (algebraBaseMap F K))) (L : J.LatticeChart (algebraBaseMap F K) s x)
    (τ : K ≃ₐ[F] K) (v : D.datum.weylGroup ⋊[weylAction σ] Γ)
    (hs : P.F.map ((Over.map r).map (fieldMap τ)).op s =
      P.act s (LocallyConstant.const _ v.right))
    (hx : (Over.map r).map (fieldMap τ) ≫ x.val = (W.moveLift s x v).val)
    (χ : D.X) : characterLattice.galoisRepresentation F K J.group τ (L.char χ) =
        L.char ((weylLift σ v).weightEquiv χ) := by
  have hl : restrictLift (fieldMap τ) x = W.moveLift s x v := Subtype.ext hx
  apply characterLattice.ext_points
  intro U y
  rw [characterLattice.galoisRepresentation_points, L.char_eval, L.char_eval,
    coordinate_descent, hs, hl]
  exact J.coordinate_change s x v _ _ χ

section Lift

variable {k : Type} [Field k] {D : BasedDatum.{0,0,0}}
local notation "F" => LaurentSeries k
local notation "K" => SeparableClosure (LaurentSeries k)
local notation "r" => laurentPoint k

theorem toral_lift (X : ToralPoint D K) (τ : K ≃ₐ[F] K) (a w : D.datum.Aut)
    (h : ∀ χ, X (w.weightEquiv (a.weightEquiv χ)) = τ (X χ)) :
    (geometricGalois r τ ≫ toralPointMorphism X) ≫
        (Over.pullback (Spec.algebraMap k ↥𝒪[F])).map (toralSpaceTransport k D.datum a).asIso.hom =
      toralPointMorphism X ≫ (Over.pullback (Spec.algebraMap k ↥𝒪[F])).map
        (toralSpaceTransport k D.datum w⁻¹).asIso.hom := by
  let t : K →ₐ[k] K :=
    { τ.toRingHom with commutes' := fun x => τ.commutes (algebraMap ↥𝒪[F] F (algebraMap k ↥𝒪[F] x)) }
  have ht : (t.comp (toralPointAlgHom X)).comp (Langlands.Ngo.toralTransport k D.datum a⁻¹) =
      (toralPointAlgHom X).comp (Langlands.Ngo.toralTransport k D.datum w) := by
    apply toralAlgHom_ext
    intro χ
    simp only [AlgHom.comp_apply, toralTransport_linear, toralPointAlgHom_linear]
    change τ (X (a.weightEquiv.symm χ)) = _
    rw [← h, LinearEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, Limits.pullback.lift_fst]
    rw [← Category.assoc (toralPointMorphism X).left, toralPointMorphism_fst,
      ← Category.assoc (toralPointMorphism X).left, toralPointMorphism_fst,
      toralSpaceTransport_hom, toralSpaceTransport_hom, inv_inv]
    change Spec.map (CommRingCat.ofHom t.toRingHom) ≫ Spec.map _ ≫
      Spec.map (CommRingCat.ofHom (Langlands.Ngo.toralTransport k D.datum a⁻¹).toRingHom) =
        Spec.map _ ≫ Spec.map (CommRingCat.ofHom (Langlands.Ngo.toralTransport k D.datum w).toRingHom)
    rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom φ))) ht
  · simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, Limits.pullback.lift_snd,
      toralPointMorphism_snd]
    exact Over.w (geometricGalois r τ)

end Lift
end LaurentCameral

open LaurentCameral

/-- The characteristic lift labels the lattice chart on the cameral torus
by the same Galois action as the given full toral chart. -/
theorem laurentCameral : LaurentCameralStatement := by
  intro D Γ _ _ σ k _ _ hk π P q hq M W X c hc hr T hT d hd
  obtain ⟨J⟩ := cameralTorus k D.datum D.base hk _ P σ M W _ c hr
  let z : LiftOver c (Over.mk (algebraBaseMap (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)))) := ⟨M.space.chart q (toralPointMorphism X), hc⟩
  obtain ⟨L⟩ := cameralLattice J (algebraBaseMap (LaurentSeries k)
    (SeparableClosure (LaurentSeries k))) q z
  refine ⟨J, L, iso_of_action hT J.torus.isTorus d L.char ?_⟩
  intro τ
  obtain ⟨⟨w, hw, hact⟩, hX⟩ := hd τ
  change w ∈ leviWeyl D Set.univ at hw
  rw [leviWeyl_univ] at hw
  obtain ⟨u, rfl⟩ := hw
  let v : D.datum.weylGroup ⋊[weylAction σ] Γ := ⟨u, π.proj τ⟩
  have hm : geometricGalois (laurentPoint k) τ ≫ M.space.chart q (toralPointMorphism X) =
      W.action.act (W.chart q (ConstantFinite.point _ u⁻¹)) (M.space.chart q (toralPointMorphism X)) := by
    have hq' : P.F.map (geometricGalois (laurentPoint k) τ).op q =
        P.act q (LocallyConstant.const _ (π.proj τ)) := hq τ
    rw [← M.space.naturality, hq', M.space.changeFrame, W.action_chart]
    apply congrArg (M.space.chart q)
    apply toral_lift X τ (σ (π.proj τ)) u.val
    intro χ
    rw [← hX, hact]
    rfl
  apply LinearMap.ext
  intro χ
  have hh := galois_char_of_move J q z L τ v (hq τ) hm χ
  change latticeAction d τ χ =
    L.char.symm (characterLattice.galoisRepresentation _ _ J.group τ (L.char χ))
  rw [hh, LinearEquiv.symm_apply_apply, hact]
  rfl

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
