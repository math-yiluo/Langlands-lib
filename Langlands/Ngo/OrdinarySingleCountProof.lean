import Langlands.Ngo.OrdinarySingleCount
import Langlands.Ngo.OrdinaryMassCriterionProof
import Langlands.Ngo.OrdinaryParameterProof
import Langlands.GroupScheme.Torus.TowerTransitivity

/-! # Independence of the completed parameter and the single count criterion -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
universe u i y

namespace ParameterTransport
open StarActionFiniteStage

variable (F K K' : Type u) [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    (T : CommGroupScheme (Spec (.of F)))

local notation "b" => algebraBaseMap F K
local notation "c" => algebraBaseMap F K'
local notation "TK" => Functor.obj (CommGroupScheme.baseChange b) T
local notation "TK'" => Functor.obj (CommGroupScheme.baseChange c) T

private theorem along_aut {B S : Scheme.{u}} (p : S ⟶ B) (a : S ⟶ S) (ha : a ≫ p = p)
    (G : CommGroupScheme B) (ν : cocharacterLattice ((CommGroupScheme.baseChange p).obj G)) :
    cocharacterLattice.congr (towerIsoOf p a G p ha).symm
      (cocharacterLattice.baseChange a _ ν) = cocharacterLattice.transport p a ha G ν := by
  apply cocharacterLattice.ext_points
  intro U x
  apply baseChangePoint_ext p G.toGrp
  let z := x ≫ (CommGroupScheme.groupHom (cocharacterLattice.transport p a ha G ν)).hom.hom
  have hp := congrArg (fun f => f.left) (baseChangePointsEquiv_descentPoint p a ha G.toGrp U z)
  change (descentPoint p a ha G.toGrp U z).left ≫ pullback.fst G.X.hom p =
    (𝟙 U.left) ≫ z.left ≫ pullback.fst G.X.hom p at hp
  rw [Category.id_comp] at hp
  refine (towerCocharacter_points_left p p a G ha ν U x).trans (Eq.trans ?_ hp)
  have hu := (Gm.pointsEquiv S ((Over.map a).obj U)).injective
    ((gm_baseChangePoint_points a U x).trans ((Gm.pointsEquiv S ((Over.map a).obj U)).apply_symm_apply
      (Gm.pointsEquiv S U x)).symm)
  exact congrArg (fun f => f.left ≫ pullback.fst G.X.hom p)
    ((congrArg (fun y => y ≫ (CommGroupScheme.groupHom ν).hom.hom) hu).trans
      (cocharacterLattice.descentPoint_transport p a ha G ν U x).symm)

private def arrow (e : K ≃ₐ[F] K') := Spec.map (CommRingCat.ofHom e.toRingHom)

private theorem arrow_over (e : K ≃ₐ[F] K') : arrow F K K' e ≫ b = c := by
  unfold arrow algebraBaseMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext e.commutes

private def direct (e : K ≃ₐ[F] K') (ν : cocharacterLattice TK) : cocharacterLattice TK' :=
  cocharacterLattice.congr (towerIsoOf b (arrow F K K' e) T c (arrow_over F K K' e)).symm
    (cocharacterLattice.baseChange (arrow F K K' e) _ ν)

private theorem change_equiv (e f : K ≃ₐ[F] K') (ν : cocharacterLattice TK) :
    direct F K K' T f ν = cocharacterLattice.galoisRepresentation F K' T
      (e.symm.trans f) (direct F K K' T e ν) := by
  rw [cocharacterLattice.galoisRepresentation_apply, ← along_aut]
  symm
  refine cocharacter_tower_tower b c c (arrow F K K' e) (galoisBaseMap F K' (e.symm.trans f))
    (arrow F K K' f) T (arrow_over F K K' e) (galoisBaseMap_over F K' _)
    (arrow_over F K K' f) ?_ ν
  unfold arrow galoisBaseMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  refine RingHom.ext fun x => ?_
  change f (e.symm (e x)) = f x
  rw [e.symm_apply_apply]

variable (E : Type u) [Field E] [Algebra F E] [Algebra E K] [Algebra E K']
    [IsScalarTower F E K] [IsScalarTower F E K']

private theorem direct_extend (e : K ≃ₐ[F] K')
    (he : ∀ x, e (algebraMap E K x) = algebraMap E K' x)
    (ν : cocharacterLattice (baseChanged F E T)) :
    direct F K K' T e (cocharacterLattice.towerExtension F E K T ν) =
      cocharacterLattice.towerExtension F E K' T ν := by
  refine cocharacter_tower_tower (algebraBaseMap F E) b c (algebraBaseMap E K) (arrow F K K' e)
    (algebraBaseMap E K') T Lie.algebraBaseMap_tower (arrow_over F K K' e)
    Lie.algebraBaseMap_tower ?_ ν
  unfold arrow algebraBaseMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext he

private theorem finite_test (e : K ≃ₐ[F] K')
    (he : ∀ x, e (algebraMap E K x) = algebraMap E K' x)
    (hE : IsSplitTorus (baseChanged F E T).toGrp)
    (ξ : fixedDual (torusAction F K T)) (ψ : fixedDual (torusAction F K' T))
    (h : SameFiniteParameter F E K K' T ξ ψ) :
    Function.Surjective (direct F K K' T e) ∧
      ∀ (f : K ≃ₐ[F] K') ν, ψ.val (ofAdd (direct F K K' T f ν)) = ξ.val (ofAdd ν) := by
  constructor
  · intro v
    obtain ⟨ν, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E K' T hE).surjective v
    exact ⟨_, direct_extend F K K' T E e he ν⟩
  · intro f v
    obtain ⟨ν, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E K T hE).surjective v
    rw [change_equiv F K K' T e f, ψ.property, direct_extend F K K' T E e he]
    exact h ν

end ParameterTransport

namespace OrdinaryPair
open ParameterTransport

attribute [local instance] baseField algebra field valuation topology localField fieldL algebraL
  galoisL closedL

variable (P : OrdinaryPair.{u,i,y})

private theorem inClosure_test {e : P.s.L ≃ₐ[P.F] SeparableClosure P.F} {ξ ψ}
    (h : P.InClosure e ξ ψ) :
    Function.Surjective (direct P.F P.s.L (SeparableClosure P.F) P.J.group e) ∧
      ∀ (f : P.s.L ≃ₐ[P.F] SeparableClosure P.F) ν,
        ψ.val (ofAdd (direct P.F P.s.L (SeparableClosure P.F) P.J.group f ν)) = ξ.val (ofAdd ν) := by
  obtain ⟨E, _, _, _, _, _, _, _, _, hE, he, h⟩ := h
  exact finite_test P.F P.s.L (SeparableClosure P.F) P.J.group E e he hE ξ ψ h

/-- Every finite splitting presentation induces the same completed parameter,
even if the identification of separable closures changes. -/
theorem completedParameter_unique {e f : P.s.L ≃ₐ[P.F] SeparableClosure P.F} {ψ χ}
    (h : P.IsCompletedParameter e ψ) (g : P.IsCompletedParameter f χ) : ψ = χ := by
  obtain ⟨ξ, hξ, hψ⟩ := h
  obtain ⟨ζ, hζ, hχ⟩ := g
  obtain rfl := (ordinaryParameter P).1.unique hξ hζ
  obtain ⟨hs, he⟩ := P.inClosure_test hψ
  have hf := (P.inClosure_test hχ).2
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  obtain ⟨ν, hν⟩ := hs x.toAdd
  exact (congrArg (fun a => ψ.val (ofAdd a)) hν.symm).trans
    ((he e ν).trans ((hf e ν).symm.trans (congrArg (fun a => χ.val (ofAdd a)) hν)))

private theorem completed_singleton :
    Nonempty (P.s.L ≃ₐ[P.F] SeparableClosure P.F) ∧
    ∃ ξ, ∀ (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F) ψ, P.IsCompletedParameter e ψ ↔ ψ = ξ := by
  obtain ⟨he, h⟩ := (ordinaryParameter P).2.2.2.2
  obtain ⟨ξ, hξ⟩ := h he.some
  refine ⟨he, ξ, fun e ψ => ⟨fun hψ => P.completedParameter_unique hψ hξ, ?_⟩⟩
  intro hp
  obtain ⟨χ, hχ⟩ := h e
  exact ((hp.trans (P.completedParameter_unique hξ hχ)).symm) ▸ hχ

end OrdinaryPair

private theorem single_test {D : Type*} (C : Prop) (p q : D → Prop) (x : D)
    (h : ∀ y, p y ↔ y = x) (test : C ↔ ∀ y, p y → q y) :
    C ↔ q x := by
  refine test.trans ⟨fun f => f x ((h x).mpr rfl), ?_⟩
  exact fun hx y hy => ((h y).mp hy).symm ▸ hx

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- Use the unique completed parameter in the index comparison. -/
theorem ordinarySingleCount : OrdinarySingleCountStatement.{u,i,y} := by
  intro P
  have hp := P.completed_singleton
  have hi := ordinaryMassCriterion P
  with_reducible_and_instances
    refine ⟨hp.1, Exists.imp ?_ hp.2⟩
    intro ξ hξ
    refine ⟨hξ, Exists.imp ?_ hi⟩
    intro i h
    refine ⟨h.1, Exists.imp ?_ h.2⟩
    intro Fr hf
    refine ⟨hf.1, Exists.imp ?_ hf.2⟩
    intro hρ hr M N _ _ _ _ hM hN
    have ha := hr M N hM hN
    refine ⟨ha.1, ha.2.1, Exists.imp ?_ ha.2.2⟩
    intro A hA
    refine Exists.imp ?_ hA
    intro B hB fa fb
    refine Exists.imp ?_ (@hB.2 fa fb)
    intro h hh
    refine Exists.imp ?_ hh
    intro g hg
    refine ⟨hg.1, hg.2.1, ?_⟩
    exact single_test P.Comparison (P.IsCompletedParameter hp.1.some) _ ξ
      (hξ hp.1.some) (hg.2.2 hp.1.some)

end Langlands.Ngo
