import Langlands.Ngo.Hitchin.PointedMaximal

/-! # Reflection walls on a split cameral cover -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open SchemeAction.InvariantPullback

universe u v w z d

namespace Langlands.Ngo.Hitchin.PointedMaximalWallProof

attribute [local instance] finite_weylGroup

/-- The embedded root reflections generate the kernel of the outer projection. -/
theorem closure_reflections {I : Type w} {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
    (Q : RootDatum I M N) (Γ : Type d) [Group Γ] (φ : Γ →* MulAut Q.weylGroup) :
    Subgroup.closure (Set.range fun i : I =>
      (SemidirectProduct.inl (RootPairing.weylGroup.ofIdx Q i) : SemidirectProduct Q.weylGroup Γ φ)) =
    (SemidirectProduct.rightHom : SemidirectProduct Q.weylGroup Γ φ →* Γ).ker := by
  have h : Subgroup.closure (Set.range (RootPairing.weylGroup.ofIdx Q)) = ⊤ := by
    let U := Subgroup.closure (Set.range (RootPairing.weylGroup.ofIdx Q))
    apply top_unique
    intro g _
    exact RootPairing.weylGroup.induction Q (pred := fun a ha => (⟨a, ha⟩ : Q.weylGroup) ∈ U)
      (fun i => Subgroup.subset_closure (Set.mem_range_self i)) U.one_mem
      (fun _ _ _ _ hx hy => U.mul_mem hx hy) g.property
  rw [Set.range_comp', ← MonoidHom.map_closure, h, Subgroup.map_top,
    SemidirectProduct.range_inl_eq_ker_rightHom]

/-- An element of the Weyl factor fixes a point if its action in the given
splitting frame fixes the toral coordinate. -/
theorem fixed_of_toral {B : Scheme.{u}} (X : Over B) {S : Over B} {T C : Over X.left}
    (π : T ⟶ C) {W : Type v} [Group W] {Γ : Type d} [Group Γ] {φ : Γ →* MulAut W}
    {P : Over X.left} {H : GroupScheme X.left} (F : DeckSections P H φ)
    (α : SchemeAction H T) (hπ : α.IsInvariant π) (b : Parameter X C S) (w : W)
    {R : Over (family X S).left} (y : R ⟶ splitCameralCover X P π b) :
    let f := (family X S).hom
    let Z := splitCameralCover X P π b
    let p := ((Over.mapPullbackAdj f).homEquiv Z P).symm (snd _ _)
    let t := project π b (R := Z) (fst _ _)
    let g := (Over.map f).map y
    α.act (g ≫ p ≫ F.coord w) (g ≫ t) = g ≫ t →
      y ≫ (splitCameralAction X b π F α hπ (SemidirectProduct.inl w)).asIso.hom = y := by
  intro f Z p t g h
  symm
  apply ((F.pullback f).action_eq_iff (cameralAction X b α π hπ) _ y y).mpr
  constructor
  · simp [Aut.one_asIso]
  · symm
    apply project_injective π b
    erw [SchemeAction.invariantPullback_act α π b hπ]
    have he : baseChangePointsEquiv f H R
        (y ≫ snd _ _ ≫ (F.pullback f).coord w) = g ≫ p ≫ F.coord w := by
      rw [baseChangePointsEquiv_naturality]
      exact congrArg (g ≫ ·) ((Over.mapPullbackAdj f).homEquiv_naturality_right_symm
        (snd (cameralCover X π b) (splittingCover X P S)) (F.coord w))
    have ht : project π b (y ≫ fst _ _) = g ≫ t := by
      apply Over.OverMorphism.ext
      exact Category.assoc y.left (splitCameralFst X P π b) (cameralLift X π b)
    erw [he, ht]
    exact h

/-- Evaluate a root on the tautological lift in the frame pulled back from
`P`. The corresponding Weyl element fixes every zero on the split curve. -/
theorem wall_fixed (hW : ToralWallSectionStatement.{u, v, w, z})
    (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k))) (D : LineBundle X.left)
    (Θ : Type v) [Group Θ] (ρ : EtaleRightTorsor X.left Θ)
    (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] (I : Type w) (N : Type z)
    [AddCommGroup N] (Q : RootDatum I M N) (f : X.left ⟶ Spec (CommRingCat.of R))
    (a : Θ →* Q.Aut) [Finite I] (B : ToralTwist f ρ a) (δ : ToralDilation R Q)
    (E : B.Dilation δ) (W : B.Weyl) (C : Over X.left)
    (π : twistedBundle (.ofGm E.spaceAction) D ⟶ C)
    (α : SchemeAction W.group (twistedBundle (.ofGm E.spaceAction) D)) (hπ : α.IsInvariant π)
    (hα : IsLineTwistedAction E D W α)
    (Γ : Type d) [Group Γ] (φ : Γ →* MulAut Q.weylGroup)
    (P : Over X.left) (F : DeckSections P W.group φ) (s : ρ.F.obj (op P))
    (hF : ∀ w, F.coord w = W.chart s (ConstantFinite.point P w))
    (S : Over (Spec (CommRingCat.of k))) (b : Parameter X C S) (i : I) :
    ∃ σ : WallSection (Over.homMk ((splitCameralCover X P π b).hom ≫ (family X S).hom) :
        Over.mk ((splitCameralCover X P π b).hom ≫ (family X S).hom ≫ X.hom) ⟶ X) D,
      ∀ y : Spec (CommRingCat.of k) ⟶ (splitCameralCover X P π b).left,
        (Scheme.Modules.pullback y).map σ = 0 →
        y ≫ (splitCameralAction X b π F α hπ
          (SemidirectProduct.inl (RootPairing.weylGroup.ofIdx Q i))).asIso.hom.left = y := by
  let Y := splitCameralCover X P π b
  let d := (family X S).hom
  let Z := (Over.map d).obj Y
  let p := ((Over.mapPullbackAdj d).homEquiv Y P).symm (snd _ _)
  let t := project π b (R := Y) (fst _ _)
  let w := RootPairing.weylGroup.ofIdx Q i
  obtain ⟨⟨l, hl, -⟩, hfix⟩ := hW Θ X.left ρ R M I N Q f a B δ E D Z (ρ.F.map p.op s) t i
  refine ⟨l, ?_⟩
  intro y hy
  let z : Over.mk (y ≫ Y.hom) ⟶ Y := Over.homMk y rfl
  let g := (Over.map d).map z
  have hp : p ≫ F.coord w = W.chart (ρ.F.map p.op s) (ConstantFinite.point Z w) := by
    rw [hF, W.naturality, ConstantFinite.comp_point]
  have h := hfix l hl W α hα _ g hy
  rw [← hp] at h
  exact congrArg (fun a => a.left) (fixed_of_toral X π F α hπ b w z h)

end Langlands.Ngo.Hitchin.PointedMaximalWallProof
