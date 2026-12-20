import Langlands.Ngo.EtaleTwist
import Langlands.GroupScheme.RelativeLevi.MultiplicationDescent
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! # Pullbacks of morphisms identified on framed points -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u v

namespace Langlands.Ngo

section

variable {S : Scheme.{u}} {Y Z T R : Over S} (p : Y ⟶ Z) (x : T ⟶ Z) (i : R ⟶ T)

/-- Points of the scheme pullback are lifts over the base. -/
private def liftsEquiv :
    (Over.mk i.left ⟶ Over.mk (pullback.snd p.left x.left)) ≃
      { y : R ⟶ Y // y ≫ p = i ≫ x } where
  toFun a := ⟨Over.homMk (a.left ≫ pullback.fst p.left x.left) (by
    rw [Category.assoc, ← Over.w p, pullback.condition_assoc, Over.w x, ← Category.assoc,
      show a.left ≫ pullback.snd _ _ = i.left from Over.w a, Over.w i]), by
    ext1
    change (a.left ≫ pullback.fst _ _) ≫ p.left = i.left ≫ x.left
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      show a.left ≫ pullback.snd _ _ = i.left from Over.w a]⟩
  invFun y := Over.homMk (pullback.lift y.val.left i.left (congrArg Over.Hom.left y.property))
    (pullback.lift_snd _ _ _)
  left_inv a := by
    ext1
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w a).symm
  right_inv y := by
    apply Subtype.ext
    ext1
    exact pullback.lift_fst _ _ _

end

variable {S S₀ : Scheme.{u}} {f : S ⟶ S₀} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {Y Z : Over S₀} {Y' Z' : Over S} {p : Y ⟶ Z} {q : Y' ⟶ Z'}

/-- A coordinate comparison over a frame, with no choice of an action on the source. -/
structure FramedMap (ρ : EtaleRightTorsor S D) (f : S ⟶ S₀) (p : Y ⟶ Z) (q : Y' ⟶ Z') where
  source {T : Over S} : ρ.F.obj (op T) → (((Over.map f).obj T ⟶ Y) ≃ (T ⟶ Y'))
  target {T : Over S} : ρ.F.obj (op T) → (((Over.map f).obj T ⟶ Z) ≃ (T ⟶ Z'))
  source_natural {R T : Over S} (i : R ⟶ T) (s : ρ.F.obj (op T)) (y : (Over.map f).obj T ⟶ Y) :
    source (ρ.F.map i.op s) ((Over.map f).map i ≫ y) = i ≫ source s y
  target_natural {R T : Over S} (i : R ⟶ T) (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ Z) :
    target (ρ.F.map i.op s) ((Over.map f).map i ≫ x) = i ≫ target s x
  square {T : Over S} (s : ρ.F.obj (op T)) (y : (Over.map f).obj T ⟶ Y) :
    target s (y ≫ p) = source s y ≫ q

namespace FramedMap

variable (h : FramedMap ρ f p q) {T : Over S} (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ Z)

private def onPoints (R : Over T.left) :
    (R ⟶ Over.mk (pullback.snd p.left x.left)) ≃
      (R ⟶ Over.mk (pullback.snd q.left (h.target s x).left)) := by
  let i : (Over.map T.hom).obj R ⟶ T := Over.homMk R.hom rfl
  refine (liftsEquiv p x ((Over.map f).map i)).trans <|
    (Equiv.subtypeEquiv (h.source (ρ.F.map i.op s)) ?_).trans
      (liftsEquiv q (h.target s x) i).symm
  intro y
  rw [← (h.target (ρ.F.map i.op s)).injective.eq_iff, h.square, h.target_natural]

private theorem onPoints_fst {R : Over T.left}
    (a : R ⟶ Over.mk (pullback.snd p.left x.left)) :
    (h.onPoints s x R a).left ≫ pullback.fst q.left (h.target s x).left =
      (h.source (TwistedSpace.frameOver ρ s R)
        ((liftsEquiv p x ((Over.map f).map
          (Over.homMk R.hom rfl : (Over.map T.hom).obj R ⟶ T))) a).val).left :=
  pullback.lift_fst _ _ _

/-- Pulling back along a point and its framed coordinate gives isomorphic schemes
on the domain of the point. -/
def pullbackIso : Over.mk (pullback.snd p.left x.left) ≅
    Over.mk (pullback.snd q.left (h.target s x).left) := by
  apply yoneda.preimageIso
  refine NatIso.ofComponents (fun R => (h.onPoints s x R.unop).toIso) ?_
  intro R L j
  apply ConcreteCategory.hom_ext
  intro a
  change h.onPoints s x L.unop (j.unop ≫ a) = j.unop ≫ h.onPoints s x R.unop a
  ext1
  apply pullback.hom_ext
  · rw [Over.comp_left, Category.assoc, onPoints_fst, onPoints_fst]
    let i := (Over.map T.hom).map j.unop
    have he : ρ.F.map i.op (TwistedSpace.frameOver ρ s R.unop) =
        TwistedSpace.frameOver ρ s L.unop := TwistedSpace.frameOver_natural s j.unop
    rw [← he]
    let y := ((liftsEquiv p x ((Over.map f).map
      (Over.homMk R.unop.hom rfl : (Over.map T.hom).obj R.unop ⟶ T))) a).val
    refine Eq.trans ?_ (congrArg Over.Hom.left (h.source_natural i _ y))
    apply congrArg Over.Hom.left
    apply congrArg (h.source _)
    ext1
    exact Category.assoc _ _ _
  · exact (Over.w _).trans (Over.w _).symm

theorem range : (h.target s x).left ⁻¹' Set.range q.left = x.left ⁻¹' Set.range p.left := by
  rw [← Scheme.Pullback.range_snd, ← Scheme.Pullback.range_snd]
  let d := h.pullbackIso s x
  have w : d.hom.left ≫ pullback.snd q.left (h.target s x).left =
      pullback.snd p.left x.left := Over.w d.hom
  have : IsIso d.hom.left := (Over.forget _).map_isIso d.hom
  rw [← w]
  exact (d.hom.left.surjective.range_comp (pullback.snd q.left (h.target s x).left)).symm

include h in
theorem smooth (hp : Smooth p.left) : Smooth q.left := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  let 𝒱 := 𝒰.pullback₁ Z'.hom
  apply GroupScheme.RelativeLevi.property_of_etaleCover @Smooth 𝒱
  intro j
  let T := Over.mk (𝒱.f j ≫ Z'.hom)
  let r : T ⟶ Over.mk (𝒰.f j) :=
    Over.homMk (𝒰.pullbackHom Z'.hom j) (𝒰.pullbackHom_map Z'.hom j)
  let s := ρ.F.map r.op (h𝒰 j).some
  obtain ⟨x, hx⟩ := (h.target s).surjective (Over.homMk (𝒱.f j) rfl : T ⟶ Z')
  change Smooth (pullback.snd q.left (Over.homMk (𝒱.f j) rfl : T ⟶ Z').left)
  rw [← hx]
  let d := h.pullbackIso s x
  have : IsIso d.inv.left := (Over.forget _).map_isIso d.inv
  have w : d.inv.left ≫ pullback.snd p.left x.left =
      pullback.snd q.left (h.target s x).left := Over.w d.inv
  rw [← w]
  infer_instance

end FramedMap
end Langlands.Ngo
