import Langlands.AlgebraicGeometry.EtaleLocalSystem
import Mathlib.CategoryTheory.Endomorphism

/-! # Twisting by an étale torsor for a discrete group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Ngo

universe u v

/-- A right torsor for a discrete group on the big étale site of `X`. The action
uses all locally constant functions, including on disconnected test schemes. -/
structure EtaleRightTorsor (X : Scheme.{u}) (D : Type v) [Group D] where
  F : (Over X)ᵒᵖ ⥤ Type (max u v)
  sheaf : Presheaf.IsSheaf (Scheme.etaleTopology.over X) F
  act {T : Over X} : F.obj (op T) → LocallyConstant T.left D → F.obj (op T)
  act_one {T : Over X} (e : F.obj (op T)) : act e 1 = e
  act_mul {T : Over X} (e : F.obj (op T)) (d d' : LocallyConstant T.left D) :
    act (act e d) d' = act e (d * d')
  restrict_act {S T : Over X} (f : S ⟶ T) (e : F.obj (op T)) (d : LocallyConstant T.left D) :
    F.map f.op (act e d) = act (F.map f.op e) (d.comap f.left.base.hom)
  simply_transitive {T : Over X} (e e' : F.obj (op T)) : ∃! d, act e d = e'
  locally_nonempty : ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) X,
    ∀ i : 𝒰.I₀, Nonempty (F.obj (op (Over.mk (𝒰.f i))))

variable {X X' : Scheme.{u}} {D : Type v} [Group D]

namespace EtaleRightTorsor

set_option backward.isDefEq.respectTransparency false in
/-- Pullback to the relative site over `X'`. -/
def pullback (ρ : EtaleRightTorsor X D) (g : X' ⟶ X) : EtaleRightTorsor X' D where
  F := (Over.map g).op ⋙ ρ.F
  sheaf := (Over.map g).op_comp_isSheaf_of_isSheaf _ _ _ ρ.sheaf
  act {T} := ρ.act (T := (Over.map g).obj T)
  act_one {T} := ρ.act_one (T := (Over.map g).obj T)
  act_mul {T} := ρ.act_mul (T := (Over.map g).obj T)
  restrict_act f := ρ.restrict_act ((Over.map g).map f)
  simply_transitive {T} := ρ.simply_transitive (T := (Over.map g).obj T)
  locally_nonempty := by
    obtain ⟨𝒰, h⟩ := ρ.locally_nonempty
    refine ⟨𝒰.pullback₁ g, fun i => ?_⟩
    let p : (Over.map g).obj (Over.mk ((𝒰.pullback₁ g).f i)) ⟶ Over.mk (𝒰.f i) :=
      Over.homMk (𝒰.pullbackHom g i) (𝒰.pullbackHom_map g i)
    exact (h i).map (ρ.F.map p.op)

/-- The presheaf of locally constant functions into the discrete group. -/
abbrev constant (X : Scheme.{u}) (D : Type v) : (Over X)ᵒᵖ ⥤ Type (max u v) where
  obj T := LocallyConstant T.unop.left D
  map f := ↾(LocallyConstant.comap f.unop.left.base.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma constant_isSheaf (X : Scheme.{u}) (D : Type v) :
    Presheaf.IsSheaf (Scheme.etaleTopology.over X) (constant X D) := by
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := discreteTopology_bot D
  let c (T : (Over X)ᵒᵖ) : LocallyConstant T.unop.left D ≃ C(T.unop.left, D) :=
    { toFun := fun d => d.toContinuousMap
      invFun := fun d => ⟨d, (IsLocallyConstant.iff_continuous _).2 d.continuous⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let i : constant X D ≅ (Over.forget X).op ⋙ continuousMapPresheaf D :=
    NatIso.ofComponents (fun T => (c T).toIso) (by intros; rfl)
  rw [Presheaf.isSheaf_of_iso_iff i]
  apply (Over.forget X).op_comp_isSheaf_of_isSheaf _ Scheme.etaleTopology
  exact (isSheaf_fpqcTopology_continuousMapPresheaf D).of_le
    (le_trans Scheme.etaleTopology_le_proetaleTopology Scheme.proetaleTopology_le_fpqcTopology)

/-- The trivial torsor, with action by multiplication on the right. -/
def trivial (X : Scheme.{u}) (D : Type v) [Group D] : EtaleRightTorsor X D where
  F := constant X D
  sheaf := constant_isSheaf X D
  act {T} e d := (e : LocallyConstant T.left D) * d
  act_one {T} e := mul_one (e : LocallyConstant T.left D)
  act_mul {T} e d d' := mul_assoc (e : LocallyConstant T.left D) d d'
  restrict_act _ _ _ := rfl
  simply_transitive {T} e e' := by
    exact ⟨e⁻¹ * e', mul_inv_cancel_left _ _, fun _ h => (inv_mul_eq_iff_eq_mul.mpr h.symm).symm⟩
  locally_nonempty := by
    refine ⟨Scheme.Cover.mkOfCovers (P := @Etale) PUnit (fun _ => X)
      (fun _ => 𝟙 X) (fun x => ⟨⟨⟩, x, rfl⟩) (fun _ => inferInstance), fun _ => ?_⟩
    exact ⟨(1 : LocallyConstant X D)⟩

end EtaleRightTorsor

/-- A scheme with coordinates in each frame of the torsor. Changing a frame
by `d` on the right acts on the coordinate by `d` on the left. -/
structure TwistedSpace (ρ : EtaleRightTorsor X D) {Y : Over X} (a : D →* Aut Y) where
  bundle : Over X
  chart {T : Over X} : ρ.F.obj (op T) → ((T ⟶ Y) ≃ (T ⟶ bundle))
  naturality {S T : Over X} (f : S ⟶ T) (e : ρ.F.obj (op T)) (x : T ⟶ Y) :
    chart (ρ.F.map f.op e) (f ≫ x) = f ≫ chart e x
  changeFrame {T : Over X} (e : ρ.F.obj (op T)) (d : D) (x : T ⟶ Y) :
    chart (ρ.act e (LocallyConstant.const T.left d)) x = chart e (x ≫ (a d).asIso.hom)

namespace TwistedSpace

variable {ρ : EtaleRightTorsor X D} {Y : Over X} {a : D →* Aut Y} (B : TwistedSpace ρ a)

/-- Base change of a twisted space, via the slice adjunction on points. -/
def pullback (g : X' ⟶ X) :
    TwistedSpace (ρ.pullback g) (((Over.pullback g).mapAut Y).comp a) where
  bundle := (Over.pullback g).obj B.bundle
  chart {T} e := ((Over.mapPullbackAdj g).homEquiv T Y).symm.trans
    ((B.chart (T := (Over.map g).obj T) e).trans ((Over.mapPullbackAdj g).homEquiv T B.bundle))
  naturality {S T} f e x := by
    simp only [Equiv.trans_apply, Adjunction.homEquiv_naturality_left_symm]
    rw [← Adjunction.homEquiv_naturality_left]
    exact congrArg ((Over.mapPullbackAdj g).homEquiv S B.bundle)
      (B.naturality ((Over.map g).map f) e (((Over.mapPullbackAdj g).homEquiv T Y).symm x))
  changeFrame {T} e d x := by
    simp only [Equiv.trans_apply]
    change _ = (Over.mapPullbackAdj g).homEquiv T B.bundle (B.chart _
      (((Over.mapPullbackAdj g).homEquiv T Y).symm (x ≫ (Over.pullback g).map (a d).asIso.hom)))
    rw [Adjunction.homEquiv_naturality_right_symm]
    exact congrArg ((Over.mapPullbackAdj g).homEquiv T B.bundle)
      (B.changeFrame (T := (Over.map g).obj T) e d (((Over.mapPullbackAdj g).homEquiv T Y).symm x))

variable {T : Over X} (e : ρ.F.obj (op T))

/-- Restrict the chosen frame to a test over its domain. -/
def frameOver (ρ : EtaleRightTorsor X D) {T : Over X} (e : ρ.F.obj (op T))
    (S : Over T.left) : (ρ.pullback T.hom).F.obj (op S) :=
  ρ.F.map (Over.homMk S.hom rfl : (Over.map T.hom).obj S ⟶ T).op e

lemma frameOver_natural {S U : Over T.left} (f : S ⟶ U) :
    (ρ.pullback T.hom).F.map f.op (frameOver ρ e U) = frameOver ρ e S := by
  let p (V : Over T.left) : (Over.map T.hom).obj V ⟶ T := Over.homMk V.hom rfl
  have h : (Over.map T.hom).map f ≫ p U = p S := by ext1; exact Over.w f
  change ρ.F.map ((Over.map T.hom).map f).op (ρ.F.map (p U).op e) = ρ.F.map (p S).op e
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, h]

/-- The chosen frame identifies the represented functors over its domain. -/
def chartNatIso :
    yoneda.obj ((Over.pullback T.hom).obj Y) ≅
      yoneda.obj ((Over.pullback T.hom).obj B.bundle) :=
  NatIso.ofComponents (fun S => ((B.pullback T.hom).chart (frameOver ρ e S.unop)).toIso) (by
    intro U S f
    apply ConcreteCategory.hom_ext
    intro x
    have h := (B.pullback T.hom).naturality f.unop (frameOver ρ e U.unop) x
    rw [frameOver_natural] at h
    exact h)

/-- The scheme isomorphism induced by a frame. -/
def chartIso :
    (Over.pullback T.hom).obj Y ≅ (Over.pullback T.hom).obj B.bundle :=
  yoneda.preimageIso (B.chartNatIso e)

theorem chartIso_apply {S : Over T.left} (x : S ⟶ (Over.pullback T.hom).obj Y) :
    x ≫ (B.chartIso e).hom = (B.pullback T.hom).chart (frameOver ρ e S) x := by
  have h : yoneda.map (B.chartIso e).hom = (B.chartNatIso e).hom := by simp [chartIso]
  exact types_congr_hom (NatTrans.congr_app h (op S)) x

variable {Z : Over X} {b : D →* Aut Z} (C : TwistedSpace ρ b)

/-- A morphism descending `p` has the prescribed expression in every chart. -/
def IsTwistOf (p : Y ⟶ Z) (q : B.bundle ⟶ C.bundle) : Prop :=
  ∀ {U : Over X} (s : ρ.F.obj (op U)) (x : U ⟶ Y), B.chart s x ≫ q = C.chart s (x ≫ p)

theorem IsTwistOf.pullback {B : TwistedSpace ρ a} {C : TwistedSpace ρ b}
    {p : Y ⟶ Z} {q : B.bundle ⟶ C.bundle} (h : B.IsTwistOf C p q) (g : X' ⟶ X) :
    (B.pullback g).IsTwistOf (C.pullback g) ((Over.pullback g).map p) ((Over.pullback g).map q) := by
  intro U s x
  let y := ((Over.mapPullbackAdj g).homEquiv U Y).symm x
  change (Over.mapPullbackAdj g).homEquiv U B.bundle (B.chart s y) ≫ (Over.pullback g).map q =
    (Over.mapPullbackAdj g).homEquiv U C.bundle (C.chart s
      (((Over.mapPullbackAdj g).homEquiv U Z).symm (x ≫ (Over.pullback g).map p)))
  rw [← Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right_symm]
  exact congrArg ((Over.mapPullbackAdj g).homEquiv U C.bundle) (h s y)

theorem IsTwistOf.square {B : TwistedSpace ρ a} {C : TwistedSpace ρ b}
    {p : Y ⟶ Z} {q : B.bundle ⟶ C.bundle} (h : B.IsTwistOf C p q) :
    (B.chartIso e).hom ≫ (Over.pullback T.hom).map q =
      (Over.pullback T.hom).map p ≫ (C.chartIso e).hom := by
  have eq := h.pullback T.hom (frameOver ρ e ((Over.pullback T.hom).obj Y)) (𝟙 _)
  rw [← chartIso_apply, ← chartIso_apply, Category.id_comp, Category.id_comp] at eq
  exact eq

end TwistedSpace

/-- Effectivity of twisting affine schemes by discrete étale torsors. -/
def AffineTwistStatement : Prop :=
  ∀ {X : Scheme.{u}} {D : Type v} [Group D] (ρ : EtaleRightTorsor X D)
    {Y : Over X} [IsAffineHom Y.hom] (a : D →* Aut Y),
    ∃ B : TwistedSpace ρ a, IsAffineHom B.bundle.hom

end Langlands.Ngo
