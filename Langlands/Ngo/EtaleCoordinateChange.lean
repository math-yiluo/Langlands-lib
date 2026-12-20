import Langlands.Ngo.EtaleFrameDescent

/-! # Canonical isomorphisms between schemes with the same étale coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
universe u v

namespace Langlands.Ngo

variable {S S' F : Scheme.{u}} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {f : S ⟶ F} {X : Over F} {a : D → (X ⟶ X)}
  {Y Z : Over S}

/-- Coordinates on a scheme in frames of an étale torsor, with a fixed
transition rule on points of the model. -/
structure EtaleCoordinates (ρ : EtaleRightTorsor S D) (f : S ⟶ F) {X : Over F}
    (a : D → (X ⟶ X)) (Y : Over S) where
  eval {T : Over S} : ρ.F.obj (op T) → (((Over.map f).obj T ⟶ X) ≃ (T ⟶ Y))
  natural {T R : Over S} (i : R ⟶ T) (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ X) :
    eval (ρ.F.map i.op s) ((Over.map f).map i ≫ x) = i ≫ eval s x
  change {T : Over S} (s : ρ.F.obj (op T)) (d : D) (x : (Over.map f).obj T ⟶ X) :
    eval (ρ.act s (LocallyConstant.const T.left d)) x = eval s (x ≫ a d)

namespace EtaleCoordinates

variable (C : EtaleCoordinates ρ f a Y) (E : EtaleCoordinates ρ f a Z)

private theorem exists_hom :
    ∃ h : Y ⟶ Z, ∀ {T : Over S} (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ X),
      C.eval s x ≫ h = E.eval s x := by
  let m {T : Over S} (y : T ⟶ Y) (s : ρ.F.obj (op T)) := E.eval s ((C.eval s).symm y)
  have hm {T : Over S} (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ X) :
      m (C.eval s x) s = E.eval s x := by simp only [m, Equiv.symm_apply_apply]
  have hn {T R : Over S} (i : R ⟶ T) (y : T ⟶ Y) (s : ρ.F.obj (op T)) :
      i ≫ m y s = m (i ≫ y) (ρ.F.map i.op s) := by
    obtain ⟨x, rfl⟩ := (C.eval s).surjective y
    rw [hm, ← C.natural, hm, E.natural]
  have hd {T : Over S} (y : T ⟶ Y) (s : ρ.F.obj (op T)) (d : D) :
      m y (ρ.act s (LocallyConstant.const T.left d)) = m y s := by
    obtain ⟨x, rfl⟩ := (C.eval (ρ.act s (LocallyConstant.const T.left d))).surjective y
    rw [hm, C.change, hm, E.change]
  obtain ⟨h, h₁, _⟩ := ρ.descendValues m hn hd
  exact ⟨h, fun s x => (h₁ _ s).trans (hm s x)⟩

include C in
theorem hom_ext {p q : Y ⟶ Z}
    (h : ∀ {T : Over S} (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ X),
      C.eval s x ≫ p = C.eval s x ≫ q) : p = q := by
  apply ρ.hom_ext
  intro T y s
  obtain ⟨x, rfl⟩ := (C.eval s).surjective y
  exact h s x

theorem existsUnique_iso :
    ∃! e : Y ≅ Z, ∀ {T : Over S} (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ X),
      C.eval s x ≫ e.hom = E.eval s x := by
  obtain ⟨h, hh⟩ := C.exists_hom E
  obtain ⟨g, hg⟩ := E.exists_hom C
  have h₁ : h ≫ g = 𝟙 Y := by
    apply C.hom_ext
    intro T s x
    rw [← Category.assoc, hh, hg, Category.comp_id]
  have h₂ : g ≫ h = 𝟙 Z := by
    apply E.hom_ext
    intro T s x
    rw [← Category.assoc, hg, hh, Category.comp_id]
  refine ⟨⟨h,g,h₁,h₂⟩, hh, ?_⟩
  intro e he
  exact Iso.ext (C.hom_ext fun s x => (he s x).trans (hh s x).symm)

/-- Reassociate the structural morphism of a test and apply the adjunction. -/
def pullback (j : S' ⟶ S) : EtaleCoordinates (ρ.pullback j) (j ≫ f) a ((Over.pullback j).obj Y) where
  eval {T} s :=
    (Iso.homCongr ((Over.mapComp j f).app T) (Iso.refl X)).trans <|
      (C.eval (T := (Over.map j).obj T) s).trans ((Over.mapPullbackAdj j).homEquiv T Y)
  natural {T R} i s x := by
    change ((Over.mapPullbackAdj j).homEquiv R Y)
        (C.eval (ρ.F.map ((Over.map j).map i).op s)
          ((Over.mapComp j f).inv.app R ≫ ((Over.map (j ≫ f)).map i ≫ x) ≫ 𝟙 X)) =
      i ≫ ((Over.mapPullbackAdj j).homEquiv T Y)
        (C.eval (T := (Over.map j).obj T) s ((Over.mapComp j f).inv.app T ≫ x ≫ 𝟙 X))
    rw [Category.comp_id, Category.comp_id, ← Adjunction.homEquiv_naturality_left, ← C.natural]
    have h := (Over.mapComp j f).inv.naturality i
    dsimp only [Functor.comp_map] at h
    rw [← Category.assoc, ← h, Category.assoc]
  change {T} s d x := by
    change ((Over.mapPullbackAdj j).homEquiv T Y)
        (C.eval (ρ.act (T := (Over.map j).obj T) s (LocallyConstant.const _ d))
          ((Over.mapComp j f).inv.app T ≫ x ≫ 𝟙 X)) =
      ((Over.mapPullbackAdj j).homEquiv T Y)
        (C.eval (T := (Over.map j).obj T) s ((Over.mapComp j f).inv.app T ≫ (x ≫ a d) ≫ 𝟙 X))
    rw [C.change, Category.comp_id, Category.comp_id, Category.assoc]

end EtaleCoordinates
end Langlands.Ngo
