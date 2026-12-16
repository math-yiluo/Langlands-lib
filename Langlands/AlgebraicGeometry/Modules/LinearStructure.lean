import Langlands.AlgebraicGeometry.Modules.PullbackAffineSections

/-! # Schemes whose points are sections of module sheaves

A scheme `C` over `Y` is the geometric vector bundle of a family of module sheaves
`E i` on `Y` when its points with values in any `T` over `Y` are the families of
global sections of the pullbacks of the `E i` to `T`, naturally in `T`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Scheme.Modules

variable {Y : Scheme.{u}}

/-- Global sections of the pullback of `M` to a scheme over `Y`. -/
abbrev PulledSection (M : Y.Modules) (T : Over Y) : Type u :=
  Γ((AlgebraicGeometry.Scheme.Modules.pullback T.hom).obj M, ⊤)

/-- Restriction of pulled sections along a morphism of schemes over `Y`: pull the
section back and identify the iterated pullback with the pullback along the
structure morphism. -/
def PulledSection.map (M : Y.Modules) {T T' : Over Y} (g : T' ⟶ T)
    (s : PulledSection M T) : PulledSection M T' :=
  (((AlgebraicGeometry.Scheme.Modules.pullbackComp g.left T.hom).hom ≫
      (AlgebraicGeometry.Scheme.Modules.pullbackCongr (Over.w g)).hom).app M).app ⊤
    (sectionPullbackLE g.left ((AlgebraicGeometry.Scheme.Modules.pullback T.hom).obj M)
      (U := ⊤) (V := ⊤) (fun _ _ => by simp) s)

/-- An identification of the points of `C` over `Y` with families of global sections
of the pullbacks of the modules `E i`, natural in the test scheme. -/
structure LinearStructure (C : Over Y) {ι : Type u} (E : ι → Y.Modules) where
  /-- Points of `C` with values in `T` are families of pulled sections. -/
  equiv : ∀ T : Over Y, (T ⟶ C) ≃ ∀ i, PulledSection (E i) T
  /-- Restricting a point corresponds to restricting its sections. -/
  natural : ∀ {T T' : Over Y} (g : T' ⟶ T) (x : T ⟶ C) (i : ι),
    equiv T' (g ≫ x) i = PulledSection.map (E i) g (equiv T x i)

end Langlands.Scheme.Modules
