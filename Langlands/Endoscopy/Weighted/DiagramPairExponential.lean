import Langlands.Endoscopy.Weighted.DiagramPairSlice
import Langlands.Endoscopy.Weighted.SignedExponential

noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus
open Nonstandard DiagramRootSymmetry DiagramAmbient Principal RootSigns Multiplicative
open scoped Classical
set_option maxHeartbeats 1400000

variable {I X Y F K : Type} [AddCommGroup X] [AddCommGroup Y] [CommGroup F] [CommGroup K]
  {Λ A B M N : Type*} [Group Λ] [CommGroup A] [CommGroup B] [CommGroup M] [CommGroup N]
  {Z : TorusComplex Λ A B} {Z' : TorusComplex Λ M N} {Q : RootDatum I X Y}
  {U : AbsoluteTorus Q Z F} {V : AbsoluteTorus Q Z' K}
  {e : Z.Map Z'} {w : F →* K}

/-- The adjoint coordinates are characters of the root lattice. -/
theorem root_ext (U : AbsoluteTorus Q Z F) {x y : B} (h : ∀ j, U.root j x = U.root j y) :
    x = y := by
  apply U.ad.injective
  apply MonoidHom.ext
  intro t
  refine Submodule.span_induction (R := ℤ) (s := Set.range Q.root)
    (p := fun z hz => U.ad x (ofAdd ⟨z,hz⟩) = U.ad y (ofAdd ⟨z,hz⟩))
    ?_ ?_ ?_ ?_ t.toAdd.property
  · rintro _ ⟨j,rfl⟩
    exact h j
  · exact (map_one _).trans (map_one _).symm
  · intro u v hu hv eu ev
    change U.ad x (ofAdd ((⟨u,hu⟩ : Q.rootSpan ℤ) + ⟨v,hv⟩)) =
      U.ad y (ofAdd ((⟨u,hu⟩ : Q.rootSpan ℤ) + ⟨v,hv⟩))
    rw [ofAdd_add,map_mul,map_mul,eu,ev]
  · intro n u hu eu
    change U.ad x (ofAdd (n • (⟨u,hu⟩ : Q.rootSpan ℤ))) =
      U.ad y (ofAdd (n • (⟨u,hu⟩ : Q.rootSpan ℤ)))
    rw [ofAdd_zsmul,map_zpow,map_zpow,eu]

/-- A scalar map on each absolute coroot and each absolute root, in
opposite degrees of the complex. -/
structure ScalarMap (U : AbsoluteTorus Q Z F) (V : AbsoluteTorus Q Z' K)
    (e : Z.Map Z') (w : F →* K) : Prop where
  coroot : ∀ j t, e.f₀ (U.coroot j t) = V.coroot j (w t)
  root : ∀ j v, V.root j (e.f₁ v) = w (U.root j v)

namespace ScalarMap
variable (E : U.ScalarMap V e w) (p : U.Cover) (q : V.Cover)
include E

theorem projection (x : A) : q.π (e.f₀ x) = e.f₁ (p.π x) := by
  have h : q.π.comp e.f₀ = e.f₁.comp p.π := by
    apply p.ext
    intro k t
    apply V.root_ext
    intro j
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,E.coroot,E.root,q.cartan,p.cartan,map_zpow]
  exact DFunLike.congr_fun h x

theorem tuple {O : Type} [Fintype O] (l : O → I) (t : O → F) :
    e.f₀ (∏ k, U.coroot (l k) (t k)) = ∏ k, V.coroot (l k) (w (t k)) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun k _ => E.coroot _ _

end ScalarMap

namespace ScalarMap
variable {D D' L A₀ B₀ H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' L A₀ B₀}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} [Fintype D.I]
  {r : Roots C} {b : C.WallPairs r} {Q₀ : RootDatum D.I X Y}
  {U₀ : AbsoluteTorus Q₀ Z F} {V₀ : AbsoluteTorus Q₀ Z' K}
  (E : U₀.ScalarMap V₀ e w) (p : U₀.Cover) (q : V₀.Cover) (d : b.InDatum Q₀)
include E

theorem chars (l : Bool) (v : B) : b.chars V₀ l (e.f₁ v) =
    Exponential.aux (C.highestLifts r) w (b.chars U₀ l v) := by
  funext k
  exact E.root (b.leg k l) v

theorem cochars (l : Bool) (u : C.highestLifts r → F) : e.f₀ (b.cochars U₀ l u) =
    b.cochars V₀ l (Exponential.aux (C.highestLifts r) w u) :=
  E.tuple (fun k => b.leg k l) u

/-- Both root and coroot pairs commute with the degree-zero map. -/
theorem sc : (d.sc p).Map (d.sc q) e.f₀ (Exponential.aux (C.highestLifts r) w) where
  root₁ x := by
    change b.chars V₀ false (q.π (e.f₀ x)) = _
    rw [E.projection p q]
    exact E.chars (b := b) false _
  root₂ x := by
    change b.chars V₀ true (q.π (e.f₀ x)) = _
    rw [E.projection p q]
    exact E.chars (b := b) true _
  coroot₁ := E.cochars (b := b) false
  coroot₂ := E.cochars (b := b) true

/-- The corresponding map on adjoint coordinates uses the same scalar. -/
theorem ad : (d.ad p).Map (d.ad q) e.f₁ (Exponential.aux (C.highestLifts r) w) where
  root₁ := E.chars (b := b) false
  root₂ := E.chars (b := b) true
  coroot₁ x := by
    change e.f₁ (p.π (b.cochars U₀ false x)) = _
    rw [← E.projection p q,E.cochars]
    rfl
  coroot₂ x := by
    change e.f₁ (p.π (b.cochars U₀ true x)) = _
    rw [← E.projection p q,E.cochars]
    rfl

end ScalarMap
end Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus
