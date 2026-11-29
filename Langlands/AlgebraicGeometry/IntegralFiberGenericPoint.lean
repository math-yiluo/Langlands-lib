import Langlands.AlgebraicGeometry.DivisorialValuationRestriction
import Langlands.AlgebraicGeometry.RationalMapDivisorExtension
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Generic points of irreducible fibres -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

variable {X Y W Z : Scheme.{u}}

/-- The generic point of an irreducible fibre, viewed in the total scheme. -/
def fiberGenericPoint (f : X ⟶ Y) (y : Y) [IrreducibleSpace (f.fiber y)] : X :=
  f.fiberι y (genericPoint (f.fiber y))

@[simp]
theorem fiberGenericPoint_image (f : X ⟶ Y) (y : Y) [IrreducibleSpace (f.fiber y)] :
    f (fiberGenericPoint f y) = y :=
  (f.fiberHomeo y (genericPoint (f.fiber y))).property

theorem fiberGenericPoint_specializes (f : X ⟶ Y) (y : Y) [IrreducibleSpace (f.fiber y)]
    (x : X) (h : f x = y) : fiberGenericPoint f y ⤳ x := by
  have hx : x ∈ Set.range (f.fiberι y) := by
    rw [f.range_fiberι]
    exact h
  obtain ⟨z, rfl⟩ := hx
  exact (genericPoint_specializes z).map (f.fiberι y).continuous

/-- The generic point over a point that is itself generic in its fibre is
the generic point of the composite fibre. -/
theorem fiberGenericPoint_comp (f : X ⟶ Y) (g : Y ⟶ Z) (y : Y)
    [IrreducibleSpace (f.fiber y)] [IrreducibleSpace ((f ≫ g).fiber (g y))]
    (hy : ∀ v : Y, v ⤳ y → g v = g y → v = y) :
    fiberGenericPoint (f ≫ g) (g y) = fiberGenericPoint f y := by
  let x := fiberGenericPoint f y
  let z := fiberGenericPoint (f ≫ g) (g y)
  have hx : f x = y := fiberGenericPoint_image f y
  have hz : (f ≫ g) z = g y := fiberGenericPoint_image (f ≫ g) (g y)
  have hzx : z ⤳ x := fiberGenericPoint_specializes (f ≫ g) (g y) x
    (by rw [Scheme.Hom.comp_apply, hx])
  have hfz : f z = y := hy (f z) (hx ▸ hzx.map f.continuous) hz
  exact (hzx.antisymm (fiberGenericPoint_specializes f y z hfz)).eq

/-- A commutative square that is surjective on the two specified fibres
maps their generic points to one another. -/
theorem map_fiberGenericPoint {f : X ⟶ Y} {g : W ⟶ Z} (j : X ⟶ W) (b : Y ⟶ Z)
    (h : j ≫ g = f ≫ b) (y : Y)
    [IrreducibleSpace (f.fiber y)] [IrreducibleSpace (g.fiber (b y))]
    (hs : ∀ w : W, g w = b y → ∃ x : X, f x = y ∧ j x = w) :
    j (fiberGenericPoint f y) = fiberGenericPoint g (b y) := by
  let ξ := fiberGenericPoint f y
  let η := fiberGenericPoint g (b y)
  have hi : g (j ξ) = b y := by
    change (j ≫ g) ξ = _
    rw [h, Scheme.Hom.comp_apply, fiberGenericPoint_image]
  obtain ⟨x, hx, hJ⟩ := hs η (fiberGenericPoint_image g (b y))
  have hh : j ξ ⤳ η := hJ ▸ (fiberGenericPoint_specializes f y x hx).map j.continuous
  exact (hh.antisymm (fiberGenericPoint_specializes g (b y) (j ξ) hi)).eq

theorem map_fiberGenericPoint_of_isPullback {f : X ⟶ Y} {g : W ⟶ Z}
    {j : X ⟶ W} {b : Y ⟶ Z} (h : IsPullback j f g b) (y : Y)
    [IrreducibleSpace (f.fiber y)] [IrreducibleSpace (g.fiber (b y))] :
    j (fiberGenericPoint f y) = fiberGenericPoint g (b y) :=
  map_fiberGenericPoint j b h.w y (fun w hw ↦ by
    obtain ⟨x, hx, hy⟩ := Scheme.exists_preimage_of_isPullback h w y hw
    exact ⟨x, hy, hx⟩)

theorem asFiber_eq_genericPoint (f : X ⟶ Y) [GeometricallyIntegral f] (y : Y) :
    f.asFiber (fiberGenericPoint f y) =
      genericPoint (f.fiber (f (fiberGenericPoint f y))) := by
  obtain e := fiberGenericPoint_image f y
  generalize h : fiberGenericPoint f y = ξ at e ⊢
  subst y
  apply (f.fiberι (f ξ)).isEmbedding.injective
  rw [f.fiberι_asFiber]
  exact h.symm

/-- A point with a discrete valuation stalk has only its own point and
the generic point as generizations. -/
theorem eq_or_genericPoint_of_specializes_dvr [IsIntegral X] (x z : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (h : z ⤳ x) :
    z = x ∨ z = genericPoint X := by
  let R := X.presheaf.stalk x
  let i := X.fromSpecStalk x
  have hz : z ∈ Set.range i := by
    rw [Scheme.range_fromSpecStalk]
    exact h
  obtain ⟨v, rfl⟩ := hz
  by_cases hv : v.asIdeal = ⊥
  · right
    have he : v = genericPoint (Spec R) := by
      rw [genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext hv
    rw [he]
    have hi : genericPoint X ∈ Set.range i := by
      rw [Scheme.range_fromSpecStalk]
      exact genericPoint_specializes x
    have : IsDominant i := by
      obtain ⟨w, hw⟩ := hi
      exact ⟨PointTopology.denseRange_of_isGenericPoint
        (a := w) (hw.symm ▸ genericPoint_spec X)⟩
    exact dominant_map_genericPoint i
  · left
    have hm : v.asIdeal.IsMaximal := v.isPrime.isMaximal hv
    have he : v = IsLocalRing.closedPoint R :=
      PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hm)
    rw [he]
    exact Scheme.fromSpecStalk_closedPoint

theorem eq_of_specializes_dvr_same_fiber {Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (x z : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (h : z ⤳ x)
    (hx : f x ≠ genericPoint Y) (hz : f z = f x) : z = x := by
  rcases eq_or_genericPoint_of_specializes_dvr x z h with e | e
  · exact e
  · exact (hx (hz.symm.trans (e ▸ dominant_map_genericPoint f))).elim

end Langlands.AlgebraicGeometry
