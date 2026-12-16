import Langlands.GroupScheme.Loop.Integrality
import Langlands.GroupScheme.IntegralModel.LieLatticePointDescent

/-! Detection of disc points after an injective change of coefficients. -/

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}

private theorem restriction_injective (A : CommAlgCat.{u} k) :
    Function.Injective ((restrict k).app A).hom :=
  HahnSeries.ofPowerSeries_injective

private theorem reflect_series (f : A ⟶ B) (hf : Function.Injective f.hom)
    (x : LaurentSeries A) (hx : puncturedMap f x ∈ ((restrict k).app B).hom.range) :
    x ∈ ((restrict k).app A).hom.range := by
  obtain ⟨y, hy⟩ := hx
  change PowerSeries B at y
  change (y : LaurentSeries B) = laurentMap f x at hy
  refine ⟨PowerSeries.mk (fun n => x.coeff (n : ℤ)), ?_⟩
  change ((PowerSeries.mk (fun n => x.coeff (n : ℤ)) : PowerSeries A) : LaurentSeries A) = x
  ext n
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_mk]
  split
  · rename_i hn
    apply hf
    rw [map_zero, ← laurentMap_coeff, ← hy, PowerSeries.coeff_coe, ite_eq_left hn]
  · rename_i hn
    rw [Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt hn)]

private theorem reflect_points (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffine G.X.left] (f : A ⟶ B) (hf : Function.Injective f.hom) (g : (loop G).obj A) :
    (loop G).map f g ∈ integral G B ↔ g ∈ integral G A := by
  constructor
  · rintro ⟨z, hz⟩
    exact AffinePointDescent.exists_affineMap_eq_of_square (G := G)
      ((restrict k).app A).hom (restriction_injective A) (puncturedMap f)
      ((restrict k).app B).hom (reflect_series f hf) g z hz.symm
  · rintro ⟨z, rfl⟩
    exact ⟨(positive G).map f z, ConcreteCategory.congr_hom ((inclusion G).naturality f) z⟩

/-- Positive loops embed and integral cosets separate after injective coefficient extension. -/
theorem integrality : IntegralityStatement.{u} := by
  intro k G hG A
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  refine ⟨AffinePointDescent.affineMap_injective (G := G) ((restrict k).app A).hom
    (restriction_injective A), ?_⟩
  intro B f hf
  refine ⟨reflect_points G f hf, ?_⟩
  intro a b
  refine Quotient.inductionOn₂' a b ?_
  intro x y
  change ((loop G).map f x : Cosets G B) = (loop G).map f y → (x : Cosets G A) = y
  rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul, reflect_points G f hf]
  exact id

end Langlands.GroupScheme.Loop
