import Langlands.Endoscopy.Rigid.TorusPointFactorization
import Langlands.Endoscopy.Rigid.TorusTorsionObject
import Langlands.Endoscopy.Rigid.TorusKernelDivision

/-! # Morphisms of `𝒯` into the object `[T[n] → T]` of a torus

For an object `X = [Z → S]` of Kaletha's category `𝒯`, a torus `V` and a homomorphism
`f : S → V`, if `n` kills `Z` then `f` extends to a morphism of `𝒯` from `X` to
`torusTorsionObject V n = [V[n] → V]` (whose quotient map is `[n] : V → V`).
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- **A homomorphism of tori as a morphism of `𝒯` into `[V[n] → V]`.** Let `X = [Z → S]` be a
valid object of `𝒯`, `V` a torus and `f : S → V` a homomorphism, and let `n` kill every point of
`Z`. Then there are `f̄ : S̄ → V` with `q ≫ f̄ = f ≫ [n]` and `g : Z → V[n]` with
`z ≫ f = g ≫ ι`, i.e. `(f, f̄, g)` is a morphism `X → torusTorsionObject V n` of `𝒯`. -/
theorem exists_torusTorsionObject_hom [CharZero F] [IsSepClosure F K] (X : TorusObject F)
    (hX : X.IsValid K) (V : CommGroupScheme (Spec (CommRingCat.of F))) (hV : IsTorus V.toGrp)
    (f : X.S ⟶ V) (n : ℕ)
    (hn : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ X.Z.X), x ^ n = 1) :
    ∃ (fbar : X.Sbar ⟶ V) (g : X.Z ⟶ (torusTorsionObject V n).Z),
      X.z ≫ CommGroupScheme.groupHom f = g ≫ (torusTorsionObject V n).z ∧
      X.q ≫ fbar = f ≫ (torusTorsionObject V n).q := by
  have := hX.mono
  have hp : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ X.Z.X),
      (x ≫ X.z.hom.hom ≫ (CommGroupScheme.groupHom f).hom.hom) ^ n = 1 := by
    intro U x
    rw [← MonObj.pow_comp, hn U x, MonObj.one_comp]
  obtain ⟨g, hg⟩ := torusTorsionObject_factor X.z f n hp
  -- `f ≫ [n]` kills the kernel `Z(K)` of `q` on `K`-points
  have hpow : ∀ w : affinePoints X.S.toGrp (CommAlgCat.of F K), w ∈ pointSubgroup K X.z →
      affinePointsTarget X.S.toGrp (CommGroupScheme.groupHom (f ≫ ((n : ℤ) • 𝟙 V)))
        (CommAlgCat.of F K) w = 1 := by
    rintro w ⟨y, rfl⟩
    simp only [affinePointsTarget_apply]
    rw [natCast_zsmul, comp_groupHom_comp_nsmul, Category.assoc]
    exact hp _ y
  obtain ⟨fbar, hfbar, -⟩ := exists_hom_factor_of_points (K := K) hX.isTorus hX.isTorus
    hX.isTorus_bar hV X.q X.q (f ≫ ((n : ℤ) • 𝟙 V)) (f ≫ ((n : ℤ) • 𝟙 V))
    (fun u => by
      obtain ⟨x, hx⟩ := hX.surjective u
      exact ⟨x, 1, by rw [map_one, mul_one, hx]⟩)
    (fun x y hxy => by
      rw [← map_mul] at hxy ⊢
      exact hpow _ ((hX.ker _).mp hxy))
  exact ⟨fbar, g, hg, hfbar⟩

end Langlands.Endoscopy.Rigid
