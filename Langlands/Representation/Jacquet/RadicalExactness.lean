import Langlands.Representation.Jacquet.DirectedExactness
import Langlands.Representation.Jacquet.RadicalAverage

/-! # Exactness for coinvariants by a rational unipotent radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Jacquet
open GroupScheme
universe u uK uV uW uX
variable {F : Type u} [Field F] {G P U L : GroupScheme (Spec (CommRingCat.of F))}

/-- The image of any homomorphism into the parabolic normalizes the image of its radical. -/
theorem range_le_normalizer_radical (p : P ⟶ G) (r : U ⟶ P) (hr : IsUnipotentRadical r)
    (l : L ⟶ P) :
    (rationalPoints.map (l ≫ p)).range ≤ Subgroup.normalizer
      ((rationalPoints.map (r ≫ p)).range : Set (rationalPoints G)) := by
  apply Subgroup.le_normalizer_iff.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := hr.isNormal (Over.mk (𝟙 _)) (rationalPoints.map l x)
    (rationalPoints.map r y) (Subgroup.mem_top _) ⟨y, rfl⟩
  refine ⟨z, ?_⟩
  change rationalPoints.map p (rationalPoints.map r z) =
    rationalPoints.map p (rationalPoints.map l x) * rationalPoints.map p (rationalPoints.map r y) *
      (rationalPoints.map p (rationalPoints.map l x))⁻¹
  rw [show rationalPoints.map r z = _ from hz, map_mul, map_mul, map_inv]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Unnormalized coinvariants by the rational radical image, with the action of the
rational image of `l ≫ p`. In particular `l` may be the inclusion of a Levi subgroup. -/
def radicalCoinvariantsFunctor (k : Type uK) [Field k] (hG : IsConnectedReductive G)
    (p : P ⟶ G) (r : U ⟶ P) (hr : IsUnipotentRadical r) (l : L ⟶ P) :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    SmoothRep.{uK, u, uV} k (rationalPoints G) ⥤
      SmoothRep.{uK, u, uV} k (rationalPoints.map (l ≫ p)).range := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  exact smoothCoinvariantsFunctor k (rationalPoints.map (r ≫ p)).range
    (rationalPoints.map (l ≫ p)).range (range_le_normalizer_radical p r hr l)

variable {k : Type uK} [Field k] {V : Type uV} [AddCommGroup V] [Module k V]
  {W : Type uW} [AddCommGroup W] [Module k W]
  {X : Type uX} [AddCommGroup X] [Module k X]
  {ρ : Representation k (rationalPoints G) V} {σ : Representation k (rationalPoints G) W}
  {τ : Representation k (rationalPoints G) X}

/-- Short exactness on Jacquet quotient maps for any subgroup normalizing the
rational radical image. Only the middle representation needs a smoothness hypothesis. -/
theorem map_shortExact_radical (hG : IsConnectedReductive G) (p : P ⟶ G) (r : U ⟶ P)
    (hp : IsParabolicSubgroup p) (hr : IsUnipotentRadical r)
    (hk : IsUnit ((ringChar 𝓀[F] : ℕ) : k)) (M : Subgroup (rationalPoints G))
    (hM : M ≤ Subgroup.normalizer (rationalPoints.map (r ≫ p)).range)
    (i : ρ.IntertwiningMap σ) (q : σ.IntertwiningMap τ)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap) :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let N := (rationalPoints.map (r ≫ p)).range
    IsSmooth σ → Function.Injective (map N M hM i) ∧ Function.Surjective (map N M hM q) ∧
      LinearMap.range (map N M hM i).toLinearMap = LinearMap.ker (map N M hM q).toLinearMap := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact map_shortExact_of_isAveragingCover M hM (isAveragingCover_radical k hG p r hp hr hk)
    i q hi hq hex

/-- Exactness of the unnormalized rational radical coinvariant functor when the
residue characteristic is invertible in the coefficient field. -/
theorem radicalCoinvariantsFunctor_preservesShortExact (hG : IsConnectedReductive G)
    (p : P ⟶ G) (r : U ⟶ P) (hp : IsParabolicSubgroup p) (hr : IsUnipotentRadical r)
    (l : L ⟶ P) (hk : IsUnit ((ringChar 𝓀[F] : ℕ) : k)) :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    SmoothRep.PreservesShortExact (radicalCoinvariantsFunctor.{u, uK, uV} k hG p r hr l) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  intro A B C i q hex
  exact smoothCoinvariantsFunctor_preservesShortExact (rationalPoints.map (l ≫ p)).range
    (range_le_normalizer_radical p r hr l) (isAveragingCover_radical k hG p r hp hr hk) i q hex

end Langlands.Jacquet
