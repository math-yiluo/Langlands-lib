import Langlands.GroupScheme.Rational.RootHeisenbergChartPoints
import Langlands.GroupScheme.VectorBilinearCoordinateChange
import Langlands.GroupScheme.Multiplicative

/-! # A multipliable root group as a vector bilinear coordinate group

Let `N` be a Heisenberg normal form of a multipliable root group `U` with natural vector
coordinates `e` on `V = U/U₂` and `e'` on `U₂`, in which the cocycle is bilinear. The chart
points `incl(w) · sec(x)` identify the points of `U` over every test scheme with the vector
bilinear coordinates `(x, w)`, for the coefficients `b` of the cocycle on the standard basis.
This module proves that the coordinate cocycle is the bilinear form with these coefficients.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂} (N : HeisenbergNormalForm C) {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e' : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}

section Bilinear

variable (hb : IsBilinearVectorPairing e e' N.cocycle)
include hb

theorem chartCocycle_add_left (T : Over (Spec (CommRingCat.of k)))
    (x x' y : Fin d → Γ(T.left, ⊤)) :
    N.chartCocycle e e' T (x + x') y = N.chartCocycle e e' T x y + N.chartCocycle e e' T x' y := by
  have h := (hb T ((e T).symm (Multiplicative.ofAdd x)) ((e T).symm (Multiplicative.ofAdd x'))
    ((e T).symm (Multiplicative.ofAdd y)) 1 0).1
  simp only [chartCocycle, ofAdd_add, map_mul]
  exact h

theorem chartCocycle_add_right (T : Over (Spec (CommRingCat.of k)))
    (x y y' : Fin d → Γ(T.left, ⊤)) :
    N.chartCocycle e e' T x (y + y') = N.chartCocycle e e' T x y + N.chartCocycle e e' T x y' := by
  have h := (hb T ((e T).symm (Multiplicative.ofAdd x)) 1
    ((e T).symm (Multiplicative.ofAdd y)) ((e T).symm (Multiplicative.ofAdd y')) 0).2.1
  simp only [chartCocycle, ofAdd_add, map_mul]
  exact h

theorem chartCocycle_smul_left (T : Over (Spec (CommRingCat.of k)))
    (r : Γ(T.left, ⊤)) (x y : Fin d → Γ(T.left, ⊤)) :
    N.chartCocycle e e' T (r • x) y = r • N.chartCocycle e e' T x y := by
  have h := (hb T ((e T).symm (Multiplicative.ofAdd x)) 1
    ((e T).symm (Multiplicative.ofAdd y)) 1 r).2.2.1
  simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd] at h
  exact h

theorem chartCocycle_smul_right (T : Over (Spec (CommRingCat.of k)))
    (r : Γ(T.left, ⊤)) (x y : Fin d → Γ(T.left, ⊤)) :
    N.chartCocycle e e' T x (r • y) = r • N.chartCocycle e e' T x y := by
  have h := (hb T ((e T).symm (Multiplicative.ofAdd x)) 1
    ((e T).symm (Multiplicative.ofAdd y)) 1 r).2.2.2
  simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd] at h
  exact h

/-- The coordinate cocycle is bilinear: it is determined by its values on the standard basis. -/
theorem chartCocycle_eq_sum (T : Over (Spec (CommRingCat.of k)))
    (x y : Fin d → Γ(T.left, ⊤)) :
    N.chartCocycle e e' T x y =
      ∑ i, ∑ j, (x i * y j) • N.chartCocycle e e' T (Pi.single i 1) (Pi.single j 1) := by
  let B : (Fin d → Γ(T.left, ⊤)) →ₗ[Γ(T.left, ⊤)] (Fin d → Γ(T.left, ⊤)) →ₗ[Γ(T.left, ⊤)]
      (Fin m → Γ(T.left, ⊤)) :=
    LinearMap.mk₂ _ (N.chartCocycle e e' T) (N.chartCocycle_add_left hb T)
      (N.chartCocycle_smul_left hb T) (N.chartCocycle_add_right hb T)
      (N.chartCocycle_smul_right hb T)
  have hx : x = ∑ i, x i • Pi.single i (1 : Γ(T.left, ⊤)) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ j, y j • Pi.single j (1 : Γ(T.left, ⊤)) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  change B x y = _
  conv_lhs => rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  rfl

end Bilinear

section Chart

variable (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
  (hb : IsBilinearVectorPairing e e' N.cocycle)

variable (e e') in
/-- The coefficients of the cocycle on the standard basis, read in `k`. -/
def chartCoefficients : Fin d → Fin d → Fin m → k := fun i j l =>
  (Scheme.ΓSpecIso (CommRingCat.of k)).hom
    (N.chartCocycle e e' (Over.mk (𝟙 _)) (Pi.single i 1) (Pi.single j 1) l)

/-- The chart coefficients read in the global sections of a test scheme. -/
def chartCoeff (T : Over (Spec (CommRingCat.of k))) : Fin d → Fin d → Fin m → Γ(T.left, ⊤) :=
  fun i j l => T.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv
    (N.chartCoefficients e e' i j l))

include he he' in
/-- The coordinate cocycle on basis vectors over a test scheme is the image of its rational
value. -/
theorem chartCocycle_single (T : Over (Spec (CommRingCat.of k))) (i j : Fin d) (l : Fin m) :
    N.chartCocycle e e' T (Pi.single i 1) (Pi.single j 1) l = N.chartCoeff (e := e) (e' := e') T i j l := by
  let f : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk T.hom
  have hsingle : ∀ i : Fin d, (fun l => f.left.appTop ((Pi.single i 1 :
      Fin d → Γ((Over.mk (𝟙 (Spec (CommRingCat.of k)))).left, ⊤)) l)) =
      (Pi.single i 1 : Fin d → Γ(T.left, ⊤)) := by
    intro i
    funext l
    by_cases h : l = i
    · subst h; simp
    · simp [h]
  have hx := comp_symm_ofAdd_of_isNatural he f (Pi.single i 1)
  have hy := comp_symm_ofAdd_of_isNatural he f (Pi.single j 1)
  rw [hsingle] at hx hy
  have key := he' (Over.mk (𝟙 _)) T f (CartesianMonoidalCategory.lift
    ((e _).symm (Multiplicative.ofAdd (Pi.single i 1)))
    ((e _).symm (Multiplicative.ofAdd (Pi.single j 1))) ≫ N.cocycle)
  rw [chartCocycle, ← hx, ← hy, ← CartesianMonoidalCategory.comp_lift_assoc]
  refine (congrFun key l).trans ?_
  change f.left.appTop _ = T.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv
    ((Scheme.ΓSpecIso (CommRingCat.of k)).hom _))
  rw [Iso.hom_inv_id_apply]
  rfl

include he he' hb in
/-- **The coordinate cocycle is the bilinear form of the chart coefficients.** -/
theorem chartCocycle_eq_form (T : Over (Spec (CommRingCat.of k)))
    (x y : Fin d → Γ(T.left, ⊤)) :
    N.chartCocycle e e' T x y =
      VectorBilinearCoordinate.form (N.chartCoeff (e := e) (e' := e') T) x y := by
  rw [N.chartCocycle_eq_sum hb T x y]
  funext l
  simp only [VectorBilinearCoordinate.form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    N.chartCocycle_single he he' T]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem testChartPoint_origin (T : Over (Spec (CommRingCat.of k))) :
    N.testChartPoint e e' T 0 0 = 1 := by
  simp only [testChartPoint, ofAdd_zero, map_one, MonObj.one_comp, N.one_sec, mul_one]

include he he' hb in
/-- Chart points as a homomorphism from vector bilinear coordinates with the chart
coefficients. -/
def chartHom (T : Over (Spec (CommRingCat.of k))) :
    VectorBilinearCoordinate.Coordinates (N.chartCoeff (e := e) (e' := e') T) →* (T ⟶ U.X) where
  toFun p := N.testChartPoint e e' T p.center p.vec
  map_one' := N.testChartPoint_origin T
  map_mul' p p' := by
    change N.testChartPoint e e' T (p.center + p'.center +
        VectorBilinearCoordinate.form _ p.vec p'.vec) (p.vec + p'.vec) = _
    rw [N.testChartPoint_mul, N.chartCocycle_eq_form he he' hb]

include he he' hb in
/-- **Chart points as vector bilinear coordinates.** Over every test scheme the chart points
`(x, w) ↦ incl(w) · sec(x)` identify the vector bilinear coordinates with the chart
coefficients as cocycle with the points of `U`. -/
def chartEquiv (T : Over (Spec (CommRingCat.of k))) :
    VectorBilinearCoordinate.Coordinates (N.chartCoeff (e := e) (e' := e') T) ≃* (T ⟶ U.X) :=
  MulEquiv.ofBijective (N.chartHom he he' hb T)
    ⟨fun p p' h => by
      obtain ⟨h1, h2⟩ := N.testChartPoint_injective e e' h
      exact VectorBilinearCoordinate.Coordinates.ext h2 h1,
    fun g => by
      obtain ⟨w, x, rfl⟩ := N.exists_testChartPoint_eq e e' g
      exact ⟨⟨x, w⟩, rfl⟩⟩

theorem chartEquiv_apply (T : Over (Spec (CommRingCat.of k)))
    (p : VectorBilinearCoordinate.Coordinates (N.chartCoeff (e := e) (e' := e') T)) :
    N.chartEquiv he he' hb T p = N.testChartPoint e e' T p.center p.vec := rfl

end Chart

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
