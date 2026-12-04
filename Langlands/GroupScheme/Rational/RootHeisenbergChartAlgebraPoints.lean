import Langlands.GroupScheme.Rational.RootHeisenbergChartLie
import Langlands.GroupScheme.IntegralModel.AffineWeilPoints

/-! # Heisenberg chart points over commutative algebras

For a Heisenberg normal form of a multipliable relative root group `U` over a field `k`, with
vector coordinates `e` on `V = U / U_{2a}` and `e'` on `U_{2a}`, the chart point
`incl(z) · sec(v)` is defined over every commutative `k`-algebra `T` and coordinates with
values in `T`. These points are natural in `T`; over `T = k` they are the rational chart
points. A polynomial curve over `k[X]` whose coordinates are linear in `X`, apart from a
quadratic term in the second coordinate, evaluates at `X = ε b` in the dual numbers to the
first-order point with chart coordinates `(ε b v, ε b z)`. Finally, the differential of a
composite `ψ ≫ j'` sends a tangent vector whose image under `ψ` is a chart tangent to the
image of that chart tangent under the differential of `j'`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂} (N : HeisenbergNormalForm C) {d m : ℕ}
    (e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤)))
    (e' : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤)))

/-- The chart point `incl(z) · sec(v)` over `Spec T`, for a commutative `k`-algebra `T` and
coordinates `v` on the quotient and `z` on the doubled root group with values in `T`. -/
def algebraChartPoint (T : Type u) [CommRing T] [Algebra k T]
    (v : Fin d → T) (z : Fin m → T) : Lie.AffinePoints U T :=
  N.testChartPoint e e' ((algSpec (CommRingCat.of k)).obj
    (op (CommAlgCat.of (CommRingCat.of k) T)))
    (fun l => (Scheme.ΓSpecIso (CommRingCat.of T)).inv (z l))
    (fun l => (Scheme.ΓSpecIso (CommRingCat.of T)).inv (v l))

variable {e e'} (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')

include he he' in
/-- Algebra chart points are natural in the coefficient algebra. -/
theorem affineMap_algebraChartPoint {T T' : Type u} [CommRing T] [CommRing T']
    [Algebra k T] [Algebra k T'] (f : T →ₐ[k] T') (v : Fin d → T) (z : Fin m → T) :
    Lie.affineMap U f (N.algebraChartPoint e e' T v z) =
      N.algebraChartPoint e e' T' (fun l => f (v l)) (fun l => f (z l)) := by
  have h (y : T) : ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op).left.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of T)).inv y) =
      (Scheme.ΓSpecIso (CommRingCat.of T')).inv (f y) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom f.toRingHom)) y).symm
  rw [Lie.affineMap_apply, algebraChartPoint, algebraChartPoint]
  refine (N.comp_testChartPoint he he' _ _ _).trans ?_
  congr 1 <;> funext l <;> exact h _

include he he' in
/-- Over `T = k` the algebra chart points are the rational chart points. -/
theorem algebraChartPoint_self (v : Fin d → k) (z : Fin m → k) :
    N.algebraChartPoint e e' k v z =
      AffineWeil.sectionsCoeffEquiv k U (N.chartPoint e e' v z) := by
  have h (g : rationalPoints U) : AffineWeil.sectionsCoeffEquiv k U g =
      (ringTestSelfIso k).hom ≫ g := by
    apply Over.OverMorphism.ext
    rw [AffineWeil.sectionsCoeffEquiv_left, Over.comp_left]
    exact (Category.id_comp _).symm
  rw [h, chartPoint_eq_testChartPoint, N.comp_testChartPoint he he']
  simp only [algebraChartPoint, show (ringTestSelfIso k).hom.left = 𝟙 _ from rfl]
  rfl

include he he' in
/-- Let `ψ : W → U` and `j' : U → H'` compose to `f`. If a tangent vector `X` of `W` is sent
by `ψ` to the chart tangent with coordinates `(ε v, ε c)`, then the differential of `f` sends
`X` to the image of `lieOf v c` under the differential of `j'`. The coefficient rings of the
two sides are independent. -/
theorem map_eq_map_lieOf_of_val (hb : IsBilinearVectorPairing e e' N.cocycle)
    {W H' : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom W.X.hom] [IsAffineHom U.X.hom] [IsAffineHom H'.X.hom]
    (R R' : Type u) [CommRing R] [Algebra R k] [CommRing R'] [Algebra R' k]
    (ψ : W ⟶ U) (j' : U ⟶ H') (f : W ⟶ H') (hf : ψ ≫ j' = f)
    (X : GenericLie R W) (v : Fin d → k) (c : Fin m → k)
    (hX : (Additive.toMul X).val ≫ ψ.hom.hom = liePoint he he' hb v c) :
    GenericLie.map R f X = GenericLie.map R' j' (lieOf he he' hb R' v c) := by
  subst hf
  apply Additive.toMul.injective
  apply Subtype.ext
  change (Additive.toMul X).val ≫ (ψ ≫ j').hom.hom = liePoint he he' hb v c ≫ j'.hom.hom
  rw [← hX, Grp.comp_hom_hom, Category.assoc]

variable (hb : IsBilinearVectorPairing e e' N.cocycle)

include he he' hb in
/-- The polynomial curve with coordinates `(v X, z X + q X²)` evaluates at `X = ε b` to the
first-order point with chart coordinates `(ε b v, ε b z)`. -/
theorem affineMap_algebraChartPoint_dualNumber (v : Fin d → k) (z q : Fin m → k) (b : k) :
    Lie.affineMap U (aeval (TrivSqZeroExt.inr b : DualNumber k))
      (N.algebraChartPoint e e' k[X] (fun l => Polynomial.C (v l) * X)
        (fun l => Polynomial.C (z l) * X + Polynomial.C (q l) * X ^ 2)) =
      liePoint he he' hb (b • v) (b • z) := by
  rw [N.affineMap_algebraChartPoint he he', liePoint, chartEquiv_apply]
  have hl (c : k) :
      aeval (TrivSqZeroExt.inr b : DualNumber k) (Polynomial.C c * X) =
        TrivSqZeroExt.inr (b * c) := by
    rw [map_mul, aeval_C, aeval_X]
    change (TrivSqZeroExt.inl c : DualNumber k) * TrivSqZeroExt.inr b = _
    rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_comm]
  have hq (c : k) :
      aeval (TrivSqZeroExt.inr b : DualNumber k) (Polynomial.C c * X ^ 2) = 0 := by
    rw [map_mul, map_pow, aeval_X, pow_two, TrivSqZeroExt.inr_mul_inr, mul_zero]
  simp only [algebraChartPoint, epsSection, dualSections, Pi.smul_apply, smul_eq_mul,
    map_add, hl, hq, add_zero]
  rfl

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
