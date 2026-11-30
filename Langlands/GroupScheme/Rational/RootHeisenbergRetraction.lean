import Langlands.GroupScheme.Rational.RootHeisenbergChartPoints
import Langlands.GroupScheme.Examples.SU3RootUnitaryChartUpgrade

/-! # Retractions of a multipliable root group onto its doubled root group

For a Heisenberg normal form of a multipliable root group `U = U_a`, with vector coordinates `e`
on the quotient `V = U / U_{2a}` and `e'` on `U₂ = U_{2a}`, every point of `U` over every test
scheme is uniquely a chart point `incl(w) · sec(x)`. For a quadratic map `Q` with coefficients
in the base field, the point of `U₂` with coordinates `w + Q(x)` attached to the universal
point of `U` is a morphism of schemes `ρ_Q : U → U₂`. When `e` and `e'` are natural in the test
scheme (`IsNaturalVectorCoordinates`), `ρ_Q` sends every chart point `incl(w) · sec(x)` to the
point of `U₂` with coordinates `w + Q(x)`, and it is a retraction of the inclusion `U₂ → U`.
No compatibility of `ρ_Q` with the group laws is stated.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

open UnitaryChartUpgrade SU3Root.WeilChart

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
    (c : Fin d → Fin d → Fin m → k)

/-- The doubled-root part `w` of a point `g = incl(w) · sec(q g)`. -/
def doublePart {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ U.X) : T ⟶ U₂.X :=
  Classical.choose (N.exists_eq_mul_sec g)

theorem doublePart_spec {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ U.X) :
    g = (N.doublePart g ≫ N.inclusion.hom.hom) * ((g ≫ C.q.hom.hom) ≫ N.sec) :=
  Classical.choose_spec (N.exists_eq_mul_sec g)

/-- The doubled-root part is determined by the decomposition. -/
theorem doublePart_eq {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ U.X) (w : T ⟶ U₂.X)
    (hw : g = (w ≫ N.inclusion.hom.hom) * ((g ≫ C.q.hom.hom) ≫ N.sec)) :
    N.doublePart g = w := by
  have h := (N.doublePart_spec g).symm.trans hw
  have h' : N.doublePart g ≫ N.inclusion.hom.hom = w ≫ N.inclusion.hom.hom := mul_right_cancel h
  let := N.mono_inclusion
  exact (cancel_mono _).1 h'

/-- The quadratic map `Q` with coefficients `c`, on coordinate vectors over a test scheme. -/
def quadMap (T : Over (Spec (CommRingCat.of k))) (x : Fin d → Γ(T.left, ⊤)) :
    Fin m → Γ(T.left, ⊤) :=
  quad (sections k T) c x

/-- The value `w + Q(x)` of the retraction on a test point with chart coordinates `(w, x)`. -/
def retractionPoint {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ U.X) : T ⟶ U₂.X :=
  (e' T).symm (Multiplicative.ofAdd ((e' T (N.doublePart g)).toAdd +
    quadMap c T (e T (g ≫ C.q.hom.hom)).toAdd))

/-- **The retraction** `ρ_Q : U → U₂`, the value of `retractionPoint` on the universal point. -/
def retraction : U.X ⟶ U₂.X :=
  N.retractionPoint e e' c (𝟙 U.X)

variable {e e'}

theorem doublePart_comp {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T) (g : T ⟶ U.X) :
    N.doublePart (f ≫ g) = f ≫ N.doublePart g := by
  apply N.doublePart_eq
  conv_lhs => rw [N.doublePart_spec g]
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← Category.assoc]

/-- The retraction on every test point is `retractionPoint`. -/
theorem comp_retraction (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
    {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ U.X) :
    g ≫ N.retraction e e' c = N.retractionPoint e e' c g := by
  rw [retraction, retractionPoint, retractionPoint, comp_symm_ofAdd_of_isNatural he' g]
  refine congrArg (fun z => (e' T).symm (Multiplicative.ofAdd z)) ?_
  let f : sections k U.X →ₐ[k] sections k T := ((algΓ (CommRingCat.of k)).map g).unop.hom
  have h2 : g ≫ N.doublePart (𝟙 U.X) = N.doublePart g := by
    rw [← N.doublePart_comp, Category.comp_id]
  have hw : (e' T (N.doublePart g)).toAdd =
      fun l => f ((e' U.X (N.doublePart (𝟙 U.X))).toAdd l) := by
    rw [← h2]
    exact he' U.X T g (N.doublePart (𝟙 U.X))
  have h3 := he U.X T g C.q.hom.hom
  have hq : quadMap c T (e T (g ≫ C.q.hom.hom)).toAdd =
      fun l => f (quadMap c U.X (e U.X (𝟙 U.X ≫ C.q.hom.hom)).toAdd l) := by
    rw [Category.id_comp, h3]
    exact quad_map f c _
  rw [hw, hq]
  funext l
  simp only [Pi.add_apply]
  exact map_add f _ _

/-- The doubled-root part of a chart point. -/
theorem doublePart_testChartPoint (T : Over (Spec (CommRingCat.of k))) (w : Fin m → Γ(T.left, ⊤))
    (x : Fin d → Γ(T.left, ⊤)) :
    N.doublePart (N.testChartPoint e e' T w x) = (e' T).symm (Multiplicative.ofAdd w) := by
  apply N.doublePart_eq
  rw [testChartPoint_comp_q]
  rfl

/-- **The retraction in chart coordinates**: `incl(w) · sec(x) ↦ w + Q(x)`. -/
theorem testChartPoint_comp_retraction (he : IsNaturalVectorCoordinates e)
    (he' : IsNaturalVectorCoordinates e') (T : Over (Spec (CommRingCat.of k)))
    (w : Fin m → Γ(T.left, ⊤)) (x : Fin d → Γ(T.left, ⊤)) :
    N.testChartPoint e e' T w x ≫ N.retraction e e' c =
      (e' T).symm (Multiplicative.ofAdd (w + quadMap c T x)) := by
  rw [N.comp_retraction c he he', retractionPoint, N.doublePart_testChartPoint,
    testChartPoint_comp_q]
  simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd]

private theorem quadMap_zero (T : Over (Spec (CommRingCat.of k))) :
    quadMap c T (0 : Fin d → Γ(T.left, ⊤)) = 0 := by
  funext l
  change ∑ s, ∑ t, (0 : Fin d → sections k T) s * (0 : Fin d → sections k T) t *
    algebraMap k (sections k T) (c s t l) = 0
  simp

/-- Chart points with vanishing quotient coordinate are points of the doubled root group. -/
theorem testChartPoint_zero (T : Over (Spec (CommRingCat.of k))) (w : Fin m → Γ(T.left, ⊤)) :
    N.testChartPoint e e' T w 0 = (e' T).symm (Multiplicative.ofAdd w) ≫ N.inclusion.hom.hom := by
  rw [testChartPoint, ofAdd_zero, map_one, N.one_sec, mul_one]

/-- **The retraction is a retraction of the inclusion** `U₂ → U`. -/
theorem inclusion_comp_retraction (he : IsNaturalVectorCoordinates e)
    (he' : IsNaturalVectorCoordinates e') :
    N.inclusion.hom.hom ≫ N.retraction e e' c = 𝟙 U₂.X := by
  have h := N.testChartPoint_zero (e := e) (e' := e') U₂.X (e' U₂.X (𝟙 U₂.X)).toAdd
  rw [ofAdd_toAdd, MulEquiv.symm_apply_apply, Category.id_comp] at h
  rw [← h, N.testChartPoint_comp_retraction c he he', quadMap_zero, add_zero, ofAdd_toAdd,
    MulEquiv.symm_apply_apply]

/-- On rational chart points the retraction, followed by the inclusion, is
`incl(w) · sec(x) ↦ incl(w + Q(x))`. -/
theorem chartPoint_comp_retraction_comp_inclusion (he : IsNaturalVectorCoordinates e)
    (he' : IsNaturalVectorCoordinates e') (x : Fin d → k) (w : Fin m → k) :
    (N.chartPoint e e' x w ≫ N.retraction e e' c) ≫ N.inclusion.hom.hom =
      N.chartPoint e e' 0 (w + quad k c x) := by
  let T : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  let φ : k →ₐ[k] sections k T :=
    { (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom with
      commutes' := fun _ => rfl }
  have hq : quadMap c T (fun l => (Scheme.ΓSpecIso (CommRingCat.of k)).inv (x l)) =
      fun l => (Scheme.ΓSpecIso (CommRingCat.of k)).inv (quad k c x l) :=
    quad_map φ c x
  rw [chartPoint_eq_testChartPoint, chartPoint_eq_testChartPoint,
    N.testChartPoint_comp_retraction c he he', ← N.testChartPoint_zero (e := e)]
  congr 1
  · funext l
    simp only [Pi.add_apply, map_add]
    rw [hq]
  · funext l
    simp

/-- On rational chart points the retraction, followed by the inclusion, is
`incl(w) · sec(x) ↦ incl(w + Q(x))`, written without the quotient coordinate. -/
theorem chartPoint_comp_retraction_comp_inclusion' (he : IsNaturalVectorCoordinates e)
    (he' : IsNaturalVectorCoordinates e') (x : Fin d → k) (w : Fin m → k) :
    (N.chartPoint e e' x w ≫ N.retraction e e' c) ≫ N.inclusion.hom.hom =
      (rationalVectorCoordinates e').symm (Multiplicative.ofAdd (w + quad k c x)) ≫
        N.inclusion.hom.hom := by
  rw [N.chartPoint_comp_retraction_comp_inclusion c he he', HeisenbergNormalForm.chartPoint,
    ofAdd_zero, map_one, N.one_sec, mul_one]

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

namespace Langlands.GroupScheme.RelativeRoot

open SU3Root

/-! ### Unitary chart data -/

section ChartData

variable (k : Type u) [Field k] (U : GroupScheme (Spec (CommRingCat.of k))) (d m : ℕ)
    (E L : Type u) [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] [FiniteDimensional k E] [Algebra.IsQuadraticExtension E L]
    [Algebra.IsSeparable E L]

/-- Unitary chart data for a group `U` with quotient coordinates of dimension `d` and doubled-root
coordinates of dimension `m`: `k`-linear maps `A`, `B` and a `k`-bilinear map `H` on `L`, with
`A` bijective, and a homomorphism `ψ : R_{E/k} U_{L/E} → U`. -/
structure UnitaryChartData where
  /-- The linear part of the chart. -/
  A : L →ₗ[k] (Fin d → k)
  /-- The central part of the chart. -/
  B : L →ₗ[k] (Fin m → k)
  /-- The quadratic part of the chart. -/
  H : L →ₗ[k] L →ₗ[k] (Fin m → k)
  bijective_A : Function.Bijective A
  /-- The homomorphism `R_{E/k} U_{L/E} → U`. -/
  ψ : AffineWeil.groupScheme k E (unitaryParameterGroup E L) ⟶ U

variable {k U d m E L} {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U₂ : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂}

/-- The homomorphism `ψ` sends the rational point of `(u, v)` to the chart point
`incl(B v + H(u, u)) · sec(A u)` of the Heisenberg normal form `N` in the coordinates `e`, `e'`. -/
def UnitaryChartData.IsChart (D : UnitaryChartData k U d m E L) (N : HeisenbergNormalForm C)
    (e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤)))
    (e' : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))) : Prop :=
  ∀ p : rationalParameters E L,
    rationalPoints.map D.ψ
        ((AffineWeil.sectionsEquiv k E (unitaryParameterGroup E L)).symm
          ((unitaryRationalPointsEquiv E L).symm p)) =
      N.chartPoint e e' (D.A p.first) (D.B p.second + D.H p.first p.first)

end ChartData

end Langlands.GroupScheme.RelativeRoot
