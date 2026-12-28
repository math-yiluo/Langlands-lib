import Langlands.Endoscopy.Weighted.FiniteDegreeGroup
import Langlands.Endoscopy.Weighted.DegreeFibreDecomposition

/-! # The relative degree sequence on geometric points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme GaloisPoint GaloisPointComparison IdentityComponent
open Nonstandard CentralProjection ToralMonodromy
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000
universe u

namespace RelativeDegree
variable {I W : Type*} [PartialOrder I] [OrderBot I] [AddCommGroup W]
    {D : BasedDatum} {Γ : Type*} [Group Γ] (m : Γ →* D.datum.Aut)
    {P : CenterPresentation I D.Y W} (E : P.EllipticRelations)
    (he : centerRelations D m ∅ = E.equations) (L : I)

include he in
private theorem below : (project m).toAddMonoidHom.ker ≤ P.q.ker := by
  change (LinearMap.ker (project m)).toAddSubgroup ≤ P.q.ker
  rw [project_relations, he]
  exact E.le.trans P.base

/-- The projection to the common additive space descends through monodromy. -/
def projected : Classes m →+ W :=
  (project m).toAddMonoidHom.liftOfSurjective (project_surjective m) ⟨P.q, below m E he⟩

theorem projected_apply (y : D.Y) : projected m E he (project m y) = P.q y := by
  unfold projected AddMonoidHom.liftOfSurjective
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

include he in
theorem degree_zero_iff (y : D.Y) : degree m (project m y) = 0 ↔
    y ∈ latticeSaturation (P.relations ⊥) := by
  rw [← E.saturation, ← he, ← project_relations]
  constructor
  · intro h
    refine ⟨degreeOrder m, degreeOrder_pos m, ?_⟩
    change project m (degreeOrder m • y) = 0
    rw [map_nsmul, killed_iff_degree_zero, h]
  · rintro ⟨n, hn, hy⟩
    change project m (n • y) = 0 at hy
    have h := congrArg (degree m) hy
    rw [map_nsmul, map_nsmul, map_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hn.ne'

variable {k : Type u} [Field k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] (f : componentGroup k G ≃* Multiplicative (Classes m))

/-- Restrict to components arising from the saturated relations at the given Levi. -/
def points (P : CenterPresentation I D.Y W) : Subgroup (geometricPoints k G) :=
  ((latticeSaturation (P.relations L)).map (project m).toAddMonoidHom).toSubgroup.comap
    (f.toMonoidHom.comp (componentProjection k G))

theorem mem_points (z : geometricPoints k G) : z ∈ points m L G f P ↔
    ∃ y ∈ latticeSaturation (P.relations L), project m y = (f (componentProjection k G z)).toAdd :=
  Iff.rfl

/-- Relative degree in the projected saturated lattice. -/
def value : points m L G f P →* Multiplicative (P.saturatedImage L) where
  toFun z := Multiplicative.ofAdd
    ⟨projected m E he (f (componentProjection k G z.val)).toAdd, by
      obtain ⟨y,hy,hy'⟩ := (mem_points m L G f z.val).mp z.property
      exact ⟨y,hy, by rw [← hy', projected_apply]⟩⟩
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change projected m E he (f (componentProjection k G 1)).toAdd = 0
    simp
  map_mul' z w := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change projected m E he (f (componentProjection k G (z.val * w.val))).toAdd =
      projected m E he (f (componentProjection k G z.val)).toAdd +
      projected m E he (f (componentProjection k G w.val)).toAdd
    simp

theorem value_apply (z : points m L G f P) : (value m E he L G f z).toAdd.val =
    projected m E he (f (componentProjection k G z.val)).toAdd := rfl

theorem surjective : Function.Surjective (value m E he L G f) := by
  intro v
  obtain ⟨y,hy,hy'⟩ := v.toAdd.property
  obtain ⟨z,hz⟩ := (pointComponents k G).1 (f.symm (Multiplicative.ofAdd (project m y)))
  have h : (f (componentProjection k G z)).toAdd = project m y := by rw [hz, f.apply_symm_apply]; rfl
  refine ⟨⟨z, (mem_points m L G f z).mpr ⟨y,hy,h.symm⟩⟩, Multiplicative.toAdd.injective ?_⟩
  apply Subtype.ext
  rw [value_apply]
  exact (congrArg (projected m E he) h).trans ((projected_apply m E he y).trans hy')

include he in
private theorem contains (z : geometricPoints k (degreeGroup G m)) :
    ComponentPower.points G (degreeOrder m) z ∈ points m L G f P := by
  let x := ComponentPower.points G (degreeOrder m) z
  obtain ⟨y,hy⟩ := project_surjective m (f (componentProjection k G x)).toAdd
  have hd := (mem_degreeGroup G m f x).mp ⟨z,rfl⟩
  rw [← hy, degree_zero_iff m E he] at hd
  obtain ⟨n,hn,h⟩ := hd
  exact (mem_points m L G f x).mpr ⟨y,⟨n,hn,P.mono bot_le h⟩,hy⟩

/-- The inclusion of the geometric points of the degree-zero group. -/
def inclusion : geometricPoints k (degreeGroup G m) →* points m L G f P :=
  (ComponentPower.points G (degreeOrder m)).codRestrict _ (contains m E he L G f)

theorem injective : Function.Injective (inclusion m E he L G f) :=
  fun _ _ h => ComponentPower.points_injective G (degreeOrder m) (congrArg Subtype.val h)

variable [Module ℚ W]

theorem exact_at_points (z : points m L G f P) :
    z ∈ (inclusion m E he L G f).range ↔ value m E he L G f z = 1 := by
  have h : z ∈ (inclusion m E he L G f).range ↔
      z.val ∈ (ComponentPower.points G (degreeOrder m)).range := by
    exact ⟨fun ⟨w,hw⟩ => ⟨w,congrArg Subtype.val hw⟩, fun ⟨w,hw⟩ => ⟨w,Subtype.ext hw⟩⟩
  obtain ⟨y,hy,hy'⟩ := (mem_points m L G f z.val).mp z.property
  rw [h, mem_degreeGroup G m f, ← hy', degree_zero_iff m E he, ← P.ker_inf_saturation L,
    ← Multiplicative.toAdd.injective.eq_iff, Subtype.ext_iff, value_apply, ← hy', projected_apply]
  exact ⟨fun hz => hz.1, fun hz => ⟨hz,hy⟩⟩

theorem restriction {X Y A : Type*} [AddCommGroup A]
    [MulAction (points m L G f P) X] [MulAction (geometricPoints k (degreeGroup G m)) Y]
    (r : P.saturatedImage L ≃+ A) (j : Y → X) (t : X → A)
    (hj : Function.Injective j)
    (ha : ∀ g y, j (g • y) = inclusion m E he L G f g • j y)
    (ht : ∀ p x, t (p • x) = t x + r (value m E he L G f p).toAdd) :
    DegreeFibre.Restriction (inclusion m E he L G f)
      (r.toMultiplicative.toMonoidHom.comp (value m E he L G f)) j t where
  mono := injective m E he L G f
  onto := r.toMultiplicative.surjective.comp (surjective m E he L G f)
  kernel p := by
    rw [exact_at_points, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ← map_one r.toMultiplicative, EmbeddingLike.apply_eq_iff_eq]
  embedding := hj
  equivariant := ha
  height := ht

variable [Finite k] (hσ : ∀ z, componentProjection k G (geometricFrobeniusOnPoints k G.toGrp z) =
    componentProjection k G z)
local notation "σ₀" => geometricFrobeniusOnPoints k G.toGrp

include hσ in
omit [Module ℚ W] in
private theorem stable (z : geometricPoints k G) :
    (σ₀) z ∈ points m L G f P ↔ z ∈ points m L G f P := by
  rw [mem_points, mem_points, hσ]

/-- Geometric Frobenius preserves the group at the Levi when it fixes components. -/
def frobenius (P : CenterPresentation I D.Y W) : points m L G f P ≃* points m L G f P where
  toFun z := ⟨(σ₀) z.val, (stable m L G f hσ z.val).mpr z.property⟩
  invFun z := ⟨(σ₀).symm z.val, (stable m L G f hσ _).mp (by
    rw [MulEquiv.apply_symm_apply]
    exact z.property)⟩
  left_inv z := Subtype.ext ((σ₀).symm_apply_apply z.val)
  right_inv z := Subtype.ext ((σ₀).apply_symm_apply z.val)
  map_mul' z w := Subtype.ext (map_mul (σ₀) z.val w.val)

omit [Module ℚ W] in
theorem frobenius_inclusion (z : geometricPoints k (degreeGroup G m)) :
    inclusion m E he L G f (geometricFrobeniusOnPoints k (degreeGroup G m).toGrp z) =
      frobenius m L G f hσ P (inclusion m E he L G f z) :=
  Subtype.ext (ComponentPower.points_conjugate G (degreeOrder m)
    (FiniteField.geometricFrobenius k (AlgebraicClosure k)) z)

omit [Module ℚ W] in
theorem value_frobenius (z : points m L G f P) :
    value m E he L G f (frobenius m L G f hσ P z) = value m E he L G f z := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  rw [value_apply, value_apply]
  exact congrArg (fun c => projected m E he (f c).toAdd) (hσ z.val)

end RelativeDegree
end Langlands.Endoscopy.Weighted
