import Langlands.Ngo.Hitchin.CameralDiscriminantSum
import Langlands.Ngo.Hitchin.LinearJetInterpolation

/-! # Degrees of sections expressed in line frames -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)
open scoped Langlands.Ngo.Local CategoryTheory.MonObj CategoryTheory.Obj
namespace Langlands.Ngo.Hitchin
open DeltaCodimension

/-- A section of the pullback of `D` to `Z` raised to the tensor power `n`,
written as a function in each line frame on every test. -/
structure LineFrameSection {Y : Scheme.{u}} (D : LineBundle Y) (Z : Over Y) (n : ℕ) where
  value : ∀ {V : Over Y}, (V ⟶ Z) → LineFrame D V → Γ(V.left, ⊤)
  natural : ∀ {V W : Over Y} (f : V ⟶ Z) (e : LineFrame D V) (g : W ⟶ V),
    g.left.appTop (value f e) = value (g ≫ f) (e.restrict g)
  change : ∀ {V : Over Y} (f : V ⟶ Z) (e e' : LineFrame D V),
    value f e' = (e.ratio e').val ^ n * value f e

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)} {D : LineBundle X.left}

/-- The series of a section in the specified frame on a formal disc. -/
def LineFrameSection.series {n : ℕ} (F : LineFrameSection D (family X (Over.mk t)) n)
    (d : FormalDisc X t) (r : LineFrame D (Over.mk d.toCurve)) : PowerSeries Ω :=
  (Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom (F.value (Over.homMk d.map rfl) r)

/-- A series of a section at the given point, allowing any formal coordinate and frame. -/
def LineFrameSection.HasSeries {n : ℕ} (F : LineFrameSection D (family X (Over.mk t)) n)
    (x : Over.mk t ⟶ X) (s : PowerSeries Ω) : Prop :=
  ∃ d : FormalDisc X t, d.point = x.left ∧
    ∃ r : LineFrame D (Over.mk d.toCurve), F.series d r = s

/-- The degree of the zero divisor of a section of a tensor power on a geometric
fibre is the weight times the degree of the original line bundle. -/
def LineFrameDegreeStatement : Prop :=
  ∀ {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {t : Spec (.of Ω) ⟶ Spec (.of k)}
    {D : LineBundle X.left} {n : ℕ} (F : LineFrameSection D (family X (Over.mk t)) n)
    (s : (Over.mk t ⟶ X) → PowerSeries Ω) (S : Finset (Over.mk t ⟶ X)),
    (∀ x, F.HasSeries x (s x)) → (∀ x, s x ≠ 0) →
    (∀ x, x ∈ S ↔ 0 < (s x).order.toNat) →
    ((∑ x ∈ S, (s x).order.toNat : ℕ) : ℤ) = n * Curve.degree X D

variable {I : Type v} [Finite I] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum I M N} {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* P.Aut} {B : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : B.Dilation δ)
  (a : Parameter X (E.twistedBase D) (Over.mk t))

/-- The product over all roots transforms in line frames with weight the
number of roots. The outer torsor is already accounted for by `B.value`. -/
def discriminantSection : LineFrameSection D (family X (Over.mk t)) (Nat.card I) where
  value f e := B.value ((scalarTwist (.ofGm E.baseAction) D).chart e (f ≫ a))
  natural := by
    intro V W f e g
    rw [Category.assoc, ← LineTwist.chart_natural, ToralTwist.value, ToralTwist.value,
      Over.comp_left, Category.assoc]
    rfl
  change := by
    intro V f e e'
    rw [LineTwist.chart_change]
    have hw := E.weight ((Gm.pointsEquiv X.left V).symm (e.ratio e'))
      ((scalarTwist (.ofGm E.baseAction) D).chart e (f ≫ a))
    rw [MulEquiv.apply_symm_apply] at hw
    exact hw

private lemma spec_pull {A B : CommRingCat.{u}} (φ : A ⟶ B) (z : A) :
    (Spec.map φ).appTop ((Scheme.ΓSpecIso A).inv z) = (Scheme.ΓSpecIso B).inv (φ z) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) z).symm

private lemma valueOnArc [Algebra k Ω] (f : Spec (.of (PowerSeries Ω)) ⟶ X.left)
    (r : LineFrame D (Over.mk f)) (s : ρ.F.obj (op (Over.mk f)))
    (q : Over.mk f ⟶ E.twistedBase D) (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)
    (ha : DiscCover.discMap α ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
      (E.baseCoords r s q).left ≫ pullback.fst _ _) :
    (Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom
      (B.value ((scalarTwist (.ofGm E.baseAction) D).chart r q)) =
      α (rootDiscriminant Ω P) := by
  let y := E.baseCoords r s q
  have hy : B.base.chart s y = (scalarTwist (.ofGm E.baseAction) D).chart r q :=
    Equiv.apply_symm_apply _ _
  have h : (B.base.chart s y).left ≫ B.discriminant.left =
      y.left ≫ ((Over.pullback X.hom).map (discriminantMap k P)).left :=
    congrArg CommaMorphism.left (B.discriminant_chart s y)
  have eq : (B.base.chart s y).left ≫ B.discriminant.left ≫ pullback.fst _ _ =
      (y.left ≫ pullback.fst _ _) ≫ (discriminantMap k P).left := by
    rw [← Category.assoc, h, Category.assoc]
    change y.left ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst, Category.assoc]
  rw [← hy, ToralTwist.value, eq, ← ha]
  let φ := ofHom (Polynomial.aeval (R := k) (rootDiscriminant k P)).toRingHom
  change (Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom
    ((Spec.map (ofHom α.toRingHom)).appTop
      ((Spec.map (ofHom (invariantScalarMap k Ω P))).appTop ((Spec.map φ).appTop
        ((Scheme.ΓSpecIso (.of (Polynomial k))).inv Polynomial.X)))) = _
  rw [spec_pull, spec_pull, spec_pull, Iso.inv_hom_id_apply]
  change α (invariantScalarMap k Ω P
    (Polynomial.aeval (rootDiscriminant k P) (Polynomial.X : Polynomial k))) = _
  rw [Polynomial.aeval_X, invariantScalarMap_discriminant]

/-- In a formal coordinate the series of the global discriminant is the
full discriminant on the corresponding invariant arc. -/
theorem discriminantSection_hasSeries (x : Over.mk t ⟶ X)
    (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (ha : IsSectionArc E a x α) :
    (discriminantSection E a).HasSeries x (α (rootDiscriminant Ω P)) := by
  let := (Spec.preimage t).hom.toAlgebra
  obtain ⟨d, hx, r, s, h⟩ := ha
  refine ⟨d, hx, r, ?_⟩
  let j : Over.mk d.toCurve ⟶ family X (Over.mk t) := Over.homMk d.map rfl
  let g := discMap d (RingHom.id Ω)
  have he : discPoint d (RingHom.id Ω) spec_id_comp a = (g ≫ j) ≫ a := by
    apply Over.OverMorphism.ext
    change d.extend (RingHom.id Ω) spec_id_comp ≫ a.left =
      (Spec.map (ofHom (PowerSeries.map (RingHom.id Ω))) ≫ d.map) ≫ a.left
    rw [JetLifting.extend_id, JetLifting.series_map_id, Category.id_comp]
  rw [he] at h
  have hv := valueOnArc E _ _ _ _ _ h
  change (Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom
    ((discriminantSection E a).value (g ≫ j) (r.restrict g)) = _ at hv
  rw [← LineFrameSection.natural] at hv
  have hg : g.left = 𝟙 _ := JetLifting.series_map_id
  rw [hg, Scheme.Hom.id_appTop] at hv
  exact hv

/-- Degree form of the discriminant term of Ngô, Proposition 4.9.5. -/
theorem cameralDiscriminantDegree (degree : LineFrameDegreeStatement.{u})
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [IsAlgClosed Ω] (α : (Over.mk t ⟶ X) → (toralInvariants Ω P →ₐ[Ω] PowerSeries Ω))
    (S : Finset (Over.mk t ⟶ X)) (ha : ∀ x, IsSectionArc E a x (α x))
    (hn : ∀ x, α x (rootDiscriminant Ω P) ≠ 0)
    (hS : ∀ x, x ∈ S ↔ 0 < Local.discriminantOrder (α x)) :
    ((∑ x ∈ S, Local.discriminantOrder (α x) : ℕ) : ℤ) = Nat.card I * Curve.degree X D :=
  degree X (discriminantSection E a) (fun x => α x (rootDiscriminant Ω P)) S
    (fun x => discriminantSection_hasSeries E a x (α x) (ha x)) hn hS

/-- Convert the final sum of `cameralDiscriminantSum` to the degree formula.
All terms are compared in `ℤ`, so no subtraction of natural numbers is used. -/
theorem cameralConductorDegree (degree : LineFrameDegreeStatement.{u})
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [IsAlgClosed Ω] (α : (Over.mk t ⟶ X) → (toralInvariants Ω P →ₐ[Ω] PowerSeries Ω))
    (S : Finset (Over.mk t ⟶ X)) (ha : ∀ x, IsSectionArc E a x (α x))
    (hn : ∀ x, α x (rootDiscriminant Ω P) ≠ 0)
    (hS : ∀ x, x ∈ S ↔ 0 < Local.discriminantOrder (α x))
    (d : ℕ) (c : (Over.mk t ⟶ X) → ℕ)
    (hs : 2 * d + ∑ x ∈ S, c x = ∑ x ∈ S, Local.discriminantOrder (α x)) :
    2 * (d : ℤ) = Nat.card I * Curve.degree X D - ∑ x ∈ S, (c x : ℤ) := by
  rw [← cameralDiscriminantDegree E a degree α S ha hn hS, ← hs]
  push_cast
  exact (add_sub_cancel_right _ _).symm

end Langlands.Ngo.Hitchin
