import Langlands.Endoscopy.Weighted.FacetInheritedParabolic
import Langlands.Endoscopy.Weighted.FacetHeightMass
import Langlands.Endoscopy.Weighted.FacetMotion

/-! # Height and finite grade action at a rational position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}

local notation "K" => SeparableClosure F

/-- Transport of all geometric depth lattices by the adjoint action. -/
def Chart.CarriesBounds (C : Chart R P) (v v' : ToralPoint D ℚ) (n : rationalPoints C.G) : Prop :=
  ∀ d X, C.splitBound v' d (adjoint C.G K
    (Lie.affineMap C.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F C.G n)) X) ↔
    C.splitBound v d X

theorem Chart.Carries.carriesBounds {C : Chart R P} {v' : ToralPoint D ℚ}
    {g : rationalPoints C.G} (h : C.Carries v v' g) : C.CarriesBounds v v' g := h.bounds

namespace Inherited

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G

namespace At

variable (U : Y.At Z)

/-- Target position and central height specify the entire right compact
coset. In particular, lifting a motion in this description is harmless
for the marginal law. -/
theorem coset_iff {v' : ToralPoint D ℚ} {n : rationalPoints Y.C.G}
    (hn : Y.C.CarriesBounds v v' n) (a : rationalPoints Y.C.G) :
    n⁻¹ * a ∈ U.compact.K ↔
      Y.C.CarriesBounds v v' a ∧ valuationHeight Y.C.G a = valuationHeight Y.C.G n := by
  have hv (g : rationalPoints Y.C.G) :
      valuationHeight Y.C.G (n * g) = valuationHeight Y.C.G n + valuationHeight Y.C.G g := by
    unfold valuationHeight
    rw [map_mul, toAdd_mul, AddMonoidHom.comp_add, neg_add, add_comm]
  suffices h : ∀ g : rationalPoints Y.C.G,
      g ∈ U.compact.K ↔ Y.C.CarriesBounds v v' (n * g) ∧
        valuationHeight Y.C.G (n * g) = valuationHeight Y.C.G n by
    simpa only [mul_inv_cancel_left] using h (n⁻¹ * a)
  intro g
  rw [U.full, hv, add_eq_left, and_comm]
  unfold Chart.Fixes Chart.CarriesBounds
  simp only [map_mul, Module.End.mul_apply, hn _ _]

theorem motion_coset_iff {v' : ToralPoint D ℚ} {n : rationalPoints Y.C.G}
    (hn : Y.C.Carries v v' n) (a : rationalPoints Y.C.G) :
    n⁻¹ * a ∈ U.compact.K ↔ Y.C.Carries v v' a := by
  rw [U.coset_iff hn.carriesBounds]
  constructor
  · rintro ⟨hb, he⟩
    exact ⟨fun χ => by rw [he, hn.height], hb⟩
  · intro ha
    exact ⟨ha.bounds, AddMonoidHom.ext fun χ => (ha.height χ).trans (hn.height χ).symm⟩

/-- The mass for Haar measure giving the special compact mass one. -/
def volume : ℝ := (RationalLie.groupHaar Y.base.model).real U.compact.K

/-- Keep the permutation visible on the chosen grade. -/
def action (d : ℚ) : U.compact.K →* Equiv.Perm (t.grade v d) :=
  (MulAction.toPermHom Z.H (t.grade v d)).comp U.compact.red

theorem locallyConstant_red : IsLocallyConstant U.compact.red := by
  have hopen : IsOpen (U.compact.red.ker : Set U.compact.K) := by
    have he : (U.compact.red.ker : Set U.compact.K) =
        Subtype.val ⁻¹' (U.compact.positive : Set (rationalPoints Y.C.G)) := by
      ext g
      constructor
      · exact fun hg => ⟨g, hg, rfl⟩
      · rintro ⟨h, hh, he⟩
        exact (Subtype.ext he : h = g) ▸ hh
    rw [he]
    exact U.compact.kerOpen.preimage continuous_subtype_val
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  have hg : g ∈ (fun x => g⁻¹ * x) ⁻¹' (U.compact.red.ker : Set U.compact.K) := by simp
  filter_upwards [(hopen.preimage (continuous_const.mul continuous_id)).mem_nhds hg] with x hx
  change U.compact.red (g⁻¹ * x) = 1 at hx
  rw [map_mul, map_inv, inv_mul_eq_one] at hx
  exact hx.symm

theorem locallyConstant_action (d : ℚ) : IsLocallyConstant (U.action d) :=
  U.locallyConstant_red.comp (MulAction.toPermHom Z.H (t.grade v d))

variable {R₀ R₁ : Set D.I} {t₀ : Transport R₀ k} {t₁ : Transport R₁ k}
  {Y₀ : Inherited t₀ S W v₀ e P} {Y₁ : Inherited t₁ S W v₀ e P}
  {Z₀ : Residual t₀ v} {Z₁ : Residual t₁ v}

/-- Keep track of the action on an enclosing grade as the group in
which heights are taken becomes smaller. -/
structure Inclusion (U : Y.At Z) (U₀ : Y₀.At Z₀) where
  sub : R ⊆ R₀
  transport : t₀.Restricts t sub
  j : Y.C.G ⟶ Y₀.C.G
  restricts : Y₀.C.Restricts Y.C sub j
  mem : ∀ x ∈ U.compact.K, rationalPoints.map j x ∈ U₀.compact.K

namespace Inclusion

def refl : Inclusion U U where
  sub := Set.Subset.refl _
  transport := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  j := 𝟙 _
  restricts := Chart.Restricts.refl _
  mem x hx := by simpa [rationalPoints.map_apply] using hx

variable {U} {U₀ : Y₀.At Z₀} {U₁ : Y₁.At Z₁}

def trans (i : U.Inclusion U₁) (l : U₁.Inclusion U₀) : U.Inclusion U₀ where
  sub := i.sub.trans l.sub
  transport := by
    refine ⟨fun τ => (i.transport.weight τ).trans (l.transport.weight τ), ?_,
      fun τ a => (i.transport.shift τ a).trans (l.transport.shift τ _),
      fun τ a => (i.transport.residue τ a).trans (l.transport.residue τ _)⟩
    intro τ a
    exact (congrArg (Set.inclusion l.sub) (i.transport.index τ a)).trans (l.transport.index τ _)
  j := i.j ≫ l.j
  restricts := l.restricts.trans i.restricts
  mem x hx := by
    simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using
      l.mem _ (i.mem x hx)

variable (i : U.Inclusion U₀)

def map : U.compact.K →* U₀.compact.K :=
  ((rationalPoints.map i.j).comp U.compact.K.subtype).codRestrict _ (fun x => i.mem _ x.property)

def action (d : ℚ) : U.compact.K →* Equiv.Perm (t₀.grade v d) :=
  (U₀.action d).comp i.map

theorem continuous_map : Continuous i.map := by
  have hj : Continuous (rationalPoints.map i.j) := continuous_rationalPointMap F i.j.hom.hom
  exact (hj.comp continuous_subtype_val).subtype_mk (fun x => i.mem _ x.property)

theorem locallyConstant_action (d : ℚ) : IsLocallyConstant (i.action d) :=
  (U₀.locallyConstant_action d).comp_continuous i.continuous_map

theorem action_refl (d : ℚ) : (refl U).action d = U.action d := by
  ext x : 1
  change U.action d ((refl U).map x) = _
  congr 1

end Inclusion

end At

namespace Parabolic

variable (J : Y.Parabolic T q) (U : Y.At Z)

/-- Normalized mass at a common height after translation by `n`. -/
def mass (n : rationalPoints Y.C.G) (H : t.flat e T) : ℝ :=
  J.Q.heightMass U.compact.K n (J.L.eval t e H)

/-- Normalized joint mass for the untranslated height and the induced
permutation of a single grade. -/
def actionMass (d : ℚ) (H : t.flat e T) (σ : Equiv.Perm (t.grade v d)) : ℝ :=
  J.Q.jointHeightMass U.compact.K 1 (U.action d) (J.L.eval t e H) σ

variable {R₀ : Set D.I} {t₀ : Transport R₀ k}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}

/-- The joint law retaining the permutation of an enclosing grade. -/
def outerMass (i : U.Inclusion U₀) (d : ℚ) (H : t.flat e T)
    (σ : Equiv.Perm (t₀.grade v d)) : ℝ :=
  J.Q.jointHeightMass U.compact.K 1 (i.action d) (J.L.eval t e H) σ

theorem outerMass_refl (d : ℚ) (H : t.flat e T) (σ : Equiv.Perm (t.grade v d)) :
    J.outerMass U (At.Inclusion.refl U) d H σ = J.actionMass U d H σ := by
  rw [outerMass, At.Inclusion.action_refl, actionMass]

theorem sum_outerMass (i : U.Inclusion U₀) (d : ℚ) [Fintype (Equiv.Perm (t₀.grade v d))]
    (H : t.flat e T) : ∑ σ, J.outerMass U i d H σ = J.mass U 1 H :=
  J.Q.heightMass_marginal U.compact.K 1 U.compact.isOpen U.compact.isCompact
    (i.action d) (i.locallyConstant_action d) (J.L.eval t e H)

theorem sum_actionMass (d : ℚ) [Fintype (Equiv.Perm (t.grade v d))] (H : t.flat e T) :
    ∑ σ, J.actionMass U d H σ = J.mass U 1 H :=
  J.Q.heightMass_marginal U.compact.K 1 U.compact.isOpen U.compact.isCompact
    (U.action d) (U.locallyConstant_action d) (J.L.eval t e H)

end Parabolic
end Inherited

/-- Comparison of the mass of the compact, the height with its grade
action, and the height alone for a translated position. -/
def HeightLawStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v → Finite (t.grade v d) →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Z : Residual t v} (U : Y.At Z) (U' : Y'.At Z),
    U.volume = U'.volume ∧
    ∀ (J : Y.Parabolic T q) (J' : Y'.Parabolic T q),
    (∀ H σ, J.actionMass U d H σ = J'.actionMass U' d H σ) ∧
    (∀ {R₀ : Set D.I} {t₀ : Transport R₀ k}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
      (i : U.Inclusion U₀) (i' : U'.Inclusion U₀'),
      t₀.Invariant e → t₀.Position v₀ → t₀.Position v → Finite (t₀.grade v d) →
      ∀ H σ, J.outerMass U i d H σ = J'.outerMass U' i' d H σ) ∧
    ∀ (v' : ToralPoint D ℚ) (b : t.flat e R)
      (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G),
    t.Position v' → Y.C.CarriesBounds v v' n → Y'.C.CarriesBounds v v' n' →
    valuationHeight Y.C.G n = Y.C.eval t e b →
    valuationHeight Y'.C.G n' = Y'.C.eval t e b →
    ∀ H, J.mass U n H = J'.mass U' n' H

end Langlands.Endoscopy.Weighted.Facet
