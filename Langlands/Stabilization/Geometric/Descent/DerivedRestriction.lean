import Langlands.Stabilization.Geometric.Descent.GlobalLocalization
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates

/-! # Restriction to the derived group and conjugation of unipotent distributions -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {S : Finset (Place F)}
    {i : G.Index}

/-- The derived group on the chosen component, with the full unipotent
space on its tests. The local identifications are isomorphisms of groups
before passing to their points. -/
structure DerivedSource (G : GlobalKGroup F) (i : G.Index) (S : Finset (Place F)) where
  H : GlobalKGroup F
  k : H.Index
  single : Subsingleton (H.Indices S)
  iso : ∀ v : S, ((H.localGroup v.val).component (H.indices S k v)).G ≅
    ((G.localGroup v.val).component (G.indices S i v)).der
  full : ∀ x, x ∈ (globalTorus H).domain S (H.indices S k)
  U : GeometricTests (globalCharacter H) S
  D : DistributionBasis (globalCharacter H) S U

namespace DerivedSource

variable (R : DerivedSource G i S)

abbrev Points := R.H.ComponentPoints S (R.H.indices S R.k)

def point (x : R.Points) : (globalTorus R.H).Domain S := ⟨_, x, R.full x⟩

theorem point_surjective : Function.Surjective R.point := by
  rintro ⟨j, x⟩
  obtain rfl : j = R.H.indices S R.k := R.single.elim _ _
  exact ⟨x.val, rfl⟩

/-- Componentwise inclusion of the derived group at the places in `S`. -/
def inclusion : R.Points →* G.ComponentPoints S (G.indices S i) where
  toFun x v := rationalPoints.map ((R.iso v).hom ≫
    ((G.localGroup v.val).component (G.indices S i v)).d) (x v)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem inclusion_injective : Function.Injective R.inclusion := by
  intro x y he
  funext v
  let C := (G.localGroup v.val).component (G.indices S i v)
  have : Mono C.d.hom.hom := C.derived.isRepresentedBy.1
  have h : x v ≫ (R.iso v).hom.hom.hom ≫ C.d.hom.hom =
      y v ≫ (R.iso v).hom.hom.hom ≫ C.d.hom.hom := congrFun he v
  rw [← Category.assoc, ← Category.assoc] at h
  exact (cancel_mono (R.iso v).hom.hom.hom).mp ((cancel_mono C.d.hom.hom).mp h)

theorem mem_range (x : G.ComponentPoints S (G.indices S i)) : x ∈ R.inclusion.range ↔
    ∀ v : S, x v ∈ (derivedSubgroup ((G.localGroup v.val).component (G.indices S i v)).G).carrier
      (Over.mk (𝟙 _)) := by
  constructor
  · rintro ⟨y, rfl⟩ v
    rw [← ((G.localGroup v.val).component (G.indices S i v)).derived.2]
    exact SubgroupFunctor.mem_range.mpr ⟨y v ≫ (R.iso v).hom.hom.hom, Category.assoc _ _ _⟩
  · intro h
    have h' (v : S) : ∃ y, y ≫ ((G.localGroup v.val).component (G.indices S i v)).d.hom.hom =
        x v := by
      apply SubgroupFunctor.mem_range.mp
      rw [((G.localGroup v.val).component (G.indices S i v)).derived.2]
      exact h v
    choose y hy using h'
    refine ⟨fun v => y v ≫ (R.iso v).inv.hom.hom, funext fun v => ?_⟩
    change (y v ≫ (R.iso v).inv.hom.hom) ≫ (R.iso v).hom.hom.hom ≫ _ = _
    rw [Category.assoc, ← Category.assoc (R.iso v).inv.hom.hom]
    have he : (R.iso v).inv.hom.hom ≫ (R.iso v).hom.hom.hom = 𝟙 _ :=
      congrArg (fun p => p.hom.hom) (R.iso v).inv_hom_id
    rw [he, Category.id_comp, hy]

theorem conjugate (g : G.ComponentPoints S (G.indices S i)) (x : R.Points) :
    ∃! y, R.inclusion y = MulAut.conj g (R.inclusion x) := by
  have h : MulAut.conj g (R.inclusion x) ∈ R.inclusion.range := by
    apply (R.mem_range _).mpr
    intro v
    exact derivedSubgroup_isNormal _ _ (g v) (R.inclusion x v) (by trivial)
      ((R.mem_range _).mp ⟨x, rfl⟩ v)
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy, fun _ hz => R.inclusion_injective (hz.trans hy.symm)⟩

/-- Conjugation on the actual derived test domain. -/
def pull (g : G.ComponentPoints S (G.indices S i)) (f t : R.U.space) : Prop :=
  ∀ x y : R.Points, R.inclusion y = MulAut.conj g (R.inclusion x) →
    t.val (R.point x) = f.val (R.point y)

theorem pull_unique {g : G.ComponentPoints S (G.indices S i)} {f t u : R.U.space}
    (h : R.pull g f t) (h' : R.pull g f u) : t = u := by
  apply Subtype.ext
  funext a
  obtain ⟨x, rfl⟩ := R.point_surjective a
  obtain ⟨y, hy, _⟩ := R.conjugate g x
  exact (h x y hy).trans (h' x y hy).symm

/-- A finite image for the action on distributions, with normalization
specified on conjugated test functions. -/
structure Action where
  ρ : G.ComponentPoints S (G.indices S i) →* (R.D.Dunip ≃ₗ[ℂ] R.D.Dunip)
  finite : Finite ↥ρ.range
  tests : ∀ g f, ∃ t, R.pull g f t
  evaluation : ∀ g f t, R.pull g f t → ∀ d : R.D.Dunip, (ρ g d).val f = d.val t
  inner : ∀ x f t, R.pull (R.inclusion x) f t → ∀ d : R.D.Dunip, d.val t = d.val f

namespace Action

variable {R} (P : R.Action)

theorem derived_le_ker : R.inclusion.range ≤ P.ρ.ker := by
  rintro _ ⟨x, rfl⟩
  apply MonoidHom.mem_ker.mpr
  apply LinearEquiv.ext
  intro d
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  obtain ⟨t, h⟩ := P.tests (R.inclusion x) f
  exact (P.evaluation _ _ _ h d).trans (P.inner x _ _ h d)

/-- Fixed vectors of the conjugation action of the ambient component. -/
def fixed : Submodule ℂ R.D.Dunip where
  carrier := {d | ∀ a : P.ρ.range, a.val d = d}
  zero_mem' _ := map_zero _
  add_mem' := fun hx hy a => by rw [map_add, hx a, hy a]
  smul_mem' := fun c _ hx a => by rw [map_smul, hx a]

/-- Sum over the effective finite group of operators. -/
def trace : R.D.Dunip →ₗ[ℂ] R.D.Dunip := ∑ᶠ a : P.ρ.range, a.val.toLinearMap

theorem trace_apply (d : R.D.Dunip) : P.trace d = ∑ᶠ a : P.ρ.range, a.val d := by
  let := P.finite
  let := Fintype.ofFinite P.ρ.range
  simp [trace, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

theorem range_trace : LinearMap.range P.trace = P.fixed := by
  let := P.finite
  let := Fintype.ofFinite P.ρ.range
  apply le_antisymm
  · rintro _ ⟨d, rfl⟩ a
    rw [P.trace_apply, finsum_eq_sum_of_fintype, map_sum]
    exact Fintype.sum_bijective (a * ·) (Group.mulLeft_bijective a) _ _ (fun _ => rfl)
  · intro d hd
    have he : P.trace d = (Fintype.card P.ρ.range : ℂ) • d := by
      rw [P.trace_apply, finsum_eq_sum_of_fintype]
      simp only [show ∀ a : P.ρ.range, a.val d = d from hd, Finset.sum_const,
        Finset.card_univ, Nat.cast_smul_eq_nsmul]
    have hn : (Fintype.card P.ρ.range : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact ⟨(Fintype.card P.ρ.range : ℂ)⁻¹ • d, by rw [map_smul, he, inv_smul_smul₀ hn]⟩

end Action

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ S}

/-- The restriction has the prescribed point values on the derived group. -/
structure Restriction (T : GeometricTests ζ S) where
  domain : ∀ x, R.inclusion x ∈ Z.domain S (G.indices S i)
  restrict : T.space →ₗ[ℂ] R.U.space
  values : ∀ f x, (restrict f).val (R.point x) = f.val ⟨_, R.inclusion x, domain x⟩

namespace Restriction

variable {R} (L : R.Restriction T) (P : R.Action)

def induce : R.D.Dunip →ₗ[ℂ] (T.space →ₗ[ℂ] ℂ) := L.restrict.dualMap.comp R.D.Dunip.subtype

def image : Submodule ℂ (T.space →ₗ[ℂ] ℂ) := P.fixed.map L.induce

theorem image_eq : L.image P = LinearMap.range (L.induce.comp P.trace) := by
  rw [image, ← P.range_trace, LinearMap.range_comp]

theorem apply_trace (d : R.D.Dunip) (f : T.space) :
    L.induce (P.trace d) f = ∑ᶠ a : P.ρ.range, (a.val d).val (L.restrict f) := by
  let := P.finite
  let := Fintype.ofFinite P.ρ.range
  rw [P.trace_apply]
  simp only [finsum_eq_sum_of_fintype, map_sum, LinearMap.sum_apply]
  rfl

end Restriction
end DerivedSource
end Langlands.Stabilization.Geometric.Descent
