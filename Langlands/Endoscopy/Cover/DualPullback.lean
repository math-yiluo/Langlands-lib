import Langlands.Group.UnitaryCharacterExtension
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Algebra.Group.Extension
import Mathlib.GroupTheory.GroupExtension.Defs

/-! # The pullback model for dualizing an extension with discrete quotient -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v w

variable {A Z S : Type*} [CommGroup A] [CommGroup Z] [CommGroup S]
  [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace S]
  (d : A →* Z) (L : d.ker →* (S →ₜ* Circle))

/-- A point of `S` together with a character whose restriction along `ker d`
is evaluation at that point through `L`. -/
def dualPullback : Subgroup (S × PontryaginDual A) where
  carrier := {x | ∀ k : d.ker, x.2 k = L k x.1}
  one_mem' := fun k => (map_one (L k)).symm
  mul_mem' := by
    intro x y hx hy k
    change x.2 k * y.2 k = L k (x.1 * y.1)
    rw [hx, hy, map_mul]
  inv_mem' := by
    intro x hx k
    change (x.2 k)⁻¹ = L k x.1⁻¹
    rw [hx, map_inv]

/-- Projection to the original group. -/
def dualProjection : dualPullback d L →* S :=
  (MonoidHom.fst _ _).comp (dualPullback d L).subtype

/-- The character obtained by evaluating the second coordinate at a fixed element. -/
def dualEvaluation (a : A) : dualPullback d L →ₜ* Circle where
  toFun x := x.val.2 a
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    have h : Continuous (fun χ : PontryaginDual A => χ a) := by
      change Continuous (fun χ : A →ₜ* Circle => χ a)
      exact continuous_eval_const a
    exact h.comp (continuous_snd.comp continuous_subtype_val)

variable [DiscreteTopology A]

/-- A character on the quotient gives a character over the identity point. -/
def dualInclusion : PontryaginDual Z →* dualPullback d L where
  toFun χ := ⟨(1, PontryaginDual.map ⟨d, continuous_of_discreteTopology⟩ χ), by
    intro k
    change χ (d k) = L k 1
    rw [show d k = 1 from k.property, map_one, map_one]⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext (one_mul (1 : S)).symm rfl)

/-- The extension dual to `d`, pulled back along evaluation through `L`. -/
def dualPullbackExtension [DiscreteTopology Z] (hd : Function.Surjective d) :
    GroupExtension (PontryaginDual Z) (dualPullback d L) S where
  inl := dualInclusion d L
  rightHom := dualProjection d L
  inl_injective := by
    intro χ ψ h
    apply PontryaginDual.ext
    intro z
    obtain ⟨a, rfl⟩ := hd z
    exact congrArg (dualEvaluation d L a) h
  rightHom_surjective := by
    intro s
    let φ : d.ker →* Circle :=
      { toFun := fun k => L k s
        map_one' := by rw [map_one]; rfl
        map_mul' := fun k l => by rw [map_mul]; rfl }
    obtain ⟨χ, hχ⟩ := Langlands.Group.UnitaryCharacterExtension.exists_circle_extension d.ker φ
    exact ⟨⟨(s, ⟨χ, continuous_of_discreteTopology⟩), hχ⟩, rfl⟩
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨χ, rfl⟩
      exact rfl
    · intro hx
      have h1 : x.val.1 = 1 := hx
      let φ : A →* Circle := (x.val.2 : A →ₜ* Circle).toMonoidHom
      have hk : d.ker ≤ φ.ker := by
        intro a ha
        change x.val.2 a = 1
        rw [x.property ⟨a,ha⟩, h1, map_one]
      let χ := d.liftOfSurjective hd ⟨φ,hk⟩
      refine ⟨⟨χ, continuous_of_discreteTopology⟩, Subtype.ext (Prod.ext h1.symm ?_)⟩
      apply PontryaginDual.ext
      intro a
      change χ (d a) = φ a
      exact d.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hd) ⟨φ,hk⟩ a

/-- The kernel, topology and character fibers of the evaluation pullback. -/
def DualPullbackAt [DiscreteTopology Z] (hd : Function.Surjective d) : Prop :=
  let E := dualPullbackExtension d L hd
  LocallyCompactSpace (dualPullback d L) ∧
  TopologicalGroup.IsSES E.inl E.rightHom ∧
  ∀ (a : A) (ψ : dualPullback d L →ₜ* ℂˣ),
    (∀ κ : PontryaginDual Z, ψ (E.inl κ) = Circle.toUnits (κ (d a))) ↔
    ∃! χ : S →ₜ* ℂˣ, ∀ x, ψ x = Circle.toUnits (dualEvaluation d L a x) * χ (E.rightHom x)

/-- A concrete dual extension and descent of characters, for use with the negative
cochain differential in Kaletha (2.2.1). -/
def DualPullbackStatement : Prop :=
  ∀ (B : Type u) (Y : Type v) (T : Type w) [CommGroup B] [CommGroup Y] [CommGroup T]
    [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace T]
    [DiscreteTopology B] [DiscreteTopology Y]
    [IsTopologicalGroup T] [T2Space T] [LocallyCompactSpace T]
    (p : B →* Y) (f : p.ker →* (T →ₜ* Circle)) (hp : Function.Surjective p),
    DualPullbackAt p f hp

end Langlands.Endoscopy.Cover
