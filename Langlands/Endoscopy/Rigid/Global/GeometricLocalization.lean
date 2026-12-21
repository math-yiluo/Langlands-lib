import Langlands.Endoscopy.Rigid.Global.BandLocalization
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Localization with values in the global geometric points

The change of algebraically closed fields on the left of the localization
diagram in Kaletha, *Global rigid inner forms*, §3.6 is an isomorphism:
the character values are roots of unity. We use its inverse to express
the localization map with target the kernel of the global extension.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois

universe u

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) (v : Place F)

namespace LevelPoints

/-- Extending the field of geometric points at a finite level. -/
def extend : LevelPoints ι i (AlgebraicClosure F) →*
    LevelPoints ι i (AlgebraicClosure (Completion v)) where
  toFun x := (Units.map (embedding ι v).toMonoidHom).comp
    (show Multiplicative (M ι i) →* (AlgebraicClosure F)ˣ from x)
  map_one' := ext fun _ => map_one (Units.map (embedding ι v).toMonoidHom)
  map_mul' x y := ext fun φ => map_mul (Units.map (embedding ι v).toMonoidHom) (x.eval φ) (y.eval φ)

theorem extend_bijective : Function.Bijective (extend ι i v) := by
  let f := (embedding ι v).toMonoidHom
  have hf : Function.Injective f := (embedding ι v).injective
  have hu : Function.Injective (Units.map f) := Units.map_injective hf
  refine ⟨fun x y h => ext fun φ => hu (congrArg (fun z => z.eval φ) h), ?_⟩
  intro x
  let n := Nat.card (Multiplicative (M ι i))
  have : NeZero n := ⟨Nat.card_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) n
  have hex : ∀ φ, ∃ y, Units.map f y = x.eval φ := by
    intro φ
    have hx : x.eval φ ∈ rootsOfUnity n (AlgebraicClosure (Completion v)) := by
      rw [mem_rootsOfUnity]
      change (show Multiplicative (M ι i) →* (AlgebraicClosure (Completion v))ˣ from x)
        (.ofAdd φ) ^ Nat.card (Multiplicative (M ι i)) = 1
      rw [← map_pow, pow_card_eq_one', map_one]
    rw [← hζ.map_rootsOfUnity hf] at hx
    obtain ⟨y, _, hy⟩ := hx
    exact ⟨y, hy⟩
  choose g hg using hex
  refine ⟨ofEval g (hu ?_) (fun φ ψ => hu ?_), ext hg⟩
  · rw [hg, eval_zero, map_one]
  · rw [map_mul, hg, hg, hg, eval_add]

/-- The isomorphism of finite geometric point groups induced by the chosen embedding. -/
def extendEquiv : LevelPoints ι i (AlgebraicClosure F) ≃*
    LevelPoints ι i (AlgebraicClosure (Completion v)) :=
  MulEquiv.ofBijective _ (extend_bijective ι i v)

variable {ι i v} {j : Index F}

theorem extendEquiv_eval (x : LevelPoints ι i (AlgebraicClosure F)) (φ : M ι i) :
    ((extendEquiv ι i v x).eval φ : AlgebraicClosure (Completion v)) =
      embedding ι v (x.eval φ : AlgebraicClosure F) := rfl

theorem extendEquiv_transition (h : i ≤ j) (x : LevelPoints ι j (AlgebraicClosure F)) :
    extendEquiv ι i v (transition ι _ h x) = transition ι _ h (extendEquiv ι j v x) := rfl

theorem extendEquiv_symm_transition (h : i ≤ j)
    (x : LevelPoints ι j (AlgebraicClosure (Completion v))) :
    (extendEquiv ι i v).symm (transition ι _ h x) =
      transition ι _ h ((extendEquiv ι j v).symm x) := by
  apply (extendEquiv ι i v).injective
  rw [MulEquiv.apply_symm_apply, extendEquiv_transition, MulEquiv.apply_symm_apply]

end LevelPoints

open LevelPoints

/-- Changing from global to local geometric points is a topological isomorphism. -/
def extendBand : P ι (AlgebraicClosure F) ≃ₜ* P ι (AlgebraicClosure (Completion v)) where
  toFun x := ⟨fun i => extendEquiv ι i v (x.val i), fun i j h => by
    rw [← extendEquiv_transition, x.property]⟩
  invFun x := ⟨fun i => (extendEquiv ι i v).symm (x.val i), fun i j h => by
    rw [← extendEquiv_symm_transition, x.property]⟩
  left_inv x := Subtype.ext (funext fun i => (extendEquiv ι i v).symm_apply_apply (x.val i))
  right_inv x := Subtype.ext (funext fun i => (extendEquiv ι i v).apply_symm_apply (x.val i))
  map_mul' x y := Subtype.ext (funext fun i => map_mul (extendEquiv ι i v) (x.val i) (y.val i))
  continuous_toFun := (continuous_pi fun i =>
    (continuous_of_discreteTopology (f := extendEquiv ι i v)).comp
      (proj ι i _).continuous).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    (continuous_of_discreteTopology (f := (extendEquiv ι i v).symm)).comp
      (proj ι i _).continuous).subtype_mk _

/-- The band map to the kernel of the global extension. -/
def geometricLocalization : U (Completion v) (AlgebraicClosure (Completion v)) →ₜ*
    P ι (AlgebraicClosure F) where
  toFun x := (extendBand ι v).symm (bandLocalization ι v x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  continuous_toFun := (extendBand ι v).symm.continuous.comp (bandLocalization ι v).continuous

variable {ι v i}

theorem extendBand_geometricLocalization (x : U (Completion v) (AlgebraicClosure (Completion v))) :
    extendBand ι v (geometricLocalization ι v x) = bandLocalization ι v x :=
  (extendBand ι v).apply_symm_apply _

theorem proj_geometricLocalization (x : U (Completion v) (AlgebraicClosure (Completion v))) :
    proj ι i _ (geometricLocalization ι v x) =
      (extendEquiv ι i v).symm (levelLocalization ι i v (levelProj _ x)) := rfl

theorem proj_geometricLocalization_outside (hv : v ∉ i.places)
    (x : U (Completion v) (AlgebraicClosure (Completion v))) :
    proj ι i _ (geometricLocalization ι v x) = 1 := by
  rw [proj_geometricLocalization, levelLocalization_outside hv, map_one]

theorem geometricLocalization_eval (x : U (Completion v) (AlgebraicClosure (Completion v)))
    (φ : M ι i) :
    embedding ι v ((proj ι i _ (geometricLocalization ι v x)).eval φ : AlgebraicClosure F) =
      ((proj ι i _ (bandLocalization ι v x)).eval φ : AlgebraicClosure (Completion v)) := by
  rw [← extendEquiv_eval, proj_geometricLocalization, MulEquiv.apply_symm_apply,
    proj_bandLocalization]

theorem geometricLocalization_smul (σ : Gal(AlgebraicClosure (Completion v)/Completion v))
    (x : U (Completion v) (AlgebraicClosure (Completion v))) :
    geometricLocalization ι v (σ • x) = decomp ι v σ • geometricLocalization ι v x := by
  refine Subtype.ext (funext fun i => LevelPoints.ext fun φ => Units.ext ((embedding ι v).injective ?_))
  change embedding ι v ((proj ι i _ (geometricLocalization ι v (σ • x))).eval φ : AlgebraicClosure F) =
    embedding ι v (decomp ι v σ
      ((proj ι i _ (geometricLocalization ι v x)).eval ((decomp ι v σ)⁻¹ • φ) : AlgebraicClosure F))
  rw [geometricLocalization_eval, bandLocalization_smul_eval,
    show ∀ a, embedding ι v (decomp ι v σ a) = σ (embedding ι v a) from
      decompositionHom_apply (embedding ι v) σ, geometricLocalization_eval]
  rfl

end Langlands.Endoscopy.Rigid.Global
