import Langlands.Covering.KazhdanPatterson.TorusCover
import Langlands.GroupTheory.CocycleMap

/-! # Identifying the diagonal preimage with the torus cover -/

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

variable {r : ℕ} {F A : Type*} [Field F] [CommGroup A]

private theorem diagonalUnits_injective :
    Function.Injective (diagonalUnits : (Fin r → Fˣ) →* GeneralLinear r F) := by
  intro t u he
  funext i
  apply Units.ext
  have h := congrArg (fun g : GeneralLinear r F => g.val i i) he
  simpa only [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_eq] using h

variable (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- The full preimage of the diagonal torus in a cocycle extension of `GL_r`. -/
def diagonalPreimage : Subgroup σ.Extension :=
  (diagonalUnits : (Fin r → Fˣ) →* GeneralLinear r F).range.comap (projection σ)

variable (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- Inclusion of the torus cover in a cover with the same diagonal pairing. -/
def torusCoverMapData :
    NormalizedTwoCocycle.MapData (torusCocycle H c) σ (MonoidHom.id A) diagonalUnits where
  cochain _ := 1
  equivariant _ _ := rfl
  compatible t u := by
    change torusPairing H c t u * 1 = 1 * 1 * σ (diagonalUnits t, diagonalUnits u)
    rw [hσ, mul_one, one_mul, one_mul]

/-- The diagonal preimage is the torus cover with its original coordinates. -/
noncomputable def torusCoverEquiv :
    TorusCover (r := r) H c ≃* diagonalPreimage σ := by
  let m := torusCoverMapData σ H c hσ
  let f := m.toMonoidHom.codRestrict (diagonalPreimage σ) (fun x => ⟨x.right, rfl⟩)
  apply MulEquiv.ofBijective f
  constructor
  · intro x y he
    exact m.injective Function.injective_id diagonalUnits_injective (congrArg Subtype.val he)
  · intro x
    obtain ⟨t, ht⟩ := x.property
    refine ⟨⟨x.val.left, t⟩, Subtype.ext (NormalizedTwoCocycle.Extension.ext ?_ ?_)⟩
    · change x.val.left * 1 = x.val.left
      exact mul_one _
    · exact ht

@[simp]
theorem torusCoverEquiv_left (x : TorusCover (r := r) H c) :
    ((torusCoverEquiv σ H c hσ x).val).left = x.left :=
  mul_one _

@[simp]
theorem torusCoverEquiv_right (x : TorusCover (r := r) H c) :
    ((torusCoverEquiv σ H c hσ x).val).right = diagonalUnits x.right :=
  rfl

@[simp]
theorem torusCoverEquiv_inl (a : A) :
    (torusCoverEquiv σ H c hσ (inl (torusCocycle H c) a)).val = inl σ a :=
  (torusCoverMapData σ H c hσ).toMonoidHom_inl a

end Langlands.KazhdanPatterson
