import Langlands.Group.GL.OppositeBlocks
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactLeviSlice
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnipotentLeviCompact

/-!
# Induction of character blocks

When each block has a character as its compact-finite model, the functions
in the induced module satisfy scalar Levi covariance. Conversely, a
smooth, compact-finite function with left unipotent invariance and scalar
Levi covariance lies in the block induction if each character belongs to
its block space.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private theorem inducingCharacter_one (s : Fin B.length → ℂ) :
    inducingCharacter B s (1 : B.Levi F) = 1 := by
  simp [inducingCharacter]

private theorem inducingCharacter_mul (s : Fin B.length → ℂ) (m a : B.Levi F) :
    inducingCharacter B s (m * a) = inducingCharacter B s m * inducingCharacter B s a := by
  unfold inducingCharacter
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg Units.val (map_mul
    (Shahidi.complexPower (normalizedDeterminantAbs F (B.size i))
      (s i + (blockHalfExponent B.size i : ℂ))) (m i) (a i))

variable (χ : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F →* ℂˣ)

/-- The product of the block characters, including the twists and half modulus. -/
def characterInducingMultiplier (s : Fin B.length → ℂ) (m : B.Levi F) : ℂ :=
  inducingCharacter B s m * ∏ i, (χ i (m i) : ℂ)

private theorem characterInducingMultiplier_mul (s : Fin B.length → ℂ) (m a : B.Levi F) :
    characterInducingMultiplier χ s (m * a) =
      characterInducingMultiplier χ s m * characterInducingMultiplier χ s a := by
  simp only [characterInducingMultiplier, inducingCharacter_mul, Pi.mul_apply,
    map_mul, Units.val_mul, Finset.prod_mul_distrib]
  ring

private theorem compactRestriction_eval_character {π : Blocks F B} {s : Fin B.length → ℂ}
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (f : inducedKFinite π s) (k : unitaryCompact F N) (m : B.Levi F) :
    compactRestriction f k m = (∏ i, (χ i (m i) : ℂ)) * compactRestriction f k 1 := by
  classical
  let φ := compactRestriction f k
  have hupdate (i : Fin B.length) (a : B.Levi F) (x : Langlands.GeneralLinear (B.size i) F) :
      φ (Function.update a i x) = (χ i x : ℂ) * φ (Function.update a i 1) :=
    hχ i ⟨_, leviSliceFactor_mem_KFinite f k a i⟩ x
  let a := fun T : Finset (Fin B.length) => fun i => if i ∈ T then m i else 1
  have hprod (T : Finset (Fin B.length)) :
      φ (a T) = (∏ i ∈ T, (χ i (m i) : ℂ)) * φ 1 := by
    induction T using Finset.induction_on with
    | empty => simp [a, Pi.one_def]
    | @insert i T hi hT =>
      have ha : a (insert i T) = Function.update (a T) i (m i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [a]
        · simp [a, hj]
      have h₁ : Function.update (a T) i 1 = a T := by
        apply Function.update_eq_self_iff.mpr
        simp [a, hi]
      rw [ha, hupdate, h₁, hT, Finset.prod_insert hi, mul_assoc]
  simpa [a] using hprod Finset.univ

private theorem apply_levi_mul_compact {π : Blocks F B} {s : Fin B.length → ℂ}
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (f : inducedKFinite π s) (k : unitaryCompact F N) (m : B.Levi F) :
    f.val (B.leviEmbedding F m * k.val) = characterInducingMultiplier χ s m * f.val k.val := by
  have h := compactRestriction_eval_character χ hχ f k m
  change (inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * k.val) =
    (∏ i, (χ i (m i) : ℂ)) *
      ((inducingCharacter B s (1 : B.Levi F))⁻¹ * f.val (B.leviEmbedding F 1 * k.val)) at h
  rw [inducingCharacter_one, inv_one, map_one, one_mul, one_mul] at h
  calc
    _ = inducingCharacter B s m *
        ((inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * k.val)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero s m), one_mul]
    _ = _ := by rw [h, ← mul_assoc, characterInducingMultiplier]

/-- In the compact-finite induction of character blocks the scalar Levi
transformation law holds on the whole group. -/
theorem inducedKFinite_character_covariance {π : Blocks F B} {s : Fin B.length → ℂ}
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (f : inducedKFinite π s) (m : B.Levi F) (g : Langlands.GeneralLinear N F) :
    f.val (B.leviEmbedding F m * g) = characterInducingMultiplier χ s m * f.val g := by
  obtain ⟨u, a, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := B) g
  have hcov : f.val ∈ covariantFunctions π s := f.2.1.2 []
  have hU := hcov.1
  let u' := B.leviEmbedding F m * u.val * (B.leviEmbedding F m)⁻¹
  have hu' : u' ∈ B.unipotentSubgroup F := B.levi_conj_mem_unipotentSubgroup F m u.2
  have hg : B.leviEmbedding F m * (u.val * B.leviEmbedding F a * k.val) =
      u' * (B.leviEmbedding F (m * a) * k.val) := by
    rw [map_mul]
    dsimp [u']
    group
  rw [hg, hU _ hu', mul_assoc u.val, hU _ u.2, apply_levi_mul_compact χ hχ f,
    apply_levi_mul_compact χ hχ f, characterInducingMultiplier_mul, mul_assoc]

/-- The scalar covariance conditions for a smooth function to be in the
induction of character blocks. -/
def HasCharacterCovariance (s : Fin B.length → ℂ)
    (f : Langlands.GeneralLinear N F → ℂ) : Prop :=
  (∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g) ∧
    ∀ m : B.Levi F, ∀ g, f (B.leviEmbedding F m * g) = characterInducingMultiplier χ s m * f g

private theorem HasCharacterCovariance.preserved_by_iteratedRightDerivative
    {s : Fin B.length → ℂ}
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : HasCharacterCovariance χ s f) (hsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (Xs : List (Matrix (Fin N) (Fin N) F)) :
    HasCharacterCovariance χ s (iteratedRightDerivative F Xs f) := by
  induction Xs with
  | nil => exact hf
  | cons X Xs ih =>
    have hsm' := contMDiff_iteratedRightDerivative hsm Xs
    refine ⟨fun u hu g => ?_, fun m g => ?_⟩
    · change rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs f) (u * g) =
        rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs f) g
      simpa only [one_mul] using
        rightDerivative_mul_left_of_eq hsm'
        (a := u) (c := 1) (fun x => by rw [ih.1 u hu, one_mul]) X g
    · exact rightDerivative_mul_left_of_eq hsm' (ih.2 m) X g

/-- Smooth compact-finite functions with character covariance lie in the
actual block induction when each block contains the character function. -/
theorem mem_inducedKFinite_of_character_covariance {π : Blocks F B} {s : Fin B.length → ℂ}
    (hχ : ∀ i, (fun x => (χ i x : ℂ)) ∈ (π i).space)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hf : HasCharacterCovariance χ s f)
    (hfin : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N)) :
    f ∈ inducedKFinite π s := by
  refine ⟨⟨hsm, fun Xs => ?_⟩, hfin⟩
  let f' := iteratedRightDerivative F Xs f
  have h : HasCharacterCovariance χ s f' := hf.preserved_by_iteratedRightDerivative χ hsm Xs
  refine ⟨h.1, fun g => ?_⟩
  have hslice : slice B s f' g = f' g • (fun m => ∏ i, (χ i (m i) : ℂ)) := by
    funext m
    change (inducingCharacter B s m)⁻¹ * f' (B.leviEmbedding F m * g) =
      f' g * ∏ i, (χ i (m i) : ℂ)
    rw [h.2, characterInducingMultiplier, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul, mul_comm]
  rw [hslice]
  exact (leviProduct π).smul_mem _ (Submodule.subset_span
    ⟨fun i => ⟨_, hχ i⟩, rfl⟩)

/-- If the compact-finite functions of a nonzero block have a common character, the character
itself belongs to the block space. -/
theorem Block.character_mem_space_of_KFinite_eval {n : ℕ} (b : Block F n)
    [Nontrivial b.KFinite] (η : Langlands.GeneralLinear n F →* ℂˣ)
    (heval : ∀ (v : b.KFinite) g, v.val g = (η g : ℂ) * v.val 1) :
    (fun g => (η g : ℂ)) ∈ b.space := by
  obtain ⟨v, hv⟩ := exists_ne (0 : b.KFinite)
  have hv₁ : v.val 1 ≠ 0 := by
    intro h
    apply hv
    apply Subtype.ext
    funext g
    rw [heval, h, mul_zero]
    rfl
  have h : (fun g => (η g : ℂ)) = (v.val 1)⁻¹ • v.val := by
    funext g
    change (η g : ℂ) = (v.val 1)⁻¹ * v.val g
    rw [heval v g, mul_left_comm, inv_mul_cancel₀ hv₁, mul_one]
  rw [h]
  exact b.space.smul_mem _ v.2.1

/-- Inducing blocks whose compact-finite functions have the prescribed characters embeds into
the induction of any blocks containing the corresponding character functions. -/
theorem inducedKFinite_le_of_character {π τ : Blocks F B} {s : Fin B.length → ℂ}
    (hπ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (hτ : ∀ i, (fun g => (χ i g : ℂ)) ∈ (τ i).space) :
    inducedKFinite π s ≤ inducedKFinite τ s := by
  intro f hf
  exact mem_inducedKFinite_of_character_covariance χ hτ hf.1.1
    ⟨(hf.1.2 []).1, inducedKFinite_character_covariance χ hπ ⟨f, hf⟩⟩ hf.2

end Langlands.NormalizedIntertwining.Archimedean
