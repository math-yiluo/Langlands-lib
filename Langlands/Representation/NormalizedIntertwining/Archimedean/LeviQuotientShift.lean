import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformFlat
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation

/-!
# Levi quotients and their flat identifications

A Levi quotient is a Levi product transform `Q = leviDistributionTransform B D c ν` (finite
measures, skew-Hermitian words) which maps the `K`-finite principal series `I(π̃, s̃)_K` of
singleton blocks `π̃` into and onto `I(π, s)_K` for every `s`, `s̃` the refined parameter, and
commutes with right derivatives there. This module packages `Q` as maps of `(𝔤, K)`-modules and,
when `π̃` consists of character blocks, transports the flat identifications
`I(π, s) → I(π, t)`, `f ↦ h_{t - s} f`, from the principal series to `I(π, ·)`. See the paired
Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape
  FlatSection

variable {F : Type} [RCLike F] {N : ℕ}

/-- Refining parameters is additive. -/
theorem singletonParameter_add (B : BlockShape N) (s t : Fin B.length → ℂ) :
    singletonParameter B (s + t) = singletonParameter B s + singletonParameter B t := rfl

/-- Refining parameters commutes with subtraction. -/
theorem singletonParameter_sub (B : BlockShape N) (s t : Fin B.length → ℂ) :
    singletonParameter B (s - t) = singletonParameter B s - singletonParameter B t := rfl

/-- Refining the zero parameter gives the zero parameter. -/
theorem singletonParameter_zero (B : BlockShape N) :
    singletonParameter B (0 : Fin B.length → ℂ) = 0 := rfl

/-- The multiplication operators of the block flat weight are those of the Borel flat weight at
the refined exponent. -/
theorem blockFlatWeight_flat (B : BlockShape N) (t : Fin B.length → ℂ)
    (f : Langlands.GeneralLinear N F → ℂ) :
    (blockFlatWeight F B).flat t f = (borelFlatWeight (F := F) (N := N)).flat
      (singletonParameter B t) f := by
  funext g
  change (blockFlatWeight F B).toFun t g * f g = borelFlatWeight.toFun _ g * f g
  rw [blockFlatWeight_toFun]

/-- Elements of `inducedKFinite` are smooth. -/
theorem smooth_of_mem_inducedKFinite {B : BlockShape N} {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (f : Langlands.GeneralLinear N F → ℂ) :=
  f.2.1.1

variable [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]

/-- `Q = leviDistributionTransform B D c ν` is a Levi quotient from the singleton blocks `π̃`
onto the blocks `π` of `B`: the measures are finite, the letters skew-Hermitian, and for every
`s`, `Q` maps `I(π̃, s̃)_K` into `I(π, s)_K`, commutes there with every right derivative, and
maps `I(π̃, s̃)_K` onto `I(π, s)_K`, where `s̃ = singletonParameter B s`. -/
structure IsLeviQuotient (B : BlockShape N) (π : Blocks F B) (πt : Blocks F (singletons N))
    {r : Fin B.length → ℕ} (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i))) :
    Prop where
  finite : ∀ i j, IsFiniteMeasure (ν i j)
  skew : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X
  mapsTo : ∀ s : Fin B.length → ℂ, ∀ f ∈ inducedKFinite πt (singletonParameter B s),
    leviDistributionTransform B D c ν f ∈ inducedKFinite π s
  rightDerivative : ∀ s : Fin B.length → ℂ, ∀ f ∈ inducedKFinite πt (singletonParameter B s),
    ∀ X : Matrix (Fin N) (Fin N) F,
      rightDerivative (matrixModel F N) X (leviDistributionTransform B D c ν f) =
        leviDistributionTransform B D c ν (rightDerivative (matrixModel F N) X f)
  surjOn : ∀ s : Fin B.length → ℂ, ∀ f ∈ inducedKFinite π s,
    ∃ f' ∈ inducedKFinite πt (singletonParameter B s), leviDistributionTransform B D c ν f' = f

namespace IsLeviQuotient

variable {B : BlockShape N} {π : Blocks F B} {πt : Blocks F (singletons N)}
  {r : Fin B.length → ℕ} {D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F)}
  {c : ∀ i, Fin (r i) → ℂ} {ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i))}
  (hQ : IsLeviQuotient B π πt D c ν)

include hQ

/-- The Levi quotient at `s` as a linear map `I(π̃, u)_K → I(π, s)_K`, for any `u` equal to the
refined parameter `s̃`. -/
def toLinearMap (s : Fin B.length → ℂ) (u : Fin (singletons N).length → ℂ)
    (hu : u = singletonParameter B s) : inducedKFinite πt u →ₗ[ℂ] inducedKFinite π s where
  toFun f := ⟨leviDistributionTransform B D c ν f, hQ.mapsTo s f (hu ▸ f.2)⟩
  map_add' f₁ f₂ := Subtype.ext (leviDistributionTransform_add B D c ν hQ.finite
    (smooth_of_mem_inducedKFinite f₁) (smooth_of_mem_inducedKFinite f₂))
  map_smul' a f := Subtype.ext (leviDistributionTransform_smul B D c ν a
    (smooth_of_mem_inducedKFinite f))

theorem toLinearMap_apply_coe (s : Fin B.length → ℂ) (u : Fin (singletons N).length → ℂ)
    (hu : u = singletonParameter B s) (f : inducedKFinite πt u) :
    ((hQ.toLinearMap s u hu f : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) =
      leviDistributionTransform B D c ν f := rfl

theorem toLinearMap_surjective (s : Fin B.length → ℂ) (u : Fin (singletons N).length → ℂ)
    (hu : u = singletonParameter B s) : Function.Surjective (hQ.toLinearMap s u hu) := by
  intro f
  obtain ⟨f', hf', he⟩ := hQ.surjOn s f f.2
  exact ⟨⟨f', hu ▸ hf'⟩, Subtype.ext he⟩

/-- The Levi quotient commutes with `K`. -/
theorem toLinearMap_inducedRep (s : Fin B.length → ℂ) (u : Fin (singletons N).length → ℂ)
    (hu : u = singletonParameter B s) (k : Matrix.unitaryGroup (Fin N) F)
    (f : inducedKFinite πt u) :
    hQ.toLinearMap s u hu (inducedRep πt u k f) = inducedRep π s k (hQ.toLinearMap s u hu f) :=
  Subtype.ext (leviDistributionTransform_rightTranslation B D c ν _ _)

/-- The Levi quotient commutes with the right derivatives. -/
theorem toLinearMap_inducedLie (s : Fin B.length → ℂ) (u : Fin (singletons N).length → ℂ)
    (hu : u = singletonParameter B s) (X : Matrix (Fin N) (Fin N) F)
    (f : inducedKFinite πt u) :
    hQ.toLinearMap s u hu (inducedLie πt u (1 ⊗ₜ X) f) =
      inducedLie π s (1 ⊗ₜ X) (hQ.toLinearMap s u hu f) := by
  apply Subtype.ext
  rw [toLinearMap_apply_coe, inducedLie, inducedLie, kFiniteLie_one_tmul_apply_coe,
    kFiniteLie_one_tmul_apply_coe, toLinearMap_apply_coe]
  exact (hQ.rightDerivative s f (hu ▸ f.2) X).symm

/-- The Levi quotient at `s` as a map of `(𝔤, K)`-modules `I(π̃, u) → I(π, s)`. -/
def toInducedMap (s : Fin B.length → ℂ) (u : Fin (singletons N).length → ℂ)
    (hu : u = singletonParameter B s) : InducedMap πt u π s :=
  ⟨hQ.toLinearMap s u hu, mem_coefficientIntertwiners_of_real _
    (hQ.toLinearMap_inducedRep s u hu) (hQ.toLinearMap_inducedLie s u hu)⟩

theorem toInducedMap_coe (s : Fin B.length → ℂ) (u : Fin (singletons N).length → ℂ)
    (hu : u = singletonParameter B s) :
    ((hQ.toInducedMap s u hu : InducedMap πt u π s) :
      inducedKFinite πt u →ₗ[ℂ] inducedKFinite π s) = hQ.toLinearMap s u hu := rfl

/-! ### Flat identifications -/

variable (χt : ∀ p : Fin (singletons N).length,
    Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
  (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
  (hχtmem : ∀ p, (fun x => (χt p x : ℂ)) ∈ (πt p).space)

omit [∀ n : ℕ, BorelSpace (unitaryCompact F n)] in
include χt hχt hχtmem in
/-- The weights of the block flat weight preserve `I(π, ·)_K`, shifting the parameter. -/
theorem flat_mem (t : Fin B.length → ℂ) {s : Fin B.length → ℂ} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite π s) : (blockFlatWeight F B).flat t f ∈ inducedKFinite π (s + t) := by
  obtain ⟨f', hf', rfl⟩ := hQ.surjOn s f hf
  have hsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f' :=
    smooth_of_mem_inducedKFinite (⟨f', hf'⟩ : inducedKFinite πt (singletonParameter B s))
  rw [← leviDistributionTransform_flat B D c ν hQ.skew _ t hsm, blockFlatWeight_flat]
  refine hQ.mapsTo (s + t) _ ?_
  rw [singletonParameter_add]
  exact borelFlatWeight.flat_mem_inducedKFinite χt hχt hχtmem (singletonParameter B t)
    (⟨f', hf'⟩ : inducedKFinite πt (singletonParameter B s))

/-- The flat identification `I(π, s)_K → I(π, t)_K`, `f ↦ h_{t - s} f`, for the block flat
weight `h`. -/
def shift (s t : Fin B.length → ℂ) : inducedKFinite π s →ₗ[ℂ] inducedKFinite π t where
  toFun f := ⟨(blockFlatWeight F B).flat (t - s) f, by
    simpa using hQ.flat_mem χt hχt hχtmem (t - s) f.2⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    funext g
    change (blockFlatWeight F B).toFun (t - s) g * (f₁.val g + f₂.val g) =
      (blockFlatWeight F B).toFun (t - s) g * f₁.val g +
        (blockFlatWeight F B).toFun (t - s) g * f₂.val g
    ring
  map_smul' a f := by
    apply Subtype.ext
    funext g
    change (blockFlatWeight F B).toFun (t - s) g * (a * f.val g) =
      a * ((blockFlatWeight F B).toFun (t - s) g * f.val g)
    ring

omit [∀ n : ℕ, BorelSpace (unitaryCompact F n)] in
theorem shift_apply_coe (s t : Fin B.length → ℂ) (f : inducedKFinite π s) :
    ((hQ.shift χt hχt hχtmem s t f : inducedKFinite π t) : Langlands.GeneralLinear N F → ℂ) =
      (blockFlatWeight F B).flat (t - s) f := rfl

omit [∀ n : ℕ, BorelSpace (unitaryCompact F n)] in
/-- `shift s t` does not change compact pictures. -/
theorem compactRestriction_shift (s t : Fin B.length → ℂ) (f : inducedKFinite π s) :
    compactRestriction (hQ.shift χt hχt hχtmem s t f) = compactRestriction f := by
  have hadd := FlatSection.inducingCharacter_add (F := F) (B := B) s (t - s)
  rw [show s + (t - s) = t by abel] at hadd
  funext k m
  change (inducingCharacter B t m)⁻¹ *
      ((blockFlatWeight F B).toFun (t - s) (B.leviEmbedding F m * k.val) *
        f.val (B.leviEmbedding F m * k.val)) =
    (inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * k.val)
  rw [FlatWeight.apply_mul_left_levi, FlatWeight.apply_compact _ (t - s) k.2, mul_one, hadd,
    mul_inv]
  have h1 := FlatSection.leviPower_ne_zero (B := B) (F := F) (t - s) m
  field_simp

omit [∀ n : ℕ, BorelSpace (unitaryCompact F n)] in
theorem shift_shift (s t u : Fin B.length → ℂ) (f : inducedKFinite π s) :
    hQ.shift χt hχt hχtmem t u (hQ.shift χt hχt hχtmem s t f) = hQ.shift χt hχt hχtmem s u f := by
  apply Subtype.ext
  rw [shift_apply_coe, shift_apply_coe, shift_apply_coe, FlatWeight.flat_flat]
  congr 1
  abel

omit [∀ n : ℕ, BorelSpace (unitaryCompact F n)] in
theorem shift_self (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
    hQ.shift χt hχt hχtmem s s f = f := by
  apply Subtype.ext
  rw [shift_apply_coe, sub_self, FlatWeight.flat_zero]

/-- The Levi quotient intertwines the flat identifications of the principal series and of
`I(π, ·)`. -/
theorem toLinearMap_shift (s t : Fin B.length → ℂ) (f : inducedKFinite πt (singletonParameter B s)) :
    hQ.toLinearMap t (singletonParameter B t) rfl
        (borelFlatWeight.shift χt hχt hχtmem (singletonParameter B s) (singletonParameter B t) f) =
      hQ.shift χt hχt hχtmem s t (hQ.toLinearMap s (singletonParameter B s) rfl f) := by
  apply Subtype.ext
  rw [toLinearMap_apply_coe, FlatWeight.shift_apply_coe, shift_apply_coe, toLinearMap_apply_coe,
    ← singletonParameter_sub, ← blockFlatWeight_flat,
    leviDistributionTransform_flat B D c ν hQ.skew _ _ (smooth_of_mem_inducedKFinite f)]

end IsLeviQuotient

end Langlands.NormalizedIntertwining.Archimedean
