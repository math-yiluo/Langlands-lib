import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviOrbitFunctional
import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylGeometry
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviIwasawa
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformInduced
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic

/-!
# The coefficient function of a pair of induced vectors

Pull-back of functions from the Levi of `σB` to that of `B`, slices through a smooth Iwasawa
factor, and the coefficient function `Ψ(z) = ⟨g(w z), f(z)⟩` computed through an expansion of the
values of `f` on `K`. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### Pulling functions back from the Levi of `σB` -/

section Pullback

variable (σ : Equiv.Perm (Fin B.length))

/-- A function on the block Levi of `σB` pulled back to the block Levi of `B` along
`permutedLevi B σ`. -/
def leviPullback (a : (permutedShape B σ).Levi F → ℂ) : B.Levi F → ℂ :=
  fun m => a (permutedLevi B σ m)

/-- The linear map `leviPullback σ`. -/
def leviPullbackLinear : ((permutedShape B σ).Levi F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) where
  toFun := leviPullback σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem leviPullback_kFiniteProduct (π : Blocks F B) (v : ∀ j, (π j).KFinite) :
    leviPullback σ (kFiniteProduct (permutedBlocks σ π)
        (Equiv.piCongrLeft' (fun j => (π j).KFinite) σ v)) = kFiniteProduct π v := by
  funext m
  exact Equiv.prod_comp σ.symm fun j => (v j : Langlands.GeneralLinear (B.size j) F → ℂ) (m j)

theorem leviPullback_mem {π : Blocks F B} {a : (permutedShape B σ).Levi F → ℂ}
    (ha : a ∈ kFiniteLeviProduct (permutedBlocks σ π)) :
    leviPullback σ a ∈ kFiniteLeviProduct π := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v', rfl⟩ := hx
    obtain ⟨v, rfl⟩ := (Equiv.piCongrLeft' (fun j => (π j).KFinite) σ).surjective v'
    rw [leviPullback_kFiniteProduct]
    exact Submodule.subset_span ⟨v, rfl⟩
  | zero => exact (kFiniteLeviProduct π).zero_mem
  | add x y _ _ hx hy => exact (kFiniteLeviProduct π).add_mem hx hy
  | smul c x _ hx => exact (kFiniteLeviProduct π).smul_mem c hx

/-- The forms `H` on the Levi of `σB` and `H₀` on the Levi of `B` agree through
`leviPullback σ` on the algebraic tensor products of the `K`-finite functions. -/
theorem apply_eq_apply_leviPullback {π : Blocks F B} (h : ∀ i, InvariantPositiveForm (π i).gkRep)
    (H₀ : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
    (H : ((permutedShape B σ).Levi F → ℂ) →ₗ⋆[ℂ] ((permutedShape B σ).Levi F → ℂ) →ₗ[ℂ] ℂ)
    (hH₀ : ∀ v w : ∀ i, (π i).KFinite,
      H₀ (kFiniteProduct π v) (kFiniteProduct π w) = ∏ i, (h i).inner (v i) (w i))
    (hH : ∀ v w : ∀ i, (permutedBlocks σ π i).KFinite,
      H (kFiniteProduct (permutedBlocks σ π) v) (kFiniteProduct (permutedBlocks σ π) w) =
        ∏ i, (h (σ⁻¹ i)).inner (v i) (w i))
    {a b : (permutedShape B σ).Levi F → ℂ} (ha : a ∈ kFiniteLeviProduct (permutedBlocks σ π))
    (hb : b ∈ kFiniteLeviProduct (permutedBlocks σ π)) :
    H a b = H₀ (leviPullback σ a) (leviPullback σ b) := by
  let P := Equiv.piCongrLeft' (fun j => (π j).KFinite) σ
  have hgen : ∀ v w : ∀ j, (π j).KFinite,
      H (kFiniteProduct (permutedBlocks σ π) (P v)) (kFiniteProduct (permutedBlocks σ π) (P w)) =
        H₀ (kFiniteProduct π v) (kFiniteProduct π w) := by
    intro v w
    rw [hH, hH₀]
    exact Equiv.prod_comp σ.symm fun j => (h j).inner (v j) (w j)
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v', rfl⟩ := hx
    obtain ⟨v, rfl⟩ := P.surjective v'
    rw [leviPullback_kFiniteProduct]
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w', rfl⟩ := hy
      obtain ⟨w, rfl⟩ := P.surjective w'
      rw [leviPullback_kFiniteProduct, hgen]
    | zero =>
      rw [map_zero, show leviPullback σ (0 : (permutedShape B σ).Levi F → ℂ) = 0 from rfl,
        map_zero]
    | add y z _ _ hy hz =>
      rw [map_add, show leviPullback σ (y + z) = leviPullback σ y + leviPullback σ z from rfl,
        map_add, hy, hz]
    | smul c y _ hy =>
      rw [map_smul, show leviPullback σ (c • y) = c • leviPullback σ y from rfl, map_smul, hy]
  | zero =>
    rw [map_zero, show leviPullback σ (0 : (permutedShape B σ).Levi F → ℂ) = 0 from rfl,
      map_zero]
    rfl
  | add x y _ _ hx hy =>
    rw [map_add, show leviPullback σ (x + y) = leviPullback σ x + leviPullback σ y from rfl,
      map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  | smul c x _ hx =>
    rw [LinearMap.map_smulₛₗ, show leviPullback σ (c • x) = c • leviPullback σ x from rfl,
      LinearMap.map_smulₛₗ, LinearMap.smul_apply, LinearMap.smul_apply, hx]

end Pullback

/-! ### Slices through a smooth Iwasawa decomposition -/

section Iwasawa

variable (κ : LeviTensor.CompactFactor F N)

theorem eq_unipotent_mul_levi_mul_part (B : BlockShape N) (z : Langlands.GeneralLinear N F) :
    z = ((B.unipotentPart F (κ.parabolicPart B z) : B.parabolic F) : Langlands.GeneralLinear N F) *
      B.leviEmbedding F (κ.leviPart B z) * κ.part z := by
  have h1 := κ.parabolicPart_mul_part B z
  have h2 : ((B.unipotentPart F (κ.parabolicPart B z) : B.parabolic F) :
      Langlands.GeneralLinear N F) * B.leviEmbedding F (κ.leviPart B z) =
      (κ.parabolicPart B z : Langlands.GeneralLinear N F) := by
    change ((κ.parabolicPart B z : Langlands.GeneralLinear N F) *
      ((B.leviInParabolic F (B.leviProjection F (κ.parabolicPart B z)) : B.parabolic F) :
        Langlands.GeneralLinear N F)⁻¹) * B.leviEmbedding F (κ.leviPart B z) = _
    rw [BlockShape.leviInParabolic_val]
    exact inv_mul_cancel_right _ _
  rw [h2, h1]

theorem unipotentPart_mem_unipotentSubgroup (B : BlockShape N) (p : B.parabolic F) :
    ((B.unipotentPart F p : B.parabolic F) : Langlands.GeneralLinear N F) ∈
      B.unipotentSubgroup F :=
  Subgroup.mem_map_of_mem _ (B.unipotentPart F p).property

/-- **The slice at a point through a smooth Iwasawa decomposition.** For a function invariant
under the unipotent radical, the slice at `z = u ι(m) κ(z)` is `χ_s(m)` times the right
translate by `m` of the slice at `κ(z) ∈ K`. -/
theorem slice_eq_compactFactor (B : BlockShape N) (s : Fin B.length → ℂ)
    {φ : Langlands.GeneralLinear N F → ℂ}
    (hU : ∀ u ∈ B.unipotentSubgroup F, ∀ g, φ (u * g) = φ g) (z : Langlands.GeneralLinear N F) :
    slice B s φ z = inducingCharacter B s (κ.leviPart B z) •
      rightShift (κ.leviPart B z) (slice B s φ (κ.part z)) := by
  conv_lhs => rw [eq_unipotent_mul_levi_mul_part κ B z]
  exact slice_unipotent_levi_mul s hU (unipotentPart_mem_unipotentSubgroup B _) _ _

theorem unipotent_invariant_of_mem_inducedSpace {π : Blocks F B} {s : Fin B.length → ℂ}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedSpace π s) :
    ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g :=
  (hf.2 []).1

end Iwasawa

/-! ### Expansion of the slices at the points of `K` -/

/-- The slices at the points of `K` of a `K`-finite vector `u` are finite combinations, with
coefficients `k ↦ u(x_g k)`, of fixed functions in the span of these slices. -/
theorem exists_slice_expansion_mem {π : Blocks F B} {s : Fin B.length → ℂ}
    (u : inducedKFinite π s) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Langlands.GeneralLinear N F) (e : ι → B.Levi F → ℂ),
      (∀ g, e g ∈ Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
        slice B s (u : Langlands.GeneralLinear N F → ℂ) k)) ∧
      ∀ k : unitaryCompact F N,
        slice B s (u : Langlands.GeneralLinear N F → ℂ) k =
          ∑ g, (u : Langlands.GeneralLinear N F → ℂ) (x g * k) • e g := by
  classical
  let W : Submodule ℂ (Langlands.GeneralLinear N F → ℂ) :=
    Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        (u : Langlands.GeneralLinear N F → ℂ))
  have : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp u.2.2
  obtain ⟨ι, hι, x, f, hfW, hexp⟩ := RealLeviProducts.exists_interp W
  let L := LeviTensor.sliceLinear (B := B) s (1 : Langlands.GeneralLinear N F)
  refine ⟨ι, hι, x, fun g => slice B s (f g) 1, fun g => ?_, fun k => ?_⟩
  · have hmap : L (f g) ∈ W.map L := Submodule.mem_map_of_mem (hfW g)
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    convert hmap using 3
    all_goals first
      | rfl
      | (funext k
         exact (LeviTensor.slice_eq_slice_rightTranslation s _ (k : Langlands.GeneralLinear N F)))
  · have hmem : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (k : Langlands.GeneralLinear N F) (u : Langlands.GeneralLinear N F → ℂ) ∈ W :=
      Submodule.subset_span ⟨k, rfl⟩
    have h := hexp _ hmem
    rw [LeviTensor.slice_eq_slice_rightTranslation s _ (k : Langlands.GeneralLinear N F), h,
      slice_sum_smul]
    rfl

/-! ### The coefficient function -/

section Coefficient

local instance unitaryBorelCF {n : ℕ} : MeasurableSpace (unitaryCompact F n) := borel _

variable (κ : LeviTensor.CompactFactor F N) (σ : Equiv.Perm (Fin B.length))
  {μK : ∀ i, Measure (unitaryCompact F (B.size i))} {π : Blocks F B}
  {h : ∀ i, InvariantPositiveForm (π i).gkRep}
  (s : Fin B.length → ℂ) (s' : Fin (permutedShape B σ).length → ℂ)

/-- The value of `g` at `w_σ z`, a function on the Levi of `σB`, pulled back to the Levi of
`B`. -/
def gValue (g : Langlands.GeneralLinear N F → ℂ) (z : Langlands.GeneralLinear N F) :
    B.Levi F → ℂ :=
  leviPullback σ (slice (permutedShape B σ) s' g (weylRepresentative F B σ * z))

/-- **The coefficient function** `Ψ(z)` of `f` and `g`: the coefficient pairing of the value of
`g` at `w_σ z` with the value of `f` at `z`, computed through the smooth Iwasawa decomposition
`z = u ι(m(z)) κ(z)` and an expansion `slice f k = ∑_a f(x_a k) e_a` of the values of `f` on
`K`, with tensor data `E a` for the functions `e_a`. -/
def coefficientFunction {ι : Type} [Fintype ι] (x : ι → Langlands.GeneralLinear N F)
    (E : ι → TensorDatum μK h) (f g : Langlands.GeneralLinear N F → ℂ)
    (z : Langlands.GeneralLinear N F) : ℂ :=
  inducingCharacter B s (κ.leviPart B z) *
    ∑ a, f (x a * κ.part z) *
      starRingEnd ℂ ((E a).eval (rightShift (κ.leviPart B z)⁻¹ (gValue σ s' g z)))

/-- **The coefficient function through any representation of the value of `g`.** If the
value of `g` at `w_σ z` is `c R(y) u` for a function `u` with tensor datum `Du`, then
`Ψ(z) = conj(c) Λ_u(R(y⁻¹) f(z))`, `f(z)` the value of `f` at `z`. -/
theorem coefficientFunction_eq [∀ i, IsFiniteMeasure (μK i)] [∀ i, SigmaFinite (μK i)]
    (hii : ∀ i (u v : (π i).KFinite)
      (θu θv : Langlands.GeneralLinear (B.size i) F →₀ C(unitaryCompact F (B.size i), ℂ)),
      (∀ w : (π i).KFinite, (h i).inner u w =
        orbitFunctional (μK i) θu (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      (∀ w : (π i).KFinite, (h i).inner v w =
        orbitFunctional (μK i) θv (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      ∀ x, orbitFunctional (μK i) θu (fun y => (v : Langlands.GeneralLinear (B.size i) F → ℂ)
          (y * x)) =
        starRingEnd ℂ (orbitFunctional (μK i) θv
          (fun y => (u : Langlands.GeneralLinear (B.size i) F → ℂ) (y * x⁻¹))))
    {ι : Type} [Fintype ι] (x : ι → Langlands.GeneralLinear N F) (E : ι → TensorDatum μK h)
    {f g : Langlands.GeneralLinear N F → ℂ}
    (hf : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    (hexp : ∀ k : unitaryCompact F N,
      slice B s f k = ∑ a, f (x a * k) • (E a).toFun)
    (z : Langlands.GeneralLinear N F) (Du : TensorDatum μK h) (c : ℂ) (y : B.Levi F)
    (ha : gValue σ s' g z = c • rightShift y Du.toFun) :
    coefficientFunction κ σ s s' x E f g z = starRingEnd ℂ c * Du.eval (rightShift y⁻¹ (slice B s f z)) := by
  set m := κ.leviPart B z
  let Dz := TensorDatum.combine (fun a => f (x a * κ.part z)) E
  have hb : slice B s f z = inducingCharacter B s m • rightShift m Dz.toFun := by
    rw [slice_eq_compactFactor κ B s hf z, TensorDatum.combine_toFun]
    rw [hexp ⟨κ.part z, κ.part_mem z⟩]
  have hp := TensorDatum.pairing_eq hii Du c y ha Dz (inducingCharacter B s m) m hb
  rw [← hp, TensorDatum.combine_eval]
  simp only [coefficientFunction, map_sum, map_mul, Complex.conj_conj]
  rfl

end Coefficient

end Langlands.NormalizedIntertwining.Archimedean
