import Langlands.Endoscopy.Weighted.DiagramAmbientRegular
import Langlands.Endoscopy.Weighted.DiagramRootScaleProof

/-! # Proof of the ambient regularity test for the Lie parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection
open scoped TensorProduct

namespace DiagramAmbientRegular

section Evaluation

variable {K : Type} [Field K]

/-- An integral linear form, extended `K`-linearly to `K ⊗[ℤ] M`. -/
abbrev evK (K : Type) [Field K] {M : Type} [AddCommGroup M] (l : M →ₗ[ℤ] ℤ) :
    K ⊗[ℤ] M →ₗ[K] K :=
  LinearMap.liftBaseChange K ((Algebra.linearMap ℤ K).comp l)

theorem evK_tmul {M : Type} [AddCommGroup M] (l : M →ₗ[ℤ] ℤ) (c : K) (m : M) :
    evK K l (c ⊗ₜ m) = c * (l m : K) := by
  simp [evK]

/-- A pointwise proportionality of integral forms survives scalar extension. -/
theorem evK_scale {M : Type} [AddCommGroup M] {l l' : M →ₗ[ℤ] ℤ} (n : ℤ)
    (h : ∀ m, l m = n * l' m) (v : K ⊗[ℤ] M) : evK K l v = (n : K) * evK K l' v := by
  induction v using TensorProduct.inductionOn with
  | tmul c m => rw [evK_tmul, evK_tmul, h]; push_cast; ring
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]

theorem evK_zero {M : Type} [AddCommGroup M] (v : K ⊗[ℤ] M) :
    evK K (0 : M →ₗ[ℤ] ℤ) v = 0 := by
  simpa using evK_scale (K := K) (l := 0) (l' := 0) 0 (fun m => by simp) v

theorem evK_congr {M : Type} [AddCommGroup M] {l l' : M →ₗ[ℤ] ℤ}
    (h : ∀ m, l m = l' m) (v : K ⊗[ℤ] M) : evK K l v = evK K l' v := by
  rw [LinearMap.ext h]

theorem evK_baseChange {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →ₗ[ℤ] N)
    (l : N →ₗ[ℤ] ℤ) (v : K ⊗[ℤ] M) : evK K l (f.baseChange K v) = evK K (l ∘ₗ f) v := by
  induction v using TensorProduct.inductionOn with
  | tmul c m => rw [LinearMap.baseChange_tmul, evK_tmul, evK_tmul, LinearMap.comp_apply]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- The toral point of a tensor, evaluated at a character, is the scalar extension of
the character. -/
theorem toral_apply (Q : BasedDatum.{0,0,0}) (v : K ⊗[ℤ] Q.Y) (χ : Q.X) :
    diagramToralPoint Q K v χ = evK K (Q.datum.toLinearMap χ) v := by
  induction v using TensorProduct.inductionOn with
  | tmul c m => simp [diagramToralPoint, evK]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add]

end Evaluation

section Norm

variable {D D' : BasedDatum.{0,0,0}}

theorem root'_twist_iterate (θ : D.datum.Aut) (α : D.I) (l : ℕ) (y : D.Y) :
    D.datum.root' (θ.indexEquiv^[l] α) ((diagramTwist (D := D) θ)^[l] y) =
      D.datum.root' α y := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (RootPairing.Equiv.root'_coweightEquiv θ _ _).trans ih

/-- After one full period of the index orbit, the twist does not change the root value. -/
theorem root'_twist_period (θ : D.datum.Aut) (α : D.I) (y : D.Y) :
    D.datum.toLinearMap (D.datum.root α)
        ((diagramTwist (D := D) θ ^ Function.minimalPeriod θ.indexEquiv α) y) =
      D.datum.toLinearMap (D.datum.root α) y := by
  have h := root'_twist_iterate θ α (Function.minimalPeriod θ.indexEquiv α) y
  rw [Function.iterate_minimalPeriod] at h
  rw [LinearEquiv.pow_apply]
  exact h

/-- The orbit sum is invariant under the twist, by telescoping. -/
theorem diagramRootSum_twist (θ : D.datum.Aut) (α : D.I) (y : D.Y) :
    diagramRootSum (D := D) θ (Function.minimalPeriod θ.indexEquiv α) α
        (diagramTwist (D := D) θ y) =
      diagramRootSum (D := D) θ (Function.minimalPeriod θ.indexEquiv α) α y := by
  set d := Function.minimalPeriod θ.indexEquiv α with hd
  let a : ℕ → ℤ := fun l =>
    D.datum.toLinearMap (D.datum.root α) ((diagramTwist (D := D) θ ^ l) y)
  have h1 : diagramRootSum (D := D) θ d α (diagramTwist (D := D) θ y) =
      ∑ l ∈ Finset.range d, a (l + 1) := by
    unfold diagramRootSum
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [a, pow_succ, LinearEquiv.mul_apply]
  have h2 : diagramRootSum (D := D) θ d α y = ∑ l ∈ Finset.range d, a l := rfl
  have h3 : a d = a 0 := by
    simp only [a]
    rw [pow_zero]
    exact root'_twist_period θ α y
  have e1 := Finset.sum_range_succ' a d
  have e2 := Finset.sum_range_succ a d
  rw [h1, h2]
  linarith

/-- The orbit sum as an integral linear form. -/
def orbitForm (θ : D.datum.Aut) (d : ℕ) (α : D.I) : D.Y →ₗ[ℤ] ℤ :=
  ∑ l ∈ Finset.range d, D.datum.root' α ∘ₗ ((diagramTwist (D := D) θ) ^ l).toLinearMap

theorem orbitForm_apply (θ : D.datum.Aut) (d : ℕ) (α : D.I) (x : D.Y) :
    orbitForm θ d α x = diagramRootSum (D := D) θ d α x := by
  simp [orbitForm, diagramRootSum, LinearMap.sum_apply]

variable {E A B : BasedDatum.{0,0,0}}

/-- The norm character exists and is unique. -/
theorem existsUnique_norm (T : DiagramTorusMaps D D' E A B) (α : D.I) :
    ∃! χ, IsDiagramNorm T α χ := by
  set d := Function.minimalPeriod T.θ.indexEquiv α with hd
  let f := orbitForm T.θ d α
  let π' := T.π.toIntLinearMap
  have hsurj : Function.Surjective π' := T.quotient.onto
  have hker : LinearMap.ker π' ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    obtain ⟨m, hm, y, hy⟩ := (T.quotient.kernel x).mp hx
    have hmul : (m : ℤ) * f x = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, hy, map_sub]
      simp only [f, orbitForm_apply]
      rw [hd, diagramRootSum_twist, sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h (by exact_mod_cast hm.ne')
    · exact h
  let g := π'.liftOfSurjective hsurj ⟨f, hker⟩
  have hg : ∀ x, g (T.π x) = diagramRootSum (D := D) T.θ d α x := by
    intro x
    rw [show T.π x = π' x from rfl, LinearMap.equivOfSurjective_apply]
    exact orbitForm_apply _ _ _ _
  have hbij := LinearMap.IsPerfPair.bijective_left D'.datum.toLinearMap
  obtain ⟨χ, hχ⟩ := hbij.surjective g
  refine ⟨χ, fun x => ?_, fun χ' hχ' => ?_⟩
  · rw [hχ, hg]
  · apply hbij.injective
    rw [hχ]
    ext y'
    obtain ⟨x, rfl⟩ := T.quotient.onto y'
    rw [hχ' x, hg]

end Norm

section Regular

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T}

theorem g_twist_pow (C : DiagramAmbient P H G) (l : ℕ) (y : G.Y) :
    (diagramTwist (D := D) T.θ ^ l) (C.g y) = C.g y := by
  rw [LinearEquiv.pow_apply]
  exact Function.iterate_fixed ((C.fixed (C.g y)).mp ⟨y, rfl⟩) l

/-- On the fixed lattice the orbit sum of length `d` is `d` root values. -/
theorem diagramRootSum_g (C : DiagramAmbient P H G) (d : ℕ) (α : D.I) (y : G.Y) :
    diagramRootSum (D := D) T.θ d α (C.g y) = (d : ℤ) * D.datum.root' α (C.g y) := by
  simp only [diagramRootSum, g_twist_pow C, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable {K : Type} [Field K]

/-- Evaluation on the first torus, computed through the splitting. -/
theorem first_eval (C : DiagramAmbient P H G) {s z} (hsplit : IsDiagramSplitting K C s z)
    (x y) (l : D'.Y →ₗ[ℤ] ℤ) :
    evK K l (diagramFirstCoordinates K T (x, y)) =
      evK K ((l ∘ₗ T.π.toIntLinearMap) ∘ₗ C.g) (diagramSecondCoordinates K C (s x, z y)) := by
  rw [← hsplit x y, evK_baseChange, evK_baseChange]

/-- Roots of the barred ambient group vanish on its connected centre. -/
theorem central_shift (C : DiagramAmbient P H G) (j : G.I) (u : K ⊗[ℤ] B.Y)
    (b : DiagramCenter K H) (w w' : DiagramCenter K G) :
    evK K (G.datum.root' j) (diagramSecondCoordinates K C (u, (b, w))) =
      evK K (G.datum.root' j) (diagramSecondCoordinates K C (u, (b, w'))) := by
  have h0 : G.datum.root' j ∘ₗ (centralLattice G).subtype = 0 := by
    ext ⟨c, hc⟩
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hc j)
  simp only [diagramSecondCoordinates, diagramCentralSum, LinearMap.coprod_apply, map_add,
    evK_baseChange, h0, evK_zero]

theorem second_regular [CharZero K] (C : DiagramAmbient P H G) {ε γ : D'.X →+ Additive Kˣ}
    (hroots : HasDiagramCentralizerRoots C ε) (hreg : DiagramGroupRegular C γ)
    {exp : K → K} (hexp : exp 0 = 1) {s z} (hsplit : IsDiagramSplitting K C s z) (x y)
    (hγ : ∀ χ, ((γ χ).toMul : K) = ((ε χ).toMul : K) *
        exp (diagramToralPoint D' K (diagramFirstCoordinates K T (x, y)) χ))
    (j : G.I) (w : DiagramCenter K G) :
    evK K (G.datum.root' j) (diagramSecondCoordinates K C (s x, ((z y).1, w))) ≠ 0 := by
  intro h0
  rw [central_shift C j _ _ w (z y).2, Prod.mk.eta] at h0
  have hmem : G.datum.root' j ∈ Set.range G.datum.root' := ⟨j, rfl⟩
  rw [hroots] at hmem
  obtain ⟨α, ⟨χ, hnorm, hε⟩, hα⟩ := hmem
  have hX : diagramToralPoint D' K (diagramFirstCoordinates K T (x, y)) χ = 0 := by
    rw [toral_apply, first_eval C hsplit,
      evK_scale (Function.minimalPeriod T.θ.indexEquiv α : ℤ) (l' := G.datum.root' j),
      h0, mul_zero]
    intro m
    rw [← hα]
    simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap]
    rw [hnorm (C.g m), diagramRootSum_g]
  apply hreg α χ hnorm
  rw [hγ χ, hX, hexp, mul_one, hε]

theorem first_regular [CharZero K] (C : DiagramAmbient P H G) {ε γ : D'.X →+ Additive Kˣ}
    (hroots : HasDiagramCentralizerRoots C ε) (hreg : DiagramGroupRegular C γ)
    {exp : K → K} (hexp : exp 0 = 1) {s z} (hsplit : IsDiagramSplitting K C s z) (x y)
    (hγ : ∀ χ, ((γ χ).toMul : K) = ((ε χ).toMul : K) *
        exp (diagramToralPoint D' K (diagramFirstCoordinates K T (x, y)) χ)) :
    ToralRegular (diagramToralPoint D' K (diagramFirstCoordinates K T (x, y))) := by
  intro i
  obtain ⟨a, rfl⟩ := C.firstIndex.surjective i
  rw [toral_apply, first_eval C hsplit,
    evK_scale (((P.row a).normFactor * P.d a : ℕ) : ℤ) (l' := G.datum.root' (C.barredIndex a))]
  · refine mul_ne_zero ?_ ?_
    · have hpos : 0 < (P.row a).normFactor * P.d a :=
        Nat.mul_pos (P.row a).normFactor_pos (P.positive a)
      exact_mod_cast hpos.ne'
    · have h := second_regular C hroots hreg hexp hsplit x y hγ (C.barredIndex a) (z y).2
      rwa [Prod.mk.eta] at h
  · intro m
    simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap]
    have h1 := C.first a (C.g m)
    have h2 := C.barred a m
    rw [diagramRootSum_g] at h1
    rw [h1, h2]
    simp only [nsmul_eq_mul]
    push_cast
    ring

theorem barred_regular [CharZero K] (C : DiagramAmbient P H G) {ε γ : D'.X →+ Additive Kˣ}
    (hroots : HasDiagramCentralizerRoots C ε) (hreg : DiagramGroupRegular C γ)
    {exp : K → K} (hexp : exp 0 = 1) {s z} (hsplit : IsDiagramSplitting K C s z) (x y)
    (hγ : ∀ χ, ((γ χ).toMul : K) = ((ε χ).toMul : K) *
        exp (diagramToralPoint D' K (diagramFirstCoordinates K T (x, y)) χ)) :
    ToralRegular (diagramToralPoint H K (diagramBarredCoordinates K C (s x, (z y).1))) := by
  intro j
  obtain ⟨a, rfl⟩ : ∃ a, C.secondIndex (P.matchRoot a) = j :=
    ⟨P.matchRoot.symm (C.secondIndex.symm j), by simp⟩
  rw [toral_apply]
  have key : evK K (H.datum.toLinearMap (H.datum.root (C.secondIndex (P.matchRoot a))))
        (diagramBarredCoordinates K C (s x, (z y).1)) =
      evK K (G.datum.root' (C.barredIndex a))
        (diagramSecondCoordinates K C (s x, ((z y).1, 0))) := by
    simp only [diagramBarredCoordinates, diagramSecondCoordinates, diagramCentralSum,
      LinearMap.coprod_apply, map_add, evK_baseChange, map_zero, add_zero]
    congr 1
    · apply evK_congr
      intro m
      simp [C.second]
    · apply evK_congr
      intro m
      simp [C.second]
  rw [key]
  exact second_regular C hroots hreg hexp hsplit x y hγ (C.barredIndex a) 0

end Regular

end DiagramAmbientRegular

open DiagramAmbientRegular in
theorem diagramAmbientRegular : DiagramAmbientRegularStatement := by
  intro D D' E A B H G T P C
  refine ⟨fun α => existsUnique_norm T α, ?_⟩
  intro K _ _ ε γ hroots hreg exp hexp s z hsplit x y
  dsimp only
  intro hγ
  refine ⟨first_regular C hroots hreg hexp hsplit x y hγ,
    barred_regular C hroots hreg hexp hsplit x y hγ, fun w j => ?_⟩
  rw [toral_apply]
  exact second_regular C hroots hreg hexp hsplit x y hγ j w

end Langlands.Endoscopy.Weighted
