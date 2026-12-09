import Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocyclePermutations
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocyclePresentations
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealParameterCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence

/-! # Reduction of the archimedean normalized cocycle -/

open Set

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] [MeasurableSpace F]

/-- Presentations with the source and target of a given permutation. -/
abbrev PermutationPresentation {N : ℕ} {B : BlockShape N} (π : Blocks F B)
    (σ : Equiv.Perm (Fin B.length)) :=
  MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)

/-- The cleared normalized composition relation for length-additive products. -/
def NormalizedLengthAdditiveFor (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (σ τ : Equiv.Perm (Fin B.length)),
      permutationInversionCount B.length (τ * σ) =
        permutationInversionCount B.length τ + permutationInversionCount B.length σ →
      ∀ (P : PermutationPresentation π σ) (Q : PermutationPresentation (permutedBlocks σ π) τ)
        (R : PermutationPresentation π (τ * σ)),
        IsNormalizedPresentation S a σ π P →
        IsNormalizedPresentation S a (B := permutedShape B σ) τ (permutedBlocks σ π) Q →
        IsNormalizedPresentation S a (τ * σ) π R →
        ∀ s,
          R.den s • (Q.num (permutedParameter σ s)).1.comp (P.num s).1 =
            (P.den s * Q.den (permutedParameter σ s)) • (R.num s).1

/-- The adjacent inverse law at common regular parameters. The resulting
induced vector coincides with the input as a function on `GL_N(F)`. -/
def NormalizedAdjacentInverseFor (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (k k' : Fin B.length), k.val + 1 = k'.val →
      let r := simpleReflection k k'
      ∀ (P : PermutationPresentation π r) (Q : PermutationPresentation (permutedBlocks r π) r),
        IsNormalizedPresentation S a r π P →
        IsNormalizedPresentation S a (B := permutedShape B r) r (permutedBlocks r π) Q →
        ∀ s, P.IsRegularAt s → Q.IsRegularAt (permutedParameter r s) →
          ∀ f : inducedKFinite π s,
            ((Q.value (permutedParameter r s)).1 ((P.value s).1 f)).1 = f.1

variable {N : ℕ} {B : BlockShape N} {π : Blocks F B}

/-- Existence of unnormalized presentations, length-additive composition and
the adjacent inverse law imply the full normalized cocycle. -/
theorem normalizedCocycle_of_length_additive_of_adjacent_inverse (S : ParameterSystem F)
    (hε : ∀ a xs ys, Differentiable ℂ fun z => (S.pairEpsilon xs ys a z : ℂ))
    (hU : UnnormalizedPresentationExistenceFor F)
    (hAdd : NormalizedLengthAdditiveFor S)
    (hInv : NormalizedAdjacentInverseFor S) :
    NormalizedCocycleFor F S := by
  classical
  intro a N B π hπ σ τ P Q R hP hQ hR
  let G := Equiv.Perm (Fin B.length)
  let ρ (u : G) := permutedBlocks u π
  have hAd (u : G) : ∀ i, (ρ u i).IsIrreducibleAdmissible := fun i => hπ (u⁻¹ i)
  have hparams : ∃ ds, IsBlockParameters S π ds := by
    obtain ⟨ds, _, hds, _, _⟩ := hP
    exact ⟨ds, hds⟩
  obtain ⟨ds, hds⟩ := hparams
  have hExists (u v : G) :
      ∃ D : PermutationPresentation (ρ u) v,
        IsNormalizedPresentation S a (B := permutedShape B u) v (ρ u) D := by
    obtain ⟨U, hU'⟩ := hU (S.selfDualMeasure a) N (permutedShape B u) (ρ u) (hAd u) v
    have hdu : IsBlockParameters S (ρ u) (fun i => ds (u⁻¹ i)) := fun i => hds (u⁻¹ i)
    exact exists_normalizedPresentation_of_unnormalized S a (hε a) hdu hU'
  choose D hD using hExists
  let U (u v : G) : Set (Fin B.length → ℂ) := {s | (D u v).IsRegularAt (permutedParameter u s)}
  let W := ⋂ u : G, ⋂ v : G, U u v
  have hUopen (u v : G) : IsOpen (U u v) :=
    (open_dense_preimage_permutedParameter u (D u v).open_dense_regular).1
  have hUdense (u v : G) : Dense (U u v) :=
    (open_dense_preimage_permutedParameter u (D u v).open_dense_regular).2
  have hWo : IsOpen W := isOpen_iInter_of_finite fun u => isOpen_iInter_of_finite (hUopen u)
  have hWd : Dense W := dense_iInter_of_isOpen
    (fun u => isOpen_iInter_of_finite (hUopen u))
    (fun u => dense_iInter_of_isOpen (hUopen u) (hUdense u))
  let Z := {s | P.IsRegularAt s} ∩ ({s | Q.IsRegularAt (permutedParameter σ s)} ∩
    ({s | R.IsRegularAt s} ∩ W))
  have hQreg := open_dense_preimage_permutedParameter σ Q.open_dense_regular
  have hZo : IsOpen Z :=
    P.open_dense_regular.1.inter (hQreg.1.inter (R.open_dense_regular.1.inter hWo))
  have hZd : Dense Z := P.open_dense_regular.2.inter_of_isOpen_left
    (hQreg.2.inter_of_isOpen_left
      (R.open_dense_regular.2.inter_of_isOpen_left hWd R.open_dense_regular.1) hQreg.1)
    P.open_dense_regular.1
  apply cleared_comp_of_nonempty_open (fun i => (hπ i).2)
  refine ⟨Z, hZo, hZd.nonempty, ?_⟩
  rintro s ⟨hPs, hQs, hRs, hsW⟩
  let t (u : G) := permutedParameter u s
  have hreg (u v : G) : (D u v).IsRegularAt (t u) :=
    mem_iInter.mp (mem_iInter.mp hsW u) v
  let V (u : G) : Submodule ℂ (GeneralLinear N F → ℂ) := inducedKFinite (ρ u) (t u)
  let A (u v : G) : V u →ₗ[ℂ] V (v * u) := ((D u v).value (t u)).1
  let T (u v : G) : V u →ₗ[ℂ] V v :=
    (LinearEquiv.ofEq _ _ (congrArg V (inv_mul_cancel_right v u))).toLinearMap.comp (A u (v * u⁻¹))
  have hTval (u v w : G) (h : w * u = v) (f : V u) :
      (T u v f).1 = (A u w f).1 := by
    have hv : v * u⁻¹ = w := by rw [← h, mul_inv_cancel_right]
    exact congrArg (fun x => (A u x f).1) hv
  have hT (u v : G) : T u (v * u) = A u v :=
    LinearMap.ext fun f => Subtype.ext (hTval u (v * u) v rfl f)
  have hRel (u v w : G)
      (hlen : permutationInversionCount B.length (w * v) =
        permutationInversionCount B.length w + permutationInversionCount B.length v) :
      (T (v * u) (w * (v * u))).comp (T u (v * u)) = T u ((w * v) * u) := by
    rw [hT (v * u) w, hT u v, hT u (w * v)]
    exact (value_comp_iff_cleared (hreg u v) (hreg (v * u) w) (hreg u (w * v))).mpr
      (hAdd a N (permutedShape B u) (ρ u) (hAd u) v w hlen
        (D u v) (D (v * u) w) (D u (w * v))
        (hD u v) (hD (v * u) w) (hD u (w * v)) (t u))
  have hComp : ∀ u v w, (T v w).comp (T u v) = T u w := by
    apply linearMap_comp_of_length_additive_of_adjacent_inverse (fun u => ↥(V u)) T
    · intro u v w hlen
      have he : (w * v⁻¹) * (v * u⁻¹) = w * u⁻¹ := by simp [mul_assoc]
      have h := hRel u (v * u⁻¹) (w * v⁻¹) (by rwa [he])
      change (T (v * u⁻¹ * u) ((w * v⁻¹) * (v * u⁻¹ * u))).comp (T u (v * u⁻¹ * u)) =
        T u ((w * v⁻¹) * (v * u⁻¹ * u)) at h
      rw [show v * u⁻¹ * u = v from inv_mul_cancel_right v u,
        show w * v⁻¹ * v = w from inv_mul_cancel_right w v] at h
      exact h
    · intro u k k' hk
      let r := simpleReflection k k'
      have hrr : r * (r * u) = u := by simp [r, ← mul_assoc, simpleReflection]
      change (T (r * u) u).comp (T u (r * u)) = LinearMap.id
      rw [hT u r]
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      exact (hTval (r * u) u r hrr (A u r f)).trans
        (hInv a N (permutedShape B u) (ρ u) (hAd u) k k' hk
          (D u r) (D (r * u) r) (hD u r) (hD (r * u) r)
          (t u) (hreg u r) (hreg (r * u) r) f)
  have hsame (u v : G) {E : PermutationPresentation (ρ u) v}
      (hE : IsNormalizedPresentation S a (B := permutedShape B u) v (ρ u) E)
      (hEs : E.IsRegularAt (t u)) :
      (E.value (t u)).1 = A u v := by
    have he := (value_comp_iff_cleared hEs (hreg (v * u) 1) (hreg u v)).mpr
      (hAdd a N (permutedShape B u) (ρ u) (hAd u) v 1
        (by simp [permutationInversionCount_one]) E (D (v * u) 1) (D u v)
        hE (hD (v * u) 1) (hD u v) (t u))
    have hid := normalized_identity_value S (hD (v * u) 1) (hreg (v * u) 1)
    change ((D (v * u) 1).value (t (v * u))).1.comp (E.value (t u)).1 = A u v at he
    rw [hid, LinearMap.id_comp] at he
    exact he
  apply (value_comp_iff_cleared hPs hQs hRs).mp
  change (Q.value (t σ)).1.comp (P.value (t 1)).1 = (R.value (t 1)).1
  rw [hsame 1 σ hP hPs, hsame σ τ hQ hQs, hsame 1 (τ * σ) hR hRs]
  have hf := hComp 1 σ (τ * σ)
  rw [show T σ (τ * σ) = A σ τ from hT σ τ,
    show T 1 σ = A 1 σ from hT 1 σ, show T 1 (τ * σ) = A 1 (τ * σ) from hT 1 (τ * σ)] at hf
  exact hf

/-- For complex blocks the length-additive hypothesis follows from the complex
parameter comparison and the convergent integral calculation. -/
theorem complex_normalizedCocycle_of_adjacent_inverse
    (hU : UnnormalizedPresentationExistenceFor ℂ)
    (hInv : NormalizedAdjacentInverseFor complexParameterSystem) :
    NormalizedCocycleFor ℂ complexParameterSystem := by
  refine normalizedCocycle_of_length_additive_of_adjacent_inverse complexParameterSystem
    differentiable_complexParameterSystem_pairEpsilon hU ?_ hInv
  intro a N B π hπ σ τ hlen P Q R hP hQ hR
  exact complex_normalized_comp_of_length_additive hπ a hlen hP hQ hR

/-- Real parameter uniqueness up to permutation gives the length-additive hypothesis. -/
theorem real_normalizedCocycle_of_adjacent_inverse
    (hparams : ∀ {n : ℕ} (b : Block ℝ n), b.IsIrreducibleAdmissible →
      ∀ xs ys, IsRealLanglandsParameter b xs → IsRealLanglandsParameter b ys → xs.Perm ys)
    (hU : UnnormalizedPresentationExistenceFor ℝ)
    (hInv : NormalizedAdjacentInverseFor realParameterSystem) :
    NormalizedCocycleFor ℝ realParameterSystem := by
  refine normalizedCocycle_of_length_additive_of_adjacent_inverse realParameterSystem
    differentiable_realParameterSystem_pairEpsilon hU ?_ hInv
  intro a N B π hπ σ τ hlen P Q R hP hQ hR
  exact real_normalized_comp_of_length_additive_of_params_perm hπ
    (fun i => hparams (π i) (hπ i)) a hlen hP hQ hR

end

end Langlands.NormalizedIntertwining.Archimedean
