import Langlands.Endoscopy.Archimedean.InducedOmegaCharacter
import Langlands.Endoscopy.Archimedean.OmegaCharacterProof
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.IrreducibleUnitaryMultiplicityProof

/-! # Distribution characters of twisted normalized inductions -/

noncomputable section

open MeasureTheory Langlands.RealReductive Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals
open scoped Matrix

namespace Langlands.Endoscopy.Archimedean

universe u v w d

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
  {B : TwistedSpace G X} {ω ω' : G →* ℂ}

section Multiplicity

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

/-- The scalar split action makes every closed invariant subspace for the
zero Levi invariant for the full Levi. -/
theorem induction_multiplicity_of_split (P : ParabolicPair R)
    (σ : HilbertRepresentation.{u,w} P.leviSubgroup) (ν : P.ComplexDual)
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (hs : ∀ Y x, σ.action (P.splitPartExp Y) x = Complex.exp (ν Y) • x) :
    ∃ C, HasKTypeMultiplicityBound R (P.normalizedInduction (σ.restrictToZeroLevi P) ν) C := by
  let i : P.zeroLeviSubgroup →* P.leviSubgroup := Subgroup.inclusion fun _ hm => hm.1
  have hunit : (σ.restrictToZeroLevi P).IsUnitary := fun m => hu (i m)
  have hirr : (σ.restrictToZeroLevi P).IsIrreducible := by
    refine ⟨hi.1, fun W hclosed hstable => hi.2 W hclosed ?_⟩
    intro l x hx
    have he : i (P.zeroLeviPart l) * P.splitPartExp (P.splitCoord l) = l :=
      Subtype.ext (P.zeroLeviPart_mul_splitPartExp l)
    rw [← he, map_mul, mul_apply_eq_comp, hs, map_smul]
    exact W.smul_mem _ (hstable (P.zeroLeviPart l) x hx)
  obtain ⟨_, C, hC⟩ := irreducibleUnitaryMultiplicity 𝔸 _ P.zeroLevi
    (σ.restrictToZeroLevi P) hunit hirr
  exact ⟨C, P.hasKTypeMultiplicityBound_normalizedInduction _ ν C hC⟩

variable {n : ℕ} (H : Height B n)

omit [IsTopologicalGroup G] in
theorem Height.group_eq_zero_of_mem_compact {K : Subgroup G} (hK : IsCompact (K : Set G))
    {g : G} (hg : g ∈ K) : H.group g = 0 := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn H.continuous.continuousOn
  have hp (m : ℕ) : H.group (g ^ m) = m • H.group g := by
    induction m with
    | zero =>
      have h : H.group 1 = 0 := by simpa using (H.mul 1 1).symm
      simp [h]
    | succ m ih => rw [pow_succ, H.mul, ih, succ_nsmul]
  by_contra h
  have hpos := norm_pos_iff.mpr h
  obtain ⟨m, hm⟩ := exists_nat_gt (C / ‖H.group g‖)
  have hle := hC (g ^ m) (K.pow_mem hg m)
  rw [hp, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hle
  exact (not_lt_of_ge hle) ((div_lt_iff₀ hpos).mp hm)

/-- A height twist leaves the compact action, hence each space of
compact-type intertwiners, unchanged. -/
theorem Height.multiplicity_twist (z : PW.Parameter n)
    (π : OmegaRepresentation.{u,v,w} B ω) {C : ℝ}
    (hC : HasKTypeMultiplicityBound R π.ordinary C) :
    HasKTypeMultiplicityBound R (π.modify (H.twist ω z)).ordinary C := by
  intro m τ hτ hτi
  have hk (k : R.maximalCompact) :
      (π.modify (H.twist ω z)).ordinary.action k = π.ordinary.action k := by
    change Height.exponential z (H.group k) • π.ordinary.action k = π.ordinary.action k
    rw [H.group_eq_zero_of_mem_compact R.isMaximalCompact.1 k.property]
    simp [Height.exponential]
  have he : intertwiners (π.modify (H.twist ω z)).ordinary.action R.maximalCompact m τ =
      intertwiners π.ordinary.action R.maximalCompact m τ := by
    ext S
    change (∀ (k : R.maximalCompact) (x : Fin m → ℂ), S (τ k *ᵥ x) =
      (π.modify (H.twist ω z)).ordinary.action k (S x)) ↔ _
    simp only [hk]
    exact Iff.rfl
  rw [he]
  exact hC m τ hτ hτi

end Multiplicity

namespace TwistedIntertwiner

variable {ρ : HilbertRepresentation.{u,w} G} {δ : X} (T : TwistedIntertwiner B ω ρ δ)
  (M : Multiplier B ω ω') [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  {f : X → ℂ} {c : ℂ}

theorem hasTrace_phase (γ : X) (a : Circle) (ht : (T.extend.modify M).HasTrace γ μ f c) :
    ((T.phase a).extend.modify M).HasTrace γ μ f ((a : ℂ) * c) := by
  obtain ⟨S, hS, rfl, hi⟩ := ht
  refine ⟨_, isTraceClass_smul (a : ℂ) S hS, operatorTrace_smul _ _ hS, fun x => ?_⟩
  have hop : ((T.phase a).extend.modify M).op γ x =
      (a : ℂ) • (T.extend.modify M).op γ x := by
    change M.factor γ • ρ.action ((B.chart δ).symm γ) ((a : ℂ) • T.op x) =
      (a : ℂ) • M.factor γ • ρ.action ((B.chart δ).symm γ) (T.op x)
    rw [map_smul, smul_comm]
  have he : (fun g : (⊤ : Subgroup G) => f (B.left g γ) •
      ((T.phase a).extend.modify M).ordinary.action g (((T.phase a).extend.modify M).op γ x)) =
      (fun g : (⊤ : Subgroup G) => (a : ℂ) • f (B.left g γ) •
        (T.extend.modify M).ordinary.action g ((T.extend.modify M).op γ x)) := by
    funext g
    erw [hop, map_smul, smul_comm]
    rfl
  rw [he]
  refine ⟨(hi x).1.smul (a : ℂ), ?_⟩
  erw [integral_smul, ← (hi x).2]
  rfl

private theorem trace_zero_of_phase {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (S U : V →L[ℂ] V) (hS : IsTraceClass S)
    (hU : IsUnit U) {a : Circle} (ha : a ≠ 1) (h : ∀ x, U (S x) = (a : ℂ) • S (U x)) :
    operatorTrace S = 0 := by
  obtain ⟨u, rfl⟩ := hU
  let A : V →L[ℂ] V := ↑u
  let D : V →L[ℂ] V := ↑u⁻¹
  have hDA : D.comp A = ContinuousLinearMap.id ℂ V := u.inv_val
  have hAD : A.comp D = ContinuousLinearMap.id ℂ V := u.val_inv
  have he : (A.comp S).comp D = (a : ℂ) • S := by
    ext x
    have hx : A (D x) = x := DFunLike.congr_fun hAD x
    exact (h (D x)).trans (congrArg (fun y => (a : ℂ) • S y) hx)
  have ht := (operatorTraceCyclicity _ _ S A D hS).2.2
  rw [he, operatorTrace_smul _ _ hS, hDA, ContinuousLinearMap.comp_id] at ht
  exact (mul_eq_zero.mp (show ((a : ℂ) - 1) * operatorTrace S = 0 by
    rw [sub_mul, one_mul, ht, sub_self])).resolve_left
      (sub_ne_zero.mpr fun h => ha (Subtype.ext h))

theorem trace_zero_of_conjugatePhase {a : Circle} (ha : a ≠ 1) (hu : T.ConjugatePhase a)
    (ht : (T.extend.modify M).HasTrace δ μ f c) : c = 0 := by
  obtain ⟨U, hU, hcomm, hop⟩ := hu
  obtain ⟨S, hS, rfl, hi⟩ := ht
  let A (g : G) : ρ.Space →L[ℂ] ρ.Space := (T.extend.modify M).ordinary.action g
  let V : ρ.Space →L[ℂ] ρ.Space := (T.extend.modify M).op δ
  let S' : ρ.Space →L[ℂ] ρ.Space := S
  let F (x : ρ.Space) (g : (⊤ : Subgroup G)) := f (B.left g δ) • A g (V x)
  have hF (x : ρ.Space) : Integrable (F x) (μ.comap Subtype.val) := (hi x).1
  have hS' (x : ρ.Space) : S' x = ∫ g, F x g ∂(μ.comap Subtype.val) := (hi x).2
  have hcomm' (g : G) (x : ρ.Space) : U (A g x) = A g (U x) := by
    change U (M.char g • ρ.action g x) = M.char g • ρ.action g (U x)
    rw [map_smul, hcomm g x]
  have hδ (x : ρ.Space) : U (V x) = (a : ℂ) • V (U x) := by
    change U (M.factor δ • ρ.action ((B.chart δ).symm δ) (T.op x)) =
      (a : ℂ) • M.factor δ • ρ.action ((B.chart δ).symm δ) (T.op (U x))
    rw [map_smul, hcomm _ _, hop, map_smul, smul_comm]
  refine trace_zero_of_phase S' U hS hU ha (fun x => ?_)
  rw [hS', hS', ← U.integral_comp_comm (hF x), ← integral_smul]
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  unfold F
  rw [map_smul, hcomm', hδ, map_smul, smul_comm]

end TwistedIntertwiner

theorem inducedOmegaCharacter : InducedOmegaCharacterStatement.{u,v,w,d} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P σ ν hu hi hs ρ
  obtain ⟨C, hC⟩ := induction_multiplicity_of_split P σ ν hu hi hs
  refine ⟨C, hC, ?_⟩
  intro _ _ μ _ X B ω δ T n H z
  have hb := H.multiplicity_twist z T.extend hC
  obtain ⟨D, ⟨htr, hd, _⟩, _⟩ := omegaCharacter R μ (T.extend.modify (H.twist ω z)) C hb
  refine ⟨hb, D, hd, fun a γ f => T.hasTrace_phase _ γ a (htr γ f), fun a ha hconj => ?_⟩
  ext f
  exact T.trace_zero_of_conjugatePhase _ ha hconj (htr δ f)

end Langlands.Endoscopy.Archimedean
