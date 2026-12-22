import Langlands.Stabilization.Global.HeckeFiniteMultiplicity

/-! # Counting isotypic parts with their multiplicities at a fixed finite level -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Analysis Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete.FixedSpectrum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {d n : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
    {X : Fin n → smoothModel F d} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ρ : Representation ℂ (AdelicGroupPoints F G) E}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {K : Subgroup (AdelicGroupPoints F G)}
    (B : FixedSpectrum hs X ρ (discretePart ρ) K)

theorem multiplicityEmbedding_mem (P : PointedIrreducible ρ) {s : ℂ}
    (y : P.space) (hy : ‖y‖ = 1) (hb : y.val ∈ B.block s) (m : multiplicity hρ P) :
    (B.multiplicityEmbedding hρ P y hy hb m).val ∈ isotypicPart ρ hρ P.space := by
  let T := L2Factorization.lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
    (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point m
  exact intertwiner_apply_mem_isotypicPart hρ P T.property y

/-- Charge each detected representation the dimension of its multiplicity
space. Distinct, orthogonal isotypic parts supply disjoint orthonormal families
even when their detecting rows have the same eigenvalue. -/
theorem count_multiplicities {I : Type*} (P : I → PointedIrreducible ρ)
    (ho : Pairwise fun i j => isotypicPart ρ hρ (P i).space ⟂ isotypicPart ρ hρ (P j).space)
    (M : ℝ) (hM : 1 ≤ M) (hd : ∀ i, ∃ s, ‖s‖ ≤ M ∧
      ∃ y : (P i).space, ‖y‖ = 1 ∧ y.val ∈ B.block s) (t : Finset I) :
    (∑ i ∈ t, (Module.finrank ℂ (multiplicity hρ (P i)) : ℝ)) ≤ B.C * 2 ^ B.b * M ^ B.b := by
  classical
  choose s hs' hrow using hd
  choose y hy hb using hrow
  let J := fun i => B.multiplicityEmbedding hρ (P i) (y i) (hy i) (hb i)
  have hfin (i : I) : FiniteDimensional ℂ (multiplicity hρ (P i)) := by
    have := B.finite (s i)
    exact FiniteDimensional.of_injective (J i).toLinearMap (J i).injective
  let V := fun i => (B.block (s i)).subtypeₗᵢ.comp (J i)
  have hortho : OrthogonalFamily ℂ (fun i => ↥(multiplicity hρ (P i))) V := by
    intro i j hij v w
    exact Submodule.isOrtho_iff_inner_eq.mp (ho hij) _
      (B.multiplicityEmbedding_mem hρ (P i) (y i) (hy i) (hb i) v) _
      (B.multiplicityEmbedding_mem hρ (P j) (y j) (hy j) (hb j) w)
  let e := fun i => stdOrthonormalBasis ℂ (multiplicity hρ (P i))
  have he := hortho.orthonormal_sigma_orthonormal (fun i => (e i).orthonormal)
  have h := B.count_orthonormal _ he (fun a => s a.1) M hM (t.sigma fun _ => Finset.univ)
    (fun a _ => ⟨(J a.1 (e a.1 a.2)).property, hs' a.1⟩)
  simpa only [Finset.card_sigma, Finset.card_univ, Fintype.card_fin, Nat.cast_sum] using h

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete.FixedSpectrum

namespace Langlands.Stabilization.Global.HeckeDiscrete

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
    {d : ℕ} {hs : SmoothOfRelativeDimension d X.G.X.hom}
    (R : CountedDiscreteSpectrum hs
      (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive))
    (U : OpenSubgroup (FiniteAdelicGroupPoints F X.G))
    (hU : IsCompact (U : Set (FiniteAdelicGroupPoints F X.G))) (M : ℝ)

/-- The chosen copy contains a unit eigenvector at level `U` with eigenvalue
of norm at most `M`. -/
def spectralWindow : Set D.Parts :=
  {a | ∃ s, ‖s‖ ≤ M ∧ ∃ y : (D.copyOf a).space, ‖y‖ = 1 ∧ y.val ∈ (R.level U hU).block s}

theorem sum_mult_le (t : Finset (D.spectralWindow R U hU M)) (hM : 1 ≤ M) :
    (∑ i ∈ t, (D.mult i.val : ℝ)) ≤ (R.level U hU).C * 2 ^ (R.level U hU).b *
      M ^ (R.level U hU).b := by
  refine (R.level U hU).count_multiplicities D.regular.isometry
    (fun i : D.spectralWindow R U hU M => D.copyOf i.val) ?_ M hM (fun i => i.property) t
  intro i j hij
  have h : i.val.val ⟂ j.val.val := D.regular.pairwise (fun h => hij (Subtype.ext h))
  rw [← D.regular.part_model i.val, ← D.regular.part_model j.val] at h
  exact h

theorem spectralWindow_finite (hM : 1 ≤ M) : (D.spectralWindow R U hU M).Finite := by
  classical
  by_contra hn
  have : Infinite (D.spectralWindow R U hU M) := Set.infinite_coe_iff.mpr hn
  obtain ⟨n, hn⟩ := exists_nat_gt ((R.level U hU).C * 2 ^ (R.level U hU).b *
    M ^ (R.level U hU).b)
  obtain ⟨t, ht⟩ := Finset.exists_card_eq (α := D.spectralWindow R U hU M) n
  apply hn.not_ge
  calc
    (n : ℝ) = ∑ _ ∈ t, (1 : ℝ) := by simp [ht]
    _ ≤ ∑ i ∈ t, (D.mult i.val : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact_mod_cast Nat.succ_le_of_lt (D.mult_pos R i.val)
    _ ≤ _ := D.sum_mult_le R U hU M t hM

/-- An eigenvalue bound for the representations detected by tests of one
Hecke bound. The level and eigenvalue bound are uniform in the test. -/
def HasSpectralBound (A : Set D.Parts) (b : X.D.Bound) : Prop :=
  ∃ (V : OpenSubgroup (FiniteAdelicGroupPoints F X.G))
      (hV : IsCompact (V : Set (FiniteAdelicGroupPoints F X.G))) (L : ℝ), 1 ≤ L ∧
    ∀ f : X.D.space, X.D.HasBound b f.val → ∀ a ∈ A, D.character a f ≠ 0 →
      a ∈ D.spectralWindow R V hV L

/-- Uniform finite character support on the whole Hecke bound, assuming
the detected representations admit a common spectral bound. -/
theorem exists_character_support {A : Set D.Parts} {b : X.D.Bound}
    (h : D.HasSpectralBound R A b) :
    ∃ t : Finset A, ∀ f : X.D.space, X.D.HasBound b f.val →
      ∀ a ∉ t, D.character a.val f = 0 := by
  classical
  obtain ⟨V, hV, L, hL, h⟩ := h
  have hf : {a : A | a.val ∈ D.spectralWindow R V hV L}.Finite :=
    (D.spectralWindow_finite R V hV L hL).preimage (Set.injOn_of_injective Subtype.val_injective)
  refine ⟨hf.toFinset, fun f hb a ha => ?_⟩
  by_contra hne
  exact ha (hf.mem_toFinset.mpr (h f hb a.val a.property hne))

end Langlands.Stabilization.Global.HeckeDiscrete
