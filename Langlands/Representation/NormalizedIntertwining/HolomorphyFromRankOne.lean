import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral
import Langlands.Representation.NormalizedIntertwining.CocycleReduction
import Langlands.Representation.NormalizedIntertwining.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof
import Langlands.Representation.Shahidi.TwoBlocks

/-! # Holomorphy from rank-one exchanges -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- Two smooth blocks in their given order, on the standard two-block shape. -/
abbrev rankOneBlocks {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear m F.Carrier))
    (B : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)) :
    Blocks.{uF, uV} T (Shahidi.twoBlocks m n hm hn) := by
  refine Fin.cases A ?_
  intro a
  have ha : a = 0 := Subsingleton.elim _ _
  subst a
  exact B

variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- Holomorphy is invariant under equality of the ordered block data, including
the total rank and the labels of the block positions. -/
theorem holomorphic_iff_of_block_data_eq {m n : ℕ} {B : BlockShape m}
    {D : BlockShape n} (hN : m = n) (hL : B.length = D.length)
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData D}
    {σ : Equiv.Perm (Fin B.length)} {τ : Equiv.Perm (Fin D.length)}
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ}
    (hrank : ∀ a, B.size a = D.size (Fin.cast hL a))
    (hblocks : ∀ a, HEq (π a) (ρ (Fin.cast hL a)))
    (hperm : ∀ a, Fin.cast hL (σ a) = τ (Fin.cast hL a))
    (hparam : ∀ a, s a = t (Fin.cast hL a)) :
    IsNormalizedHolomorphicAt F ψ ν σ π s ↔ IsNormalizedHolomorphicAt F ψ ν τ ρ t := by
  subst n
  have hBD := BlockShape.ext_of_size hL hrank
  subst D
  have hπ : π = ρ := funext fun a => eq_of_heq (hblocks a)
  have hσ : σ = τ := Equiv.ext hperm
  have hs : s = t := funext hparam
  subst ρ τ t
  rfl

/-- Holomorphy for an exchange of two adjacent blocks survives induction with the other blocks. -/
theorem adjacentSwap_holomorphic_of_rankOne {N : ℕ} {B : BlockShape N}
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ a, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π a).representation ∧ (π a).IsAdmissible)
    {i j : Fin B.length} (hij : i.val + 1 = j.val) (s : Fin B.length → ℂ)
    (hpair : IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1)
      (rankOneBlocks (B.positive i) (B.positive j) (π i) (π j)) ![s i, s j]) :
    IsNormalizedHolomorphicAt F ψ ν (Equiv.swap i j) π s := by
  have h : i.val + 1 < B.length := hij ▸ j.isLt
  let C := B.adjacentMerge i.val h
  let R := B.adjacentRefinement i.val h
  let m := B.adjacentMergeIndex i.val h
  let e := B.adjacentBlockEquiv i.val h
  let f := C.flattenBlockEquiv R
  let δ (g : Fin C.length) : Blocks F.canonicalTopologicalData (R g) :=
    fun a => π (e ⟨g, a⟩)
  let z (g : Fin C.length) (a : Fin (R g).length) := s (e ⟨g, a⟩)
  let w (g : Fin C.length) : Equiv.Perm (Fin (R g).length) := Fin.revPerm
  have hδ (g a) : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ g a).representation ∧ (δ g a).IsAdmissible :=
    hπ (e ⟨g, a⟩)
  have hL : (R m).length = 2 := B.adjacentRefinement_length_merged i.val h
  have hRank : C.size m = B.size i + B.size j := by
    rw [B.adjacentMerge_size_merged]
    exact congrArg₂ (· + ·) (congrArg B.size (Fin.ext rfl)) (congrArg B.size (Fin.ext hij))
  have hlabel (a : Fin (R m).length) : e ⟨m, a⟩ = ![i, j] (Fin.cast hL a) := by
    apply Fin.ext
    rw [B.adjacentBlockEquiv_val]
    change i.val + a.val + (if i.val < i.val then 1 else 0) = (![i, j] (Fin.cast hL a)).val
    simp only [lt_irrefl, ite_false, Nat.add_zero]
    have ha : a.val < 2 := hL ▸ a.isLt
    by_cases ha0 : a.val = 0
    · rw [show Fin.cast hL a = 0 from Fin.ext ha0]
      change i.val + a.val = i.val
      omega
    · rw [show Fin.cast hL a = 1 from Fin.ext (show a.val = 1 by omega)]
      change i.val + a.val = j.val
      omega
  have hrev (a : Fin (R m).length) :
      Fin.cast hL (w m a) = Equiv.swap 0 1 (Fin.cast hL a) := by
    obtain ⟨b, rfl⟩ := (finCongr hL.symm).surjective a
    fin_cases b <;> apply Fin.ext <;> simp [Fin.revPerm, w, Fin.val_rev, hL]
  have hsingle (g : Fin C.length) (hg : g ≠ m) : w g = 1 := by
    have hlen : (R g).length = 1 :=
      B.adjacentRefinement_length_of_ne i.val h g (fun h => hg (Fin.ext h))
    ext a
    have ha : a.val < (R g).length := a.isLt
    change (Fin.rev a).val = a.val
    rw [Fin.val_rev]
    omega
  have hinner (g : Fin C.length) : IsNormalizedHolomorphicAt F ψ ν (w g) (δ g) (z g) := by
    by_cases hg : g = m
    · subst g
      refine (holomorphic_iff_of_block_data_eq (ψ := ψ) (ν := ν) hRank hL
        (π := δ m) (ρ := rankOneBlocks (B.positive i) (B.positive j) (π i) (π j))
        (s := z m) (t := ![s i, s j]) ?_ ?_ hrev ?_).2 hpair
      · intro a
        change B.size (e ⟨m, a⟩) = ![B.size i, B.size j] (Fin.cast hL a)
        rw [hlabel]
        generalize Fin.cast hL a = b
        fin_cases b <;> rfl
      · intro a
        change HEq (π (e ⟨m, a⟩)) (rankOneBlocks (B.positive i) (B.positive j)
          (π i) (π j) (Fin.cast hL a))
        rw [hlabel]
        generalize Fin.cast hL a = b
        fin_cases b <;> rfl
      · intro a
        change s (e ⟨m, a⟩) = ![s i, s j] (Fin.cast hL a)
        rw [hlabel]
        generalize Fin.cast hL a = b
        fin_cases b <;> rfl
    · obtain ⟨P, hP, hreg⟩ := exists_identity_presentation (ψ := ψ) (ν := ν)
        unnormalizedPresentationExistence_proof (hδ g) (w g) (hsingle g hg)
      exact ⟨P, hP, (hreg (z g)).1⟩
  have hswap (q : (g : Fin C.length) × Fin (R g).length) :
      e ⟨q.1, w q.1 q.2⟩ = Equiv.swap i j (e q) := by
    obtain ⟨g, a⟩ := q
    by_cases hg : g = m
    · subst g
      rw [hlabel, hlabel, hrev]
      generalize Fin.cast hL a = b
      fin_cases b <;> simp
    · rw [hsingle g hg]
      change e ⟨g, a⟩ = Equiv.swap i j (e ⟨g, a⟩)
      symm
      have hne : g.val ≠ i.val := fun h => hg (Fin.ext h)
      have hlen : (R g).length = 1 := B.adjacentRefinement_length_of_ne i.val h g hne
      have ha : a.val < (R g).length := a.isLt
      have hv : (e ⟨g, a⟩).val = g.val + a.val + (if i.val < g.val then 1 else 0) :=
        B.adjacentBlockEquiv_val i.val h ⟨g, a⟩
      apply Equiv.swap_apply_of_ne_of_ne
      · intro he
        have hval : (e ⟨g, a⟩).val = i.val := congrArg Fin.val he
        split_ifs at hv <;> omega
      · intro he
        have hval : (e ⟨g, a⟩).val = j.val := congrArg Fin.val he
        split_ifs at hv <;> omega
  have hFlat : (C.flatten R).length = B.length := B.adjacentRefinement_total_length i.val h
  have he (q : (g : Fin C.length) × Fin (R g).length) : e q = Fin.cast hFlat (f q) := rfl
  have hef (a : Fin (C.flatten R).length) : e (f.symm a) = Fin.cast hFlat a := by
    rw [he, Equiv.apply_symm_apply]
  refine (holomorphic_iff_of_block_data_eq (ψ := ψ) (ν := ν) rfl hFlat
    (π := Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData C R δ)
    (ρ := π) (σ := f.symm.trans ((Equiv.sigmaCongrRight w).trans f))
    (s := fun a => z (f.symm a).1 (f.symm a).2) ?_ ?_ ?_ ?_).1 ?_
  · intro a
    change B.size (e (f.symm a)) = B.size (Fin.cast hFlat a)
    rw [hef]
  · intro a
    change HEq (π (e (f.symm a))) (π (Fin.cast hFlat a))
    rw [hef]
  · intro a
    change Fin.cast hFlat (f ⟨(f.symm a).1, w (f.symm a).1 (f.symm a).2⟩) =
      Equiv.swap i j (Fin.cast hFlat a)
    rw [← he, hswap, hef]
  · intro a
    change s (e (f.symm a)) = s (Fin.cast hFlat a)
    rw [hef]
  · exact blockDiagonalHolomorphy p F ψ ν C R δ hδ w z hinner

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 4000000 in
private theorem holomorphic_mul_of_length_additive {N : ℕ} {B : BlockShape N}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ a, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π a).representation ∧ (π a).IsAdmissible)
    {σ τ : Equiv.Perm (Fin B.length)}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {s : Fin B.length → ℂ}
    (hσ : IsNormalizedHolomorphicAt F ψ ν σ π s)
    (hτ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B σ) τ
      (permutedBlocks σ π) (permutedParameter σ s)) :
    IsNormalizedHolomorphicAt F ψ ν (τ * σ) π s := by
  obtain ⟨P, hP, hPs⟩ := hσ
  obtain ⟨Q, hQ, hQs⟩ := hτ
  obtain ⟨L, ε, hL⟩ := inversionPairFactorsExistence p F ψ ν N B π hπ (τ * σ)
  obtain ⟨M, hM⟩ := unnormalizedPresentationExistence_proof p F ψ ν N B π hπ (τ * σ)
  have hscale := exists_normalizingNumerator_mul_denAt_ne_zero hL hM
  let R := normalizedScale.{uF, uV} (F := F) (π := π) (σ := τ * σ) L ε M hscale
  have hR : IsNormalizedPresentation F ψ ν (τ * σ) π R :=
    isNormalizedPresentation_normalizedScale hL hM hscale
  have hden : ∃ t, P.denAt t * Q.denAt (permutedParameter σ t) ≠ 0 :=
    ⟨s, mul_ne_zero hPs hQs⟩
  let D := P.compose (σ := σ) (σ' := τ) Q hden
  refine ⟨D, ⟨L, ε, M, hL, hM, ?_⟩, ?_⟩
  · intro t
    have hc := cocycleAt_of_length_additive integralCocycle hπ hlen P Q R hP hQ hR t
    have hcleared : R.denAt t • D.num t = D.denAt t • R.num t := by
      rw [RationalFamily.compose_denAt (σ := σ) (σ' := τ) P Q hden t]
      exact hc
    have hRden := normalizedScale_denAt.{uF, uV} (F := F) (π := π) (σ := τ * σ) L ε M hscale t
    have hRnum := normalizedScale_num.{uF, uV} (F := F) (π := π) (σ := τ * σ) L ε M hscale t
    exact smul_relation_of_cocycle hcleared hRden hRnum
  · exact ne_of_eq_of_ne (RationalFamily.compose_denAt (σ := σ) (σ' := τ) P Q hden s)
      (mul_ne_zero hPs hQs)

/-- A normalized permutation operator is holomorphic when each of its inverted two-block
exchanges is holomorphic at the corresponding pair of parameters. -/
theorem normalizedHolomorphic_of_rankOneInversions {N : ℕ} {B : BlockShape N}
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ a, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π a).representation ∧ (π a).IsAdmissible)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hpair : ∀ ab ∈ permutationInversions B.length σ,
      IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1)
        (rankOneBlocks (B.positive ab.1) (B.positive ab.2) (π ab.1) (π ab.2)) ![s ab.1, s ab.2]) :
    IsNormalizedHolomorphicAt F ψ ν σ π s := by
  generalize hk : permutationInversionCount B.length σ = k
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    by_cases hσ : σ = 1
    · obtain ⟨P, hP, hreg⟩ := exists_identity_presentation (ψ := ψ) (ν := ν)
        unnormalizedPresentationExistence_proof hπ σ hσ
      exact ⟨P, hP, (hreg s).1⟩
    obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_adjacent_descent hσ
    let τ := Equiv.swap i j
    have he : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
    have hcount : permutationInversionCount B.length (σ * τ) + 1 =
        permutationInversionCount B.length σ :=
      permutationInversionCount_mul_simpleReflection hij.symm hd
    have hswapCount : permutationInversionCount B.length τ = 1 :=
      permutationInversionCount_simpleReflection hij.symm
    have hlen : permutationInversionCount B.length ((σ * τ) * τ) =
        permutationInversionCount B.length (σ * τ) + permutationInversionCount B.length τ := by
      rw [he, hswapCount]
      exact hcount.symm
    have hlt : i < j := by omega
    have hijInv := (mem_permutationInversions_iff _ _ (i, j)).2 ⟨hlt, hd⟩
    have hfirst := adjacentSwap_holomorphic_of_rankOne π hπ hij.symm s (hpair (i, j) hijInv)
    have hdesc : permutationInversionCount B.length (σ * τ) < k := by
      rw [← hk, ← hcount]
      exact Nat.lt_succ_self _
    have hrest := ih _ hdesc (B := permutedShape B τ) (permutedBlocks τ π)
      (fun a => hπ (τ⁻¹ a)) (σ * τ) (permutedParameter τ s) ?_ rfl
    · exact he ▸ holomorphic_mul_of_length_additive hπ hlen hfirst hrest
    · intro ab hab
      have hmem : (τ ab.1, τ ab.2) ∈ permutationInversions B.length σ := by
        rw [← he, (permutationInversions_mul_of_length_additive (σ * τ) τ hlen).1]
        exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨ab, hab, by
          simp only [permutationOnPairs, τ, Equiv.symm_swap]
          rfl⟩)
      change IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1)
        (rankOneBlocks (B.positive (τ⁻¹ ab.1)) (B.positive (τ⁻¹ ab.2))
          (π (τ⁻¹ ab.1)) (π (τ⁻¹ ab.2))) ![s (τ⁻¹ ab.1), s (τ⁻¹ ab.2)]
      simpa only [τ, Equiv.Perm.inv_def, Equiv.symm_swap] using
        hpair (τ ab.1, τ ab.2) hmem

end Langlands.NormalizedIntertwining
