import Langlands.Representation.NormalizedIntertwining.UnitaryHolomorphy
import Langlands.Representation.NormalizedIntertwining.SpehBlockHolomorphy
import Langlands.Representation.NormalizedIntertwining.RefinementHolomorphy
import Langlands.Representation.Classification.TadicHeadPieceFactorization
import Langlands.Representation.Classification.SupercuspidalInductionTransports
import Langlands.Representation.Classification.SpehIsomorphismAdapters
import Langlands.Representation.Classification.TwoFactorProductConstituentCommutativityProof
import Langlands.Representation.Parabolic.OrderedProductRegroupingProof

/-!
# Reduction of MW Proposition I.10 to Speh blocks

Mœglin–Waldspurger (1989), proof of Proposition I.10, p. 639: refining every Tadić building
block into Speh representations reduces the unitary case to the Speh case. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

section Pieces

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

private def reindexRankIso {ι : Type} (r : ι → ℕ)
    (σ : letI := T.topology
      ∀ i, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (r i) F.Carrier))
    {i j : ι} (h : i = j) :
    letI := T.topology
    (congrArg r h ▸ σ i) ≅ σ j := by
  subst j
  exact Iso.refl _

set_option maxHeartbeats 400000 in
/-- Induction in stages for a refinement of the blocks: the product over the flattened
shape is the product over `B` of the products over the refinements. -/
private theorem flattenedProductIso {n : ℕ} (B : BlockShape n)
    (S : ∀ i, BlockShape (B.size i))
    (τ : letI := T.topology
      ∀ i k, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear ((S i).size k) F.Carrier)) :
    letI := T.topology
    Nonempty ((T.normalizedProductInductionFunctor (B.flatten S)).obj
      (fun k => τ ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2) ≅
        (T.normalizedProductInductionFunctor B).obj
          (fun i => (T.normalizedProductInductionFunctor (S i)).obj (τ i))) := by
  let := T.topology
  let e := B.flattenBlockEquiv S
  let C := B.flatten S
  let τflat : ∀ k, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (C.size k) F.Carrier) :=
    fun k => τ (e.symm k).1 (e.symm k).2
  have h (q : (j : Fin B.length) × Fin (S j).length) :
      (S q.1).size q.2 = C.size (e q) :=
    (B.flatten_size_flattenBlockEquiv S q).symm
  obtain ⟨ereg⟩ := Parabolic.orderedProductRegrouping.{uF,max uF uV}
    F T n C B S e h
    (fun j k x => B.index_index_eq_flatten S ⟨j,k⟩ x) τflat
  have einner (j : Fin B.length) :
      (T.normalizedProductInductionFunctor (S j)).obj
        (fun k => (h ⟨j,k⟩).symm ▸ τflat (e ⟨j,k⟩)) ≅
      (T.normalizedProductInductionFunctor (S j)).obj (τ j) := by
    apply (T.normalizedProductInductionFunctor (S j)).mapIso
    apply Pi.isoMk
    intro k
    exact reindexRankIso T
      (fun q : (j : Fin B.length) × Fin (S j).length => (S q.1).size q.2)
      (fun q => τ q.1 q.2) (e.symm_apply_apply ⟨j,k⟩)
  exact ⟨ereg ≪≫ (T.normalizedProductInductionFunctor B).mapIso (Pi.isoMk einner)⟩

/-- A Tadić building block (a Speh representation, or a complementary induction
`ν^α u × ν^{-α} u` with `ε ≤ 1 - 2α`) is a twisted product of Speh representations whose
exponents `w` satisfy `|w| < 1/2` and `ε ≤ 1 - 2|w|`. -/
private theorem exists_spehPieces (ε : ℝ) (hε : ε ≤ 1) {n : ℕ} (hn : 0 < n)
    (τ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hτ : letI := T.topology
      (∃ (d : Classification.SpehDatum.{uF, uV} F T)
          (S : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
          (h : d.degree = n),
          d.IsSpeh S ∧ Nonempty ((h ▸ S) ≅ τ)) ∨
        (∃ (d : Classification.SpehDatum.{uF, uV} F T)
          (S : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
          (α : ℝ) (h : 2 * d.degree = n),
          d.IsSpeh S ∧ 0 < α ∧ α < (1 / 2 : ℝ) ∧ ε ≤ 1 - 2 * α ∧
            Nonempty ((h ▸ d.complementaryInduced S α) ≅ τ))) :
    letI := T.topology
    ∃ (R : BlockShape n)
      (ρ : ∀ c, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (R.size c) F.Carrier))
      (w : Fin R.length → ℝ),
      (∀ c, (∃ (d : Classification.SpehDatum.{uF, uV} F T)
          (S : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
          (h : d.degree = R.size c),
          d.IsSpeh S ∧ Nonempty ((h ▸ S) ≅ ρ c)) ∧
        Representation.IsIrreducible (ρ c).representation ∧ (ρ c).IsAdmissible) ∧
      (∀ c, |w c| < 1 / 2 ∧ ε ≤ 1 - 2 * |w c|) ∧
      Nonempty (τ ≅ T.twistedProductInduced R ρ w) := by
  let := T.topology
  rcases hτ with ⟨d, S, h, hS, ⟨eS⟩⟩ | ⟨d, S, α, h, hS, hα0, hα1, hαε, ⟨eS⟩⟩
  · subst h
    have hτS : d.IsSpeh τ := Classification.SpehDatum.IsSpeh.of_iso d hS eS
    have hirr : Representation.IsIrreducible τ.representation := hτS.2.1.1
    refine ⟨CuspidalSupport.LeviAdmissibility.oneBlock d.degree hn, fun _ => τ, fun _ => 0,
      fun _ => ⟨⟨d, S, rfl, hS, ⟨eS⟩⟩, hirr,
        Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible F T
          τ.representation τ.isSmooth hirr⟩,
      fun _ => ⟨by norm_num, by simpa using hε⟩, ?_⟩
    exact ⟨((T.twistedProductInducedZeroIso
      (CuspidalSupport.LeviAdmissibility.oneBlock d.degree hn) (fun _ => τ) (fun _ => 0)
      (fun _ => rfl)) ≪≫ Classification.oneBlockProductIso (T := T) hn τ).symm⟩
  · subst h
    have hirr : Representation.IsIrreducible S.representation := hS.2.1.1
    refine ⟨BlockShape.uniform 2 d.degree (Nat.mul_pos d.length_pos d.rank_pos), fun _ => S,
      fun i => if (i : ℕ) = 0 then α else -α,
      fun _ => ⟨⟨d, S, rfl, hS, ⟨Iso.refl _⟩⟩, hirr,
        Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible F T
          S.representation S.isSmooth hirr⟩, ?_, ⟨eS.symm⟩⟩
    intro c
    dsimp only
    split_ifs
    · rw [abs_of_pos hα0]; exact ⟨hα1, hαε⟩
    · rw [abs_neg, abs_of_pos hα0]; exact ⟨hα1, hαε⟩

end Pieces

/-- MW Proposition I.10 follows from its Speh-block case and the refinement argument. -/
theorem unitaryHolomorphy_of_spehBlock_refinement
    (hA : SpehBlockHolomorphyStatement.{uF, uV})
    (hB : RefinementHolomorphyStatement.{uF, uV}) :
    UnitaryHolomorphyStatement.{uF, uV} := by
  intro p _ F ψ ν N B π hπ ε hε hC σ s hs
  classical
  let T := F.canonicalTopologicalData
  let := T.topology
  choose C τ hτ hπτ using hC
  have hpiece := fun j k => exists_spehPieces T ε hε ((C j).positive k) (τ j k) (hτ j k)
  choose R ρ w hρ hw hτiso using hpiece
  let S' : ∀ j, BlockShape (B.size j) := fun j => (C j).flatten (R j)
  let e' := fun j => (C j).flattenBlockEquiv (R j)
  let ρ' : ∀ j c, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((S' j).size c) F.Carrier) :=
    fun j c => ρ j ((e' j).symm c).1 ((e' j).symm c).2
  let v' : ∀ j, Fin (S' j).length → ℝ := fun j c => w j ((e' j).symm c).1 ((e' j).symm c).2
  have hiso : ∀ j, Nonempty (π j ≅ T.twistedProductInduced (S' j) (ρ' j) (v' j)) := by
    intro j
    obtain ⟨e1⟩ := hπτ j
    obtain ⟨e3⟩ := flattenedProductIso T (C j) (R j)
      (fun k c => T.twistedBlocks (R j k) (ρ j k) (w j k) c)
    exact ⟨e1 ≪≫ (T.normalizedProductInductionFunctor (C j)).mapIso
      (Pi.isoMk fun k => Classical.choice (hτiso j k)) ≪≫ e3.symm⟩
  have hw' : ∀ j c, |v' j c| < 1 / 2 ∧ ε ≤ 1 - 2 * |v' j c| := fun j c => hw j _ _
  refine hB p F ψ ν N B π (fun i => ⟨(hπ i).1, (hπ i).2.1⟩) S' ρ' v'
    (fun j c => (hρ j _ _).2) hiso s ?_ σ
  intro σ'
  refine hA p F ψ ν N (B.flatten S') _ (fun k => (hρ _ _ _).1) _ ?_ σ'
  intro k l hkl
  let E := B.flattenBlockEquiv S'
  have hk : k = E (E.symm k) := (E.apply_symm_apply k).symm
  have hl : l = E (E.symm l) := (E.apply_symm_apply l).symm
  have hlt := (B.flattenBlockEquiv_lt_iff S' (E.symm k) (E.symm l)).mp
    (by rw [← hk, ← hl]; exact hkl)
  obtain ⟨hak, hvk⟩ := hw' (E.symm k).1 (E.symm k).2
  obtain ⟨hal, hvl⟩ := hw' (E.symm l).1 (E.symm l).2
  have h1 := neg_abs_le (v' (E.symm k).1 (E.symm k).2)
  have h2 := le_abs_self (v' (E.symm l).1 (E.symm l).2)
  show -1 < (s (E.symm k).1 + ((v' (E.symm k).1 (E.symm k).2 : ℝ) : ℂ) -
    (s (E.symm l).1 + ((v' (E.symm l).1 (E.symm l).2 : ℝ) : ℂ))).re
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  rcases hlt with hlt | ⟨heq, -⟩
  · have := hs _ _ hlt
    rw [Complex.sub_re] at this
    linarith
  · have hre : (s (E.symm k).1).re = (s (E.symm l).1).re := by rw [heq]
    linarith

end Langlands.NormalizedIntertwining
