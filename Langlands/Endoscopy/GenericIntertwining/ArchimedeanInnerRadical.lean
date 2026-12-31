import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInnerFlag
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual
import Langlands.Representation.RealReductive.ParabolicNilradicalExpChart

/-! # The positive split direction and the inner reflection -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LinearSL2

open Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis Langlands.RealReductive
  Langlands.Shimura SmoothModel RootFourier SelfDualBlocks
open private SplitBlock.diag_real from Langlands.Endoscopy.GenericIntertwining.ArchimedeanBlockHeight

variable {n : ℕ} {K : Type} [RCLike K] {i j : Fin n} (h : i ≠ j)
  [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R (merge i j)) (hu : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)
  (Q : FlagPair P.pair.zeroLevi (order i j))

include h in
theorem inner_diag {X : Matrix (Fin n) (Fin n) K} (hx : X ∈ Q.pair.splitPart) : X.IsDiag := by
  have hl := (P.pair.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp (Q.pair.splitPart_le hx)).1
  have hb := (P.mem_leviLie_iff X).mp hl |>.2
  have hi := (Q.commute_iff X).mp (Q.pair.commute _ Q.pair.regular_mem _ hx)
  intro a b hab
  by_cases e : merge i j a = merge i j b
  · apply hi
    rcases merge_cases e with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (hab he).elim
    · exact (order_lt h).ne
    · exact (order_lt h).ne'
  exact hb _ _ e

include h in
theorem inner_zero {X : Matrix (Fin n) (Fin n) K} (hx : X ∈ Q.pair.splitPart)
    (he : X i i = X j j) : X = 0 := by
  obtain ⟨hl,hz⟩ := P.pair.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp (Q.pair.splitPart_le hx)
  have hs : X ∈ P.pair.splitPart := by
    refine P.mem_split_iff.mpr ⟨(P.pair.mem_leviLie.mp hl).1,Q.pair.dagger_eq X hx,?_⟩
    intro Y _ hY
    rw [← (inner_diag h P Q hx).diagonal_diag,diagonal_commute_iff]
    intro a b hn
    rcases merge_cases (show merge i j a = merge i j b from not_ne_iff.mp fun e => hn (hY _ _ e)) with
      e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [e]
    · exact he
    · exact he.symm
  rwa [P.pair.splitProj_of_mem hs] at hz

include h hd in
theorem inner_span (X : Q.pair.splitPart) : ∃ t : ℝ, X = t • Q.pair.regularElement := by
  let t := (RCLike.re (X.val i i) - RCLike.re (X.val j j)) / 2
  refine ⟨t,sub_eq_zero.mp (Subtype.ext (inner_zero h P Q (X - t • Q.pair.regularElement).property ?_))⟩
  have ht : (t : K) = (X.val i i - X.val j j) / 2 := by
    have hd' : P.pair.zeroLevi.dagger = AlgebraInvolution.ofStar := hd
    simp only [t,RCLike.ofReal_div,RCLike.ofReal_sub,RCLike.ofReal_ofNat,
      SplitBlock.diag_real (P := Q) hd' X i,SplitBlock.diag_real (P := Q) hd' X j]
  change (X.val - t • Q.pair.regular) i i = (X.val - t • Q.pair.regular) j j
  rw [Q.regular]
  simp [order,h.symm,RCLike.real_smul_eq_coe_mul,ht]
  ring

include h hu in
theorem positive_root : Q.pair.positiveRoots.Nonempty := by
  by_contra hn
  have hz : Q.pair.nilradical = ⊥ := by
    rw [ParabolicPair.nilradical,Set.not_nonempty_iff_eq_empty.mp hn]
    simp
  let e := (coord h P hu Q).trans Q.pair.nilradicalExpHomeomorph.symm
  have : Subsingleton Q.pair.nilradical := Submodule.subsingleton_iff_eq_bot.mpr hz
  exact zero_ne_one (e.injective (Subsingleton.elim (e 0) (e 1)))

include h hd hu in
theorem positive_axis : ∃ α ∈ Q.pair.positiveRoots, ∃ A : Q.pair.splitPart, Q.pair.IsTraceDual α A ∧
    ∃ r : ℝ, 0 < r ∧ Q.pair.regularElement = r • A := by
  obtain ⟨α,ha⟩ := positive_root h P hu Q
  obtain ⟨A,hA⟩ := Q.pair.exists_isTraceDual_of_linearForm α
  obtain ⟨t,rfl⟩ := inner_span h P hd Q A
  have hn : Q.pair.regular ≠ 0 := by
    intro he
    have hz : Q.pair.regularElement = 0 := Subtype.ext he
    exact ha.2.ne' (by rw [hz,map_zero])
  have hpos := ha.2
  rw [← hA] at hpos
  change 0 < traceForm (t • Q.pair.regular) Q.pair.regular at hpos
  rw [traceForm_smul_left] at hpos
  have ht := (mul_pos_iff_of_pos_right (Q.pair.traceForm_self_pos_of_mem Q.pair.regular_mem hn)).mp hpos
  exact ⟨α,ha,_,hA,t⁻¹,inv_pos.mpr ht,(inv_smul_smul₀ ht.ne' _).symm⟩

/-- The full rank one data on the canonical two-coordinate copy. -/
def radical (h : i ≠ j) (P : FlagPair R (merge i j)) (hu : R.toUnits = MonoidHom.id _)
    (hd : R.dagger = AlgebraInvolution.ofStar) (Q : FlagPair P.pair.zeroLevi (order i j)) :
    SplitRadical (inside h P hu (merge_eq i j)) Q.pair where
  compact := compact h P hu hd
  unipotent := upper h P hu Q
  H := Q.pair.regularElement
  diagonal := diagonal h P hu Q
  positive := positive_axis h P hu hd Q
  coord := coord h P hu Q
  coe_coord _ := rfl

private def reversed (Q : FlagPair P.pair.zeroLevi (order i j)) :
    FlagPair P.pair.zeroLevi (fun a => -order i j a) where
  pair := Q.pair.oppositePair
  regular := by
    change -Q.pair.regular = _
    rw [Q.regular]
    ext a b
    by_cases he : a = b <;> simp [he]

theorem reflection_axis :
    P.pair.zeroLevi.ad (inside h P hu (merge_eq i j) sl2Weyl) Q.pair.regular =
      Q.pair.oppositePair.regular := by
  apply (Q.ad_regular_iff (reversed P Q) _).mpr
  intro a b e
  rw [P.pair.zeroLevi_toUnits_apply,hu,MonoidHom.id_apply,coe_inside,embed_val]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    simp_all [order,place,sl2Weyl,Matrix.one_apply,eq_comm]

/-- The signed Weyl element acts on the same split component with reversed grading. -/
def reflection (h : i ≠ j) (P : FlagPair R (merge i j)) (hu : R.toUnits = MonoidHom.id _)
    (Q : FlagPair P.pair.zeroLevi (order i j)) : WeylLift Q.pair Q.pair :=
  WeylLift.ofSplit (inside h P hu (merge_eq i j) sl2Weyl)
    (Grading.map_split (P := Q.pair) (Q := Q.pair.oppositePair) (reflection_axis h P hu Q))

theorem reflection_rep (hij : i.val + 1 = j.val) :
    (reflection h P hu Q).ambient.rep =
      Langlands.NormalizedIntertwining.Archimedean.titsLift K (Equiv.swap i j) :=
  embed_weyl h hij

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors

theorem real_position (hij : i.val + 1 = j.val) (a : ℝˣ)
    {R : RealReductiveGroup (Matrix (Fin n) (Fin n) ℝ) (GeneralLinear n ℝ)}
    (P : FlagPair R (merge i j)) (hu : R.toUnits = MonoidHom.id _)
    (hd : R.dagger = AlgebraInvolution.ofStar) (Q : FlagPair P.pair.zeroLevi (order i j))
    (S : FlagPair R completeLabel) :
    RootPosition R (S.lowerCharacter (realScaledCharacter a)) a (reflection h P hu Q).ambient 1 1 :=
  RootPosition.real (w := reflection h P hu Q) (radical h P hu hd Q) rfl
    (lower h P hu (merge_eq i j) S _ hij)

theorem complex_position (hij : i.val + 1 = j.val) (a : ℝˣ)
    {R : RealReductiveGroup (Matrix (Fin n) (Fin n) ℂ) (GeneralLinear n ℂ)}
    (P : FlagPair R (merge i j)) (hu : R.toUnits = MonoidHom.id _)
    (hd : R.dagger = AlgebraInvolution.ofStar) (Q : FlagPair P.pair.zeroLevi (order i j))
    (S : FlagPair R completeLabel) :
    RootPosition R (S.lowerCharacter (complexScaledCharacter (realToComplex a))) a
      (reflection h P hu Q).ambient 1 1 :=
  RootPosition.complex (w := reflection h P hu Q) (radical h P hu hd Q) rfl
    (lower h P hu (merge_eq i j) S _ hij)

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LinearSL2
