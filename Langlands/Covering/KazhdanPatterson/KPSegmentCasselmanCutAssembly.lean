import Langlands.Covering.KazhdanPatterson.KPSegmentCentralNorm
import Langlands.Covering.KazhdanPatterson.KPSegmentJacquetStatement
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact

/-! # The strict maximal Jacquet tests from the ordered segment formulas -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u v

section Cut

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type u} [CommGroup A]
  {G : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) A}
  {D : ∀ r : ℕ, LocalSplitData (projection (G r))} {ε : FaithfulCoefficientCharacter A}
  (Δ : KPSegment.{u, u, v} G D ε)

/-- Every maximal cut divisible by the base rank is the terminal-first cut
for one interior segment boundary. -/
theorem exists_terminalSplitShape_eq_kpMaximalJacquetShape (i : Fin (Δ.degree - 1))
    (hi : Δ.rank ∣ i.val + 1) :
    ∃ (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length),
      kpMaximalJacquetShape Δ.degree i = Δ.terminalSplitShape q hq hqm := by
  obtain ⟨a, ha⟩ := hi
  have ha0 : 0 < a := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ha
  have hleft : a * Δ.rank = i.val + 1 := by rw [Nat.mul_comm, ← ha]
  have hleft_lt : i.val + 1 < Δ.degree := by have := i.isLt; omega
  have ha_lt : a < Δ.length := (Nat.mul_lt_mul_right Δ.rank_pos).mp
    (hleft ▸ hleft_lt)
  let q := Δ.length - a
  have hq : 0 < q := Nat.sub_pos_of_lt ha_lt
  have hqm : q < Δ.length := Nat.sub_lt Δ.length_pos ha0
  refine ⟨q, hq, hqm, ?_⟩
  have hfirst : (Δ.terminal q hqm).degree = i.val + 1 := by
    rw [KPSegment.terminal_degree, show Δ.length - q = a by dsimp [q]; omega, hleft]
  have hsum : (Δ.terminal q hqm).degree + (Δ.initial q hq).degree = Δ.degree :=
    (Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)
  have hsecond : (Δ.initial q hq).degree = Δ.degree - (i.val + 1) := by
    rw [hfirst] at hsum
    omega
  unfold kpMaximalJacquetShape KPSegment.terminalSplitShape
  congr
  · exact hfirst.symm
  · exact hsecond.symm

end Cut

section Spectrum

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s : ℕ, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))


variable (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
  (ω : Subgroup.center (((K Δ.degree).pointwiseMul (determinantTwist H c))).Extension →* ℂˣ)
  (L : letI := (D Δ.degree).topology
    GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε)

/-- The two-block Jacquet module realizes the ordered tensor of a terminal
head and an initial head, each with a specified scalar character. -/
def IsKPTerminalSplitJacquetTensor (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length) : Prop :=
  letI := (D Δ.degree).topology
  let B := Δ.terminalSplitShape q hq hqm
  let σ := ((K Δ.degree).pointwiseMul (determinantTwist H c))
  ∃ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) σ
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (ω₁ : Subgroup.center (((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))).Extension →* ℂˣ)
    (ω₂ : Subgroup.center (((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))).Extension →* ℂˣ)
    (L₁ : letI := (D (Δ.terminal q hqm).degree).topology
      GenuineSmoothRep.{u, u, u}
        (inl ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))) ε)
    (L₂ : letI := (D (Δ.initial q hq).degree).topology
      GenuineSmoothRep.{u, u, u}
        (inl ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))) ε),
    IsKPSegmentHead hn hA K H c D ε (Δ.terminal q hqm) ω₁ L₁ ∧
    IsKPSegmentHead hn hA K H c D ε (Δ.initial q hq) ω₂ L₂ ∧
    IsGenuineMetaplecticTensorProduct B n σ hn (D Δ.degree) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} ((K k).pointwiseMul (determinantTwist H c)) (D k).topology ε)
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)) L₁ L₂)
      ω ((kpNormalizedJacquet σ (D Δ.degree) hn ε B).obj L)

/-- The strict test at a maximal cut that equals a terminal-first cut. -/
theorem strictLocalSpectrum_of_eq_terminalSplitShape
    (hstep : 0 < Δ.exponent) (t s : ℝ) (hs : s = t - Δ.averageExponent)
    (cbase : letI := (D Δ.rank).topology
      UnitaryCentralCharacter (Langlands.twist (kpRealPowerCharacter
        (projection ((K Δ.rank).pointwiseMul (determinantTwist H c))) t)
        Δ.base.obj.representation))
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
    (hcut : IsKPTerminalSplitJacquetTensor hn hA K H c D ε Δ ω L q hq hqm)
    (B : BlockShape Δ.degree) (hB : B = Δ.terminalSplitShape q hq hqm) :
    letI := (D Δ.degree).topology
    HasStrictLocalSpectrum
      (((kpNormalizedJacquet ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε B).obj
        ((kpRealPowerTwist (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) (projection ((K Δ.degree).pointwiseMul (determinantTwist H c)))
          (D Δ.degree).continuous_projection (projection_inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε s).obj L)).obj.representation
        (kpLeviPrefixUniformizerPower ((K Δ.degree).pointwiseMul (determinantTwist H c)) B 1)) := by
  subst hB
  let : TopologicalSpace (NormalizedTwoCocycle.Extension ((K Δ.degree).pointwiseMul (determinantTwist H c))) := (D Δ.degree).topology
  apply hasStrictLocalSpectrum_of_equiv
    (kpNormalizedJacquet_realPowerTwistEquiv ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε
      (Δ.terminalSplitShape q hq hqm) L s)
  exact Exists.elim hcut fun m h₁ => Exists.elim h₁ fun ω₁ h₂ =>
    Exists.elim h₂ fun ω₂ h₃ => Exists.elim h₃ fun L₁ h₄ => Exists.elim h₄ fun L₂ h₅ =>
      strictLocalSpectrum_twist_terminalSplitTensor hn hA K H c D ε (Δ := Δ) (ω := ω)
        q hq hqm hstep t s hs cbase ω₁ ω₂ L₁ L₂ h₅.1 h₅.2.1 m
        ((kpNormalizedJacquet ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε (Δ.terminalSplitShape q hq hqm)).obj L)
        h₅.2.2

/-- The vanishing modules and terminal-first tensor formulas supply all
maximal Jacquet tests after real determinant normalization. -/
theorem IsKPSegmentHead.hasStrictUnitaryKPJacquetSpectra_of_orderedCuts
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L)
    (hirr : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hstep : 0 < Δ.exponent)
    (hzero : letI := (D Δ.degree).topology
      ∀ (i : Fin (Δ.degree - 1)), ¬ Δ.rank ∣ i.val + 1 →
        Subsingleton ((kpNormalizedJacquet (((K Δ.degree).pointwiseMul (determinantTwist H c))) (D Δ.degree) hn ε
          (kpMaximalJacquetShape Δ.degree i)).obj L).obj)
    (hcuts : ∀ (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length),
      IsKPTerminalSplitJacquetTensor hn hA K H c D ε Δ ω L q hq hqm) :
    HasStrictUnitaryKPJacquetSpectra (((K Δ.degree).pointwiseMul (determinantTwist H c))) (D Δ.degree) hn ε L := by
  let σ := ((K Δ.degree).pointwiseMul (determinantTwist H c))
  let T := D Δ.degree
  let : TopologicalSpace σ.Extension := T.topology
  let ξ := ((K Δ.rank).pointwiseMul (determinantTwist H c))
  let T₀ := D Δ.rank
  let : TopologicalSpace ξ.Extension := T₀.topology
  let : IsTopologicalGroup ξ.Extension := T₀.isTopologicalGroup
  let : NeZero n := ⟨by rintro rfl; exact hn (by simp)⟩
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover ξ T₀ Δ.base.obj hirr
  let : Representation.IsIrreducible Δ.base.obj.representation := hirr
  let : Nontrivial Δ.base.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ ξ.Extension) Δ.base.obj.representation.asModule
  have hχopen := SmoothRep.HasCentralCharacter.isOpen_ker Δ.base.obj (ω := χ) hχ
  obtain ⟨t, ⟨cbase⟩⟩ := exists_kpRealPowerCharacter_unitaryCentralCharacter ξ T₀ Δ.rank_pos
    hn Δ.base.obj.representation χ hχopen hχ
  let Ls (s : ℝ) := (kpRealPowerTwist (inl σ) (projection σ) T.continuous_projection
    (projection_inl σ) ε s).obj L
  change ∀ s : ℝ, Nonempty (UnitaryCentralCharacter (Ls s).obj.representation) →
    HasStrictKPMaximalJacquetSpectra σ T hn ε (Ls s)
  intro s hne
  have chead := Classical.choice hne
  have hs := IsKPSegmentHead.unitary_twist_exponent_eq hn hA K H c D ε hL t s cbase chead
  change ∀ i : Fin (Δ.degree - 1),
    HasStrictLocalSpectrum
      (((kpNormalizedJacquet σ T hn ε (kpMaximalJacquetShape Δ.degree i)).obj (Ls s)).obj.representation
        (kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape Δ.degree i) 1))
  intro i
  by_cases hi : Δ.rank ∣ i.val + 1
  · have hex := exists_terminalSplitShape_eq_kpMaximalJacquetShape Δ i hi
    let q := hex.choose
    have hex₂ := hex.choose_spec
    have hq : 0 < q := hex₂.choose
    have hex₃ := hex₂.choose_spec
    have hqm : q < Δ.length := hex₃.choose
    have heq : kpMaximalJacquetShape Δ.degree i = Δ.terminalSplitShape q hq hqm :=
      hex₃.choose_spec
    exact strictLocalSpectrum_of_eq_terminalSplitShape hn hA K H c D ε Δ ω L hstep t s hs cbase
      q hq hqm (hcuts q hq hqm) _ heq
  · let B := kpMaximalJacquetShape Δ.degree i
    apply hasStrictLocalSpectrum_of_equiv (kpNormalizedJacquet_realPowerTwistEquiv σ T hn ε B L s)
    let : Subsingleton ((kpNormalizedJacquet σ T hn ε B).obj L).obj := hzero i hi
    exact hasStrictLocalSpectrum_of_subsingleton

end Spectrum

end Langlands.KazhdanPatterson
