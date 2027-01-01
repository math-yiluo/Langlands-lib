import Langlands.Endoscopy.GenericIntertwining.ReflectedCompactPair
import Langlands.Endoscopy.GenericIntertwining.PadicAdjacentRegularity
import Langlands.Endoscopy.GenericIntertwining.PadicBlockDualityProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockDualityProof
import Langlands.Endoscopy.GenericIntertwining.CenteredDecomposition

/-! # Reflection of normalizing factors on an adjacent pair -/

noncomputable section
open scoped Classical ComplexConjugate
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ClassicalWeight ArthurNormalization Parameter ClassicalReflection
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open _root_.Langlands.Endoscopy.LocalFactor

universe u v g y t

namespace ArthurNormalization

/-- Reflection of the local factors for opposite nonzero restricted coroots. -/
def ReflectedBlockPairs {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (C : Conventions.{u,v} F E) {k : Kind} {n : ℕ} (L : Levi k n)
    (pair : Weight n → Pair.{u,v} F E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous) : Prop :=
  ∀ β ∈ restrictedCoroots L, β ≠ 0 →
    ReflectedPair C (pair β) (pair (-β)) (cont β) (cont (-β))

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {k : Kind} {n : ℕ}

section Blocks
variable {L : Levi k n} {pair : Weight n → Pair.{u,v} F (baseExtension F)}
    (C : Conventions.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)

theorem ReflectedBlockPairs.of_dual
    (hc : ∀ β ∈ restrictedCoroots L, β ≠ 0 →
      Nonempty (ConjugatePairEquiv (pair β) (pair β).dual))
    (hd : ∀ χ ∈ standardWeights L, ∀ χ' ∈ standardWeights L,
      χ - χ' ≠ 0 → χ - χ' ∈ restrictedCoroots L →
      Nonempty (WeilDeligneRepresentation.Equiv (pair (χ - χ')).dual (pair (-(χ - χ'))))) :
    ReflectedBlockPairs C L pair cont := by
  intro β hb hn
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨a, b, ha, hB, rfl⟩ := exists_sub_of_mem_coroots hr
  rw [map_sub] at hn ⊢
  have hm : restrict L a - restrict L b ∈ restrictedCoroots L :=
    Finset.mem_image.mpr ⟨_, hr, map_sub _ _ _⟩
  obtain ⟨e⟩ := hc _ hm hn
  obtain ⟨i⟩ := hd _ (restrict_mem_standardWeights L ha)
    _ (restrict_mem_standardWeights L hB) hn hm
  exact ReflectedPair.of_conjugateDual _ _ i e

theorem BlockPairs.reflected
    {X : Weight n → Σ d : ℕ, LRep .nonarchimedean (Tower.base F) d}
    (h : BlockPairs L X pair)
    (hc : ∀ β ∈ restrictedCoroots L, β ≠ 0 →
      Nonempty (ConjugatePairEquiv (pair β) (pair β).dual))
    (hx : ∀ χ ∈ standardWeights L, χ ≠ 0 →
      ∃ Z : LRep .nonarchimedean (Tower.base F) (X χ).1,
        X (-χ) = ⟨_, Z⟩ ∧ lClassOf Z = lClassOf (dualL (X χ).2)) :
    ReflectedBlockPairs C L pair cont := by
  apply ReflectedBlockPairs.of_dual C cont hc
  intro χ hχ χ' hχ' hn hr
  apply (padicBlockDuality.{u,v} F).2.2 L X pair h χ hχ χ' hχ' hn hr
  rintro rfl
  exact hx χ hχ (fun he => hn (by rw [he, neg_zero, sub_self]))

theorem UnitaryBlockPairs.reflected {D : Extension F}
    {hd : Module.finrank F.Carrier D.field = 2} {s : Tower.base F} {hs : s ∉ Tower.sub F D}
    {r : ℕ} {L : Levi .linear n}
    {X : Weight n → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F D) d}
    (h : UnitaryBlockPairs hd s hs r L X pair)
    (hc : ∀ β ∈ restrictedCoroots L, β ≠ 0 →
      Nonempty (ConjugatePairEquiv (pair β) (pair β).dual))
    (hx : ∀ χ ∈ standardWeights L, χ ≠ 0 →
      ∃ Z : LRep .nonarchimedean (weilSubgroup F D) (X χ).1, X (-χ) = ⟨_, Z⟩ ∧
        lClassOf Z = lClassOf (dualL ((⟨hd, s.val, hs⟩ : QuadraticWeilLift F D).conjugateL
          (X χ).2))) :
    ReflectedBlockPairs C L pair cont := by
  apply ReflectedBlockPairs.of_dual C cont hc
  intro χ hχ χ' hχ' hn hr
  apply (unitaryBlockDuality.{u,v} F D hd s hs).2 r L X pair h χ hχ χ' hχ' hn hr
  rintro rfl
  exact hx χ hχ (fun he => hn (by rw [he, neg_zero, sub_self]))

end Blocks

variable {E : Extension F} {C : Conventions.{u,v} F E} {L : Levi k n}
    {pair : Weight n → Pair.{u,v} F E} {cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous}
    {G : Type g} [Group G] [TopologicalSpace G] {η : Type*} {std : η → Parabolic G}
    {M : Subgroup G} {B : Type*} [Field B] {A : Frame k n B G} {ι : Type t} [Fintype ι]

/-- Negation of the wall weights exchanges the norms at imaginary parameters. -/
theorem ReflectedBlockPairs.norm_adjacent (h : ReflectedBlockPairs C L pair cont)
    (wt : ι → ClassicalTits.Lattice n) {P Q : LeviParabolic M} {T : Subgroup G}
    (hT : separatingLevis std M P Q = {T})
    (hop : ∀ β, β ∈ leviWeights A L T (P.P ⊓ T) ↔ -β ∈ leviWeights A L T (Q.P ⊓ T))
    {s : ι → ℂ} (hs : ∀ i, (s i).re = 0) :
    let r := normalizingFactor std M C (frameWeightData A L wt pair cont)
    ‖r s Q P‖ = ‖r s P Q‖ := by
  have hT' : separatingLevis std M Q P = {T} := by
    rw [← hT]
    ext U
    exact and_congr_right fun _ => ne_comm
  simp only [normalizingFactor, rootFactorProduct, hT, hT', finprod_mem_singleton,
    leviFactor, frameWeightData, norm_prod]
  symm
  refine Finset.prod_equiv (Equiv.neg _) hop ?_
  intro β hβ
  obtain ⟨χ, _, χ', _, hn, hr, rfl⟩ := exists_standardWeights_of_mem_leviWeights A L hβ
  have hconj (i : ι) : conj (s i) = -s i := by apply Complex.ext <;> simp [hs]
  have he : blockExponent wt (-(χ - χ')) s = conj (blockExponent wt (χ - χ') s) := by
    simp only [blockExponent, Pi.neg_apply, Int.cast_neg, map_sum, map_mul, hconj,
      map_intCast, neg_mul, mul_neg]
  simp only [Equiv.neg_apply, he, (h _ hr hn).norm_rankOneFactor]

open Aubert.General

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    {K : Subgroup G} {V : Type y} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ M V} {H : M →* Multiplicative (ι → ℤ)} {q : ℝ}
    {J : ∀ s, SameLeviFamily M (unramifiedTwist ρ H q s)}

set_option maxHeartbeats 1200000 in
/-- Build the adjacent line tests from the return product, opposite wall
weights and paired integral formulas on open sets. -/
theorem ReflectedBlockPairs.adjacentLineTests
    (h : ReflectedBlockPairs C L pair cont) (wt : ι → ClassicalTits.Lattice n)
    (b : InvariantPositiveForm ρ) (hs : IsSmooth ρ)
    (height : ∀ P ∈ parabolicsWithLevi std M, P.HeightData K H)
    (hm : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi std M)
      (unramifiedTwist ρ H q) J)
    (hprod : SameLeviFamily.PlancherelOn (parabolicsWithLevi std M)
      (unramifiedTwist ρ H q) J (normalizingFactor std M C (frameWeightData A L wt pair cont)))
    (hop : ∀ P ∈ parabolicsWithLevi std M, ∀ Q ∈ parabolicsWithLevi std M,
      ∀ T, separatingLevis std M P Q = {T} →
        ∀ β, β ∈ leviWeights A L T (P.P ⊓ T) ↔ -β ∈ leviWeights A L T (Q.P ⊓ T))
    (hint : Nonempty ι → ∀ P ∈ parabolicsWithLevi std M, ∀ Q ∈ parabolicsWithLevi std M,
      chamberDistance std M P Q = 1 →
      ∃ U : Set (ι → ℂ), IsOpen U ∧ U.Nonempty ∧ ∀ s ∈ U,
        let u := fun i => -conj (s i)
        PairedIntegrals K P Q (unramifiedTwist ρ H q s) (unramifiedTwist ρ H q u)
          (J s P Q) (J u Q P)) :
    SameLeviFamily.AdjacentLineTests.{g,y,t,max g y,max g y}
      K (parabolicsWithLevi std M) (chamberDistance std M) ρ H q J
        (normalizingFactor std M C (frameWeightData A L wt pair cont)) height := by
  intro P hp Q hq hd
  refine ⟨hprod _ hp _ hq, ?_⟩
  intro hι t ht
  let R : OpenSubgroup G := ⟨K, (height P hp).isOpen⟩
  have hR : IsCompact (R : Set G) := (height P hp).compact
  have hadj := SameLeviFamily.ReflectedCompactPair.of_paired
    (μ := RankinSelberg.normalizedCompactOpenHaar R hR) b hs
    (height P hp) (height Q hq) (hint hι P hp Q hq hd)
  let W := CompactRestriction.Space R hR b
  refine ⟨W, inferInstance, inferInstance, W, inferInstance, inferInstance,
    SameLeviFamily.ReflectedCompactPair.dense_adjointTests (L := R) (hL := hR)
      hadj hm hp hq (height P hp) (height Q hq) ht ?_⟩
  change (separatingLevis std M P Q).ncard = 1 at hd
  obtain ⟨T, hT⟩ := Set.ncard_eq_one.mp hd
  apply dense_univ.mono
  intro a _
  apply Eventually.frequently
  refine Eventually.of_forall fun x => h.norm_adjacent wt hT (hop P hp Q hq T hT) ?_
  intro i
  simp [Complex.mul_re, ht]

end ArthurNormalization

end Langlands.Endoscopy.GenericIntertwining
