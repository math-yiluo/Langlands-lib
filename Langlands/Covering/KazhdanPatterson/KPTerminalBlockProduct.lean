import Langlands.Covering.KazhdanPatterson.KPTerminalGeometricPiece
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionBlockIrreducibility
import Langlands.Covering.KazhdanPatterson.KPRefinedPowerCentralFlatten
import Langlands.Covering.KazhdanPatterson.KPInducedProductWeakEquivalence
import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonCommutation
import Langlands.Covering.KazhdanPatterson.KPTensorRealizations

/-! # Irreducible induction of the collected terminal factors -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection
    ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPFamilyRep K H c ε D s

/-- In rank `r` there is an irreducible normalized product of `k` irreducible
genuine factors of the same prescribed weak class. -/
def HasKPIrreducibleInducedProductOfWeakClass (r k : ℕ) (x : KPWeakClass hn K H c D ε) : Prop :=
  ∃ (Q : BlockShape r) (hQ : 0 < Q.length) (γ : ∀ j : Fin Q.length, 𝓡 (Q.size j))
    (hγ : ∀ j, letI := (D (Q.size j)).topology; (γ j).obj.IsIrreducible)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ) (P : 𝓡 r),
    Q.length = k ∧ (∀ j, kpWeakClassOf hn K H c D ε (γ j) (hγ j) = x) ∧
      IsKPInducedProduct hn hA K H c D ε Q hQ γ ω P ∧
      (letI := (D r).topology; P.obj.IsIrreducible)

section Terminal

variable {r : ℕ} (B : BlockShape r) (d : ℕ) (hd : 0 < d) (hsize : ∀ i, d ≤ B.size i)

local notation "S" => terminalBlockRefinement B d hd hsize

set_option maxHeartbeats 500000 in
/-- The terminal geometric piece gives an irreducible normalized product of
the terminal class, with one factor for each source block. -/
theorem exists_irreducibleInducedProduct_terminalBlock
    (hcalc : KPProductCalculus hn hA K H c D ε) (hr : 0 < r)
    (hB : 0 < B.length) (hpre : 0 < ∑ i, (B.size i - d))
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (P : 𝓡 r) (hP : letI := (D r).topology; P.obj.IsIrreducible)
    (eP : letI := (D r).topology; ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ).obj ≅ P.obj)
    (x : KPWeakClass hn K H c D ε) (a : Fˣ)
    {least rest : Multiset (KPWeakClass hn K H c D ε)}
    (hU : IsKPWeakCuspidalSupport hn hA K H c D ε P (least + rest))
    (hcut : HasKPWeakSupportScalarCut hn K H c D ε hA (B.length * d) d a
      ‖kpWeakClassScalarValue hn K H c D ε hA a x‖ least rest)
    (hcount : least.card = B.length)
    (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (B.flatten S))
    (eX : letI := (D r).topology;
      (refinedCoveredFineJacquetFunctor.{u, u} B S (𝒢 r) (D r) hn).obj τ.obj ≅ X.obj)
    (mS : KPShapeComparison (K := K) (H := H) (c := c) (B.flatten S))
    (hSpos : 0 < (B.flatten S).length)
    (α : ∀ j : Fin (B.flatten S).length, 𝓡 ((B.flatten S).size j))
    (hα : ∀ j, letI := (D ((B.flatten S).size j)).topology; (α j).obj.IsIrreducible)
    (ωS : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (hX : IsGenuineMetaplecticTensorProduct (B.flatten S) n (𝒢 r) hn (D r) ε
      (fun j => K ((B.flatten S).size j)) H c mS hA (fun j => D ((B.flatten S).size j))
      hSpos α ωS X)
    (hclasses : HasKPTerminalRefinementWeakClass hn K H c D ε B d hd hsize α hα x) :
    HasKPIrreducibleInducedProductOfWeakClass hn K H c D ε hA (B.length * d) B.length x := by
  let : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  let C := terminalBlockCollection B d hd hsize hB hpre
  obtain ⟨T, mT, hT, A, β, hβ, ωT, hmT, hlen, _, hAmtp, hβclass, hR⟩ :=
    exists_genuineTensor_terminalBlockGeometricPiece hn K H c D ε hA B d hd hsize hB hpre
      (fun s Q hs => hcalc.mapData s hs Q) hcalc hr τ P hP eP x a hU hcut hcount
      X eX mS hSpos α hα ωS hX hclasses
  let hC : 0 < C.length := Nat.zero_lt_two
  let v (i : Fin C.length) := hcalc.mapData (C.size i) (C.positive i) (T i)
  let mᵢ (i : Fin C.length) := (v i).choose
  have hmᵢ (i : Fin C.length) := (v i).choose_spec
  let v₀ := hcalc.mapData r hr C
  let γ := nestedRankRep C T K H c ε D β
  have hγ := isIrreducible_nestedRankRep C T K H c ε D β hβ
  have hpos (i : Fin C.length) := CuspidalSupport.length_pos_of_pos (T i) (C.positive i)
  let q (i : Fin C.length) :=
    exists_isGenuineMetaplecticTensorProduct_some_centralCharacter (T i) n (𝒢 (C.size i)) hn
      (D (C.size i)) ε (fun j => K ((T i).size j)) H c (mᵢ i) hA
      (fun j => D ((T i).size j)) (hpos i) (γ i) (hγ i)
      (C.positive i) hcalc.skew hcalc.radical (hcalc.torus (C.size i))
      (fun j => hcalc.torus ((T i).size j))
  let ω (i : Fin C.length) := (q i).choose
  let τT (i : Fin C.length) := (q i).choose_spec.choose
  have hτ (i : Fin C.length) := (q i).choose_spec.choose_spec
  have hcompat := refinedPowerCentralCompatible_of_flatten C T K H c v₀.choose hC hn ε D
    mᵢ mT hpos hT v₀.choose_spec hmᵢ hmT τT β hr hcalc.torus hcalc.skew hcalc.radical
    ω hτ hβ ωT A hAmtp
  have hirr := isIrreducible_blockInduction_of_refinedInduction C T K H c hn D ε v₀.choose hC
    mᵢ mT hpos hT v₀.choose_spec hmᵢ hmT τT β hr hcalc.torus hcalc.skew hcalc.radical
    ω hτ hβ ωT A hAmtp hcompat hR
  let i : Fin C.length := (1 : Fin 2)
  refine ⟨T i, hpos i, γ i, hγ i, ω i, _, hlen, ?_,
    IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct (hτ i), hirr i⟩
  intro j
  exact (kpWeakClassOf_eq_of_heq hn K H c D ε
    (C.flatten_size_flattenBlockEquiv T ⟨i, j⟩).symm
    (nestedRankRep_heq C T K H c ε D β i j) (hγ i j) (hβ _)).trans (hβclass j)

end Terminal

variable {hn K H c D ε hA} [NeZero n]

set_option maxHeartbeats 300000 in
/-- Once a product of the prescribed number of factors in a common weak class
is irreducible, every product with that class and number of factors is irreducible. -/
theorem HasKPIrreducibleInducedProductOfWeakClass.isIrreducible
    {r k : ℕ} (hr : 0 < r) {x : KPWeakClass hn K H c D ε}
    (h : HasKPIrreducibleInducedProductOfWeakClass hn K H c D ε hA r k x)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {Q : BlockShape r} (hQ : 0 < Q.length)
    {γ : ∀ j : Fin Q.length, 𝓡 (Q.size j)}
    (hγ : ∀ j, letI := (D (Q.size j)).topology; (γ j).obj.IsIrreducible)
    (hlen : Q.length = k) (hclass : ∀ j, kpWeakClassOf hn K H c D ε (γ j) (hγ j) = x)
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r}
    (hP : IsKPInducedProduct hn hA K H c D ε Q hQ γ ω P) :
    letI := (D r).topology; P.obj.IsIrreducible := by
  obtain ⟨Q', hQ', γ', hγ', ω', P', hlen', hclass', hP', hirr'⟩ := h
  have hEq : Q' = Q := BlockShape.ext_of_size (hlen'.trans hlen.symm) fun j =>
    congrArg Sigma.fst ((hclass' j).trans (hclass _).symm)
  subst Q'
  have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε Q γ' γ := fun j =>
    (kpWeakClassOf_eq_iff (hγ' j) (hγ j)).mp ((hclass' j).trans (hclass j).symm)
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  obtain ⟨m', τ', hτ', ⟨e'⟩⟩ := hP'
  have hInd := kpInduced_weaklyEquivalent_of_weakBlockEquivalence hn hA K H c D ε Q hQ hweak hγ
    hr hcalc.skew hcalc.radical hcalc.torus m' m ω' ω τ' τ hτ' hτ
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  exact kpGenuine_isIrreducible_of_iso e (kpGenuine_isIrreducible_of_isKPWeaklyEquivalent hInd
    (kpGenuine_isIrreducible_of_iso e'.symm hirr'))

end Langlands.KazhdanPatterson
