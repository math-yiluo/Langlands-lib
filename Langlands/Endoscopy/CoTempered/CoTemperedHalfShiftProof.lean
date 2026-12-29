import Langlands.Endoscopy.CoTempered.CoTemperedHalfShift
import Langlands.Endoscopy.CoTempered.MixedTadicLabels
import Langlands.Representation.Classification.UnitarySpehProductDual
import Langlands.Representation.NormalizedIntertwining.UnitaryHolomorphyProof

/-! # Holomorphy for exchanges of swapped tempered rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

open _root_.CategoryTheory GeneralLinear NormalizedIntertwining
open Langlands.Classification Langlands.Classification.UnitarySpehProduct
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure Langlands.Endoscopy.LocalFactor
open PadicField.TopologicalData MixedOperators

universe u t l

set_option maxHeartbeats 800000

variable {p : ℕ} [Fact p.Prime]

/-- The head of a sum of unitary Tadić rectangles is itself the normalized
product of the centered Speh representations of those rectangles. -/
private theorem centeredProduct (K : PadicField.{u} p) (T : K.TopologicalData) {N : ℕ}
    (π : letI := T.topology; SmoothRep.{0,u,max u l} ℂ (GeneralLinear N K.Carrier))
    (hπ : ∃ M M' : T.Multisegment.{max u l,u}, IsTadicTransposePair M M' ∧
      M'.IsLanglandsHead π) :
    letI := T.topology
    IsUnitarizable π.representation ∧
      ∃ (C : BlockShape N) (τ : NormalizedIntertwining.Blocks.{u,max u l} T C),
        (∀ k, ∃ (D : SpehDatum.{u,l} K T)
          (S : SmoothRep.{0,u,max u l} ℂ (GeneralLinear D.degree K.Carrier))
          (h : D.degree = C.size k), D.IsSpeh S ∧ Nonempty ((h ▸ S) ≅ τ k)) ∧
        Nonempty (π ≅ (T.normalizedProductInductionFunctor C).obj τ) := by
  let := T.topology
  obtain ⟨M, M', hpair, hhead⟩ := hπ
  obtain ⟨r, ρ, A, B, hA, hB, hρ, -, he⟩ := hpair.exists_fin
  rw [he] at hhead
  let a := fun i => tadicMultisegment (ρ i) (A i) (B i) (hB i)
  have hdeg : (∑ i, a i).degree = N := degree_eq_of_isLanglandsHead K T hhead
  rw [multisegment_degree_sum] at hdeg
  let C : BlockShape N := ⟨r, fun i => (a i).degree,
    fun i => tadicMultisegment_degree_pos K T (ρ i) (hA i) (hB i), hdeg⟩
  choose τ hτ using fun i => multisegmentHeadExistence.{u,l} K T (a i)
  have hS := fun i => exists_isSpeh_of_isLanglandsHead.{u,l} (hρ i) (hB i) (hA i) (hτ i)
  have hprod := bernsteinUnitaryProductIrreducibility.{u,l} K T N C τ (by
    intro i
    obtain ⟨D, S, hd, hs, ⟨e⟩⟩ := hS i
    exact ⟨MoeglinWaldspurger.langlandsHead_isIrreducible (hτ i),
      isUnitarizable_of_isSpeh (spehUnitarizability K T) hd hs e⟩)
  have hsum := irreducibleLanglandsHeadProduct.{u,l} K T N C a τ hτ hprod.1
  obtain ⟨e⟩ := (multisegmentHeadClassification.{u,l} K T N (∑ i, a i) (∑ i, a i)
    π _ hhead hsum).mp rfl
  exact ⟨(isUnitarizable_iff_of_equiv (SmoothRep.equivOfIso e)).mpr hprod.2, C, τ, hS, ⟨e⟩⟩

variable {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    {m n : ℕ} {d : Fin m → ℕ} {e : Fin n → ℕ}
    {X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)}
    {Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (e j)}

/-- The ordinary representation of the swapped row has the transposed label,
without having to choose an Arthur row for the original family. -/
private theorem swappedHead (hc : Correspondence.IsFullCorrespondence _ c)
    (hd : ∀ i, 0 < d i) (ht : ∀ i, TemperedA (X i))
    (P : ArthurRow.{u,t,l} σ hσ ψW c (fun i => swapRep (X i))) :
    ∃ M M' : (fieldData F E).Multisegment.{max u l,u}, IsTadicTransposePair M M' ∧
      M'.IsLanglandsHead P.rep := by
  obtain ⟨c₀, h₀, hasm⟩ := assemblyOfFull.{u,t,l} hc
  refine ⟨∑ i, rowLabel c₀ (X i), ∑ i, rowLabel c₀ (swapRep (X i)), ?_,
    P.parameter.rowLabelHead c₀ hasm hd⟩
  exact IsTadicTransposePair.sum fun i => rowLabel_tempered c₀ h₀ (X i) (hd i) (ht i)

/-- For centered Speh products, the bound in MW I.10 is `ε = 1`. -/
private theorem exchange
    (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
    (hc : Correspondence.IsFullCorrespondence _ c)
    (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hX : ∀ i, TemperedA (X i)) (hY : ∀ j, TemperedA (Y j))
    (P : ArthurRow.{u,t,l} σ hσ ψW c (fun i => swapRep (X i)))
    (Q : ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (Y j)))
    (a b : ℂ) (hab : -1 < (a - b).re) :
    IsNormalizedHolomorphicAt.{u,l} (E.asPadicField (p := p)) ψW ν (Equiv.swap 0 1)
      (rankOneBlocks (T := fieldData F E) P.pos Q.pos P.rep Q.rep) ![a, b] := by
  let K := E.asPadicField (p := p)
  let T := fieldData F E
  let := T.topology
  obtain ⟨hu, C, τ, hτ, hC⟩ := centeredProduct.{u,l} K T P.rep (swappedHead hc hd hX P)
  obtain ⟨hv, D, η, hη, hD⟩ := centeredProduct.{u,l} K T Q.rep (swappedHead hc he hY Q)
  let π := rankOneBlocks (T := T) P.pos Q.pos P.rep Q.rep
  refine (unitaryHolomorphy.{u,l} p K ψW ν _ _ π ?_ 1 le_rfl ?_ (Equiv.swap 0 1)
    ![a, b] ?_).1
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact ⟨P.irreducible, TwoFactorCommutativity.isAdmissible_of_isIrreducible
        K T _ P.rep.isSmooth P.irreducible, hu⟩
    · exact ⟨Q.irreducible, TwoFactorCommutativity.isAdmissible_of_isIrreducible
        K T _ Q.rep.isSmooth Q.irreducible, hv⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact ⟨C, τ, fun k => Or.inl (hτ k), hC⟩
    · exact ⟨D, η, fun k => Or.inl (hη k), hD⟩
  · intro i j hij
    have h01 : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
    obtain ⟨rfl, rfl⟩ := h01 i j hij
    exact hab

/-- Holomorphy of both normalized exchanges of swapped tempered rows at
each half-shift, as used in AGIKMS Proposition 4.5.2. -/
theorem coTemperedHalfShift : CoTemperedHalfShiftStatement.{u,t,l} := by
  intro p _ F E σ hσ ψW ν c hc m n d e X Y hd he hX hY P Q x hx
  refine ⟨exchange ν hc hd he hX hY P Q x 0 ?_, exchange ν hc he hd hY hX Q P 0 x ?_⟩
  all_goals
    rcases hx with rfl | rfl <;>
      simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.zero_re] <;> norm_num

end Langlands.Endoscopy.CoTempered
