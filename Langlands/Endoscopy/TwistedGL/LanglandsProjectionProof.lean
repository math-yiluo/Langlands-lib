import Langlands.Endoscopy.TwistedGL.LanglandsProjection
import Langlands.Endoscopy.TwistedGL.TemperedStandardHead
import Langlands.Endoscopy.TwistedGL.RowQuotientProof
import Langlands.Endoscopy.TwistedGL.ReorderingNonzeroProof
import Langlands.Endoscopy.TwistedGL.TemperedStandardHeadProof
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof
import Langlands.Representation.Classification.BernsteinUnitaryProductIrreducibilityProof
import Langlands.Representation.CuspidalSupport.CuspidalEmbeddingProof
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Classification.SegmentSocleDecreasingHead

/-! # The Langlands projection for ordered GL rows -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining
  Classification

universe uF uV uG uC

section Generic

variable {G : Type uG} [Group G] {V W W' : Type uC} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ G V} {π : Representation ℂ G W} {τ : Representation ℂ G W'}

/-- An irreducible quotient of a representation with an irreducible head is an
irreducible head: all irreducible quotient maps share the head kernel. -/
theorem isIrreducibleHead_of_surjective (h : IsIrreducibleHead ρ π)
    (hτ : Representation.IsIrreducible τ) (f : ρ.IntertwiningMap τ)
    (hf : Function.Surjective f) : IsIrreducibleHead ρ τ :=
  ⟨hτ, f, hf, fun _ _ _ π' hπ' q hq =>
    (h.headKernel_eq π' hπ' q hq).symm.trans (h.headKernel_eq τ hτ f hf)⟩

/-- If `f` realizes an irreducible admissible head `τ` of `ρ`, every intertwiner
from `ρ` to `τ` is a scalar multiple of `f`. -/
theorem exists_smul_eq_of_isIrreducibleHead [TopologicalSpace G]
    (h : IsIrreducibleHead ρ τ) (hadm : IsAdmissible τ) (f : ρ.IntertwiningMap τ)
    (hf : Function.Surjective f) (r : ρ.IntertwiningMap τ) :
    ∃ a : ℂ, ∀ x, r x = a • f x := by
  have := h.1
  rcases Representation.IsIrreducible.surjective_or_eq_zero r with hr | hr
  · let ef := headEquivOfSurjective f hf (h.headKernel_eq τ h.1 f hf)
    let er := headEquivOfSurjective r hr (h.headKernel_eq τ h.1 r hr)
    obtain ⟨c, hc, -⟩ := admissibleSchur_scalarEndomorphism τ hadm h.1
      (er.toIntertwiningMap.comp ef.symm.toIntertwiningMap)
    refine ⟨c, fun x => ?_⟩
    have h1 : ef.symm (f x) = toHead ρ x := by
      rw [← headEquivOfSurjective_apply f hf (h.headKernel_eq τ h.1 f hf) x]
      exact ef.symm_apply_apply _
    have h2 := congrArg (fun t : τ.IntertwiningMap τ => t (f x)) hc
    simp only [Representation.IntertwiningMap.comp_apply,
      Representation.Equiv.coe_toIntertwiningMap, Representation.IntertwiningMap.smul_apply,
      Representation.IntertwiningMap.id_apply] at h2
    rw [h1] at h2
    rw [← h2]
    exact (headEquivOfSurjective_apply r hr (h.headKernel_eq τ h.1 r hr) x).symm
  · exact ⟨0, fun x => by rw [hr, zero_smul]; rfl⟩

end Generic

section Rows

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

set_option maxHeartbeats 800000 in
/-- The image of the normalized row reversal at strictly decreasing real exponents is
the irreducible head of the row product, given the strict head assertion. -/
theorem blockImage_isIrreducibleHead (hHead : TemperedStandardHeadStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (hn : 0 < n) (D : BlockShape n)
    (ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData D) (u : Fin D.length → ℝ)
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (ρ i).representation)
    (hu : StrictAnti u)
    (P : RationalFamily ρ (permutedBlocks Fin.revPerm ρ) id (permutedParameter Fin.revPerm))
    (hP : IsNormalizedPresentation F ψ ν Fin.revPerm ρ P)
    (hPu : P.IsRegularAt (fun j => (u j : ℂ))) :
    letI := F.canonicalTopologicalData.topology
    IsIrreducibleHead (F.canonicalTopologicalData.twistedProductInduced D ρ u).representation
      (blockImage F.canonicalTopologicalData D ρ Fin.revPerm u P).representation := by
  let := F.canonicalTopologicalData.topology
  have hval : P.value (fun j => (u j : ℂ)) ≠ 0 :=
    (temperedHolomorphy.{uF, uV} p F ψ ν n D ρ hρ Fin.revPerm (fun j => (u j : ℂ)) (by
      intro ij hij
      have hlt := ((mem_permutationInversions_iff _ _ _).mp hij).1
      rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
      exact sub_nonneg.mpr (hu.antitone hlt.le))).2 _ ⟨P, hP, hPu, rfl⟩
  have hne : blockLocalValue F.canonicalTopologicalData D ρ Fin.revPerm u P ≠ 0 := by
    intro h0
    apply hval
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    let e := yEquiv F.canonicalTopologicalData D ρ u
    let e' := yEquiv F.canonicalTopologicalData (permutedShape D Fin.revPerm)
      (permutedBlocks Fin.revPerm ρ) (fun i => u (Fin.revPerm⁻¹ i))
    have hx : blockLocalValue F.canonicalTopologicalData D ρ Fin.revPerm u P (e.symm x) =
        e'.symm (P.value (fun j => (u j : ℂ)) x) :=
      congrArg (fun y => e'.symm (P.value (fun j => (u j : ℂ)) y)) (e.apply_symm_apply x)
    have hx' : e'.symm (P.value (fun j => (u j : ℂ)) x) = 0 := by
      rw [← hx, h0]
      rfl
    exact (e'.apply_symm_apply (P.value (fun j => (u j : ℂ)) x)).symm.trans
      ((congrArg e' hx').trans (map_zero e'))
  exact (hHead F F.canonicalTopologicalData hn D ρ u (fun i => ⟨(hρ i).1, (hρ i).2.2⟩)
    hu.antitone).2 hu _ hne

end Rows

section Induction

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- Induction at parameter zero of blockwise isomorphic families is the normalized
product induction of the second family. -/
theorem nonempty_induced_zero_iso {N : ℕ} (B : BlockShape N) {L π : Blocks.{uF, uV} T B}
    (h : ∀ i, Nonempty (L i ≅ π i)) :
    letI := T.topology
    Nonempty (induced T B L 0 ≅ (T.normalizedProductInductionFunctor B).obj π) :=
  letI := T.topology
  ⟨(T.normalizedProductInductionFunctor B).mapIso
    (Pi.isoMk fun i => SmoothRep.mkIso (zeroTwistEquiv T L i) ≪≫ (h i).some)⟩

end Induction

section Sorted

/-- The parameters of the first ordering are real. -/
theorem firstParameter_im {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
    (v : ∀ g, Fin (S g).length → ℝ) (k : Fin (B.flatten S).length) :
    (firstParameter B S v k).im = 0 := by
  simp [firstParameter, flatParameter, shiftedInner]

set_option maxHeartbeats 800000 in
/-- A list of tempered blocks read in an order of weakly decreasing real parameters
has an irreducible head, given the weak head assertion. -/
theorem sorted_hasIrreducibleHead (hHead : TemperedStandardHeadStatement.{uF, uV})
    {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {N : ℕ} (hN : 0 < N) (D : BlockShape N)
    (ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData D) (s : Fin D.length → ℂ)
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧
        F.canonicalTopologicalData.IsTempered (ρ i).representation)
    (hs : ∀ i, (s i).im = 0) (r : Equiv.Perm (Fin D.length))
    (hr : Antitone (fun i => (s (r i)).re)) :
    letI := F.canonicalTopologicalData.topology
    HasIrreducibleHead (induced F.canonicalTopologicalData (permutedShape D r⁻¹)
      (permutedBlocks r⁻¹ ρ) (permutedParameter r⁻¹ s)).representation := by
  let := F.canonicalTopologicalData.topology
  let u : Fin (permutedShape D r⁻¹).length → ℝ := fun i => (permutedParameter r⁻¹ s i).re
  have hu : Antitone u := by
    intro i j hij
    change (s ((r⁻¹)⁻¹ j)).re ≤ (s ((r⁻¹)⁻¹ i)).re
    rw [inv_inv]
    exact hr hij
  have hpar : (fun j => (u j : ℂ)) = permutedParameter r⁻¹ s := by
    funext j
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      exact (hs _).symm
  obtain ⟨W, _, _, π₀, h₀⟩ := (hHead F F.canonicalTopologicalData hN (permutedShape D r⁻¹)
    (permutedBlocks r⁻¹ ρ) u (fun i => hρ ((r⁻¹)⁻¹ i)) hu).1
  exact ⟨W, _, _, π₀, h₀.of_equiv ((yEquiv F.canonicalTopologicalData _ _ u).trans
    (inducedCast F.canonicalTopologicalData rfl HEq.rfl (heq_of_eq hpar)))⟩

end Sorted

set_option maxHeartbeats 1600000 in
/-- The composite of the reordering value with the row quotient at outer shift zero
is nonzero, given the row factorization and the nonvanishing assertions. -/
theorem langlandsProjection_ne_zero (hRow : RowQuotientStatement.{uF, uV})
    (hReord : ReorderingNonzeroStatement.{uF, uV})
    {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
    (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
    (v : ∀ g, Fin (S g).length → ℝ) (hT : TemperedRows F B S δ) (hv : ∀ g, Antitone (v g))
    (Q : RowFamilies F B S δ (rowReversals B S))
    (hQ : RegularRows F B S δ (rowReversals B S) v ψ ν Q)
    (r : Equiv.Perm (Fin (B.flatten S).length))
    (hr : Antitone (fun i => (firstParameter B S v (r i)).re))
    (A : ReorderingMap F (B.flatten S) (firstBlocks F B S δ) (firstParameter B S v) r)
    (hA : IsReorderingValue.{uF, uV} F (B.flatten S) (firstBlocks F B S δ)
      (firstParameter B S v) r ψ ν A) :
    langlandsProjection.{uF, uV} F B S δ v Q r A ≠ 0 := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨-, hrow⟩ := hRow F ψ ν B S δ (rowReversals B S) v hT hv
  obtain ⟨-, -, hval⟩ := hrow Q hQ 0
  obtain ⟨-, hne⟩ := hReord F ψ ν (B.flatten S) (firstBlocks F B S δ) (firstParameter B S v) r
    (fun i => hT ((B.flattenBlockEquiv S).symm i).1 ((B.flattenBlockEquiv S).symm i).2) hr
  have h2 := (hne A hA).2 _ _ hval
  intro h0
  apply h2
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have hx : langlandsProjection.{uF, uV} F B S δ v Q r A x = 0 := by
    rw [h0]
    rfl
  exact (congrArg (rowEmbedding.{uF, uV} F B S δ (rowReversals B S) v Q 0) hx).trans
    (map_zero _)

set_option maxHeartbeats 1600000 in
/-- AGIKMS Lemma 3.3.1 for ordered rows, from the row factorization, the nonvanishing
of the reordering value and the two head assertions. -/
theorem langlandsProjection_of_components (hRow : RowQuotientStatement.{uF, uV})
    (hReord : ReorderingNonzeroStatement.{uF, uV})
    (hHead : TemperedStandardHeadStatement.{uF, uV}) :
    LanglandsProjectionStatement.{uF, uV} := by
  intro p _ F ψ ν N hN B S δ v π hT hv hU Q hQ L
  let := F.canonicalTopologicalData.topology
  have hrow : ∀ g, IsIrreducibleHead
      (F.canonicalTopologicalData.twistedProductInduced (S g) (δ g) (v g)).representation
      (L g).representation := fun g =>
    blockImage_isIrreducibleHead.{uF, uV} F hHead ψ ν (B.positive g) (S g) (δ g) (v g) (hT g)
      (hv g) (Q g) (hQ g).1 (hQ g).2
  have hiso : ∀ g, Nonempty (L g ≅ π g) := fun g => by
    obtain ⟨hπ, q, hq⟩ := (hU g).1
    obtain ⟨e⟩ := (hrow g).nonempty_equiv_of_quotient hπ q hq
    exact ⟨(SmoothRep.mkIso e).symm⟩
  have hind := nonempty_induced_zero_iso F.canonicalTopologicalData B hiso
  refine ⟨fun g => ⟨hrow g, hiso g⟩, hind, ?_⟩
  intro r hr A hA
  obtain ⟨eind⟩ := hind
  have hτ : Representation.IsIrreducible
      (induced F.canonicalTopologicalData B L 0).representation :=
    (Weil.IsomorphismInvariance.irreducible_iff (SmoothRep.equivOfIso eind)).mpr
      (bernsteinUnitaryProductIrreducibility.{uF, uV} F F.canonicalTopologicalData N B π
        (fun i => ⟨(hU i).1.1, (hU i).2⟩)).1
  have hf0 := langlandsProjection_ne_zero.{uF, uV} hRow hReord F ψ ν B S δ v hT
    (fun g => (hv g).antitone) Q hQ r hr A hA
  have hfs : Function.Surjective (langlandsProjection.{uF, uV} F B S δ v Q r A) := by
    have := hτ
    exact (Representation.IsIrreducible.surjective_or_eq_zero _).resolve_right hf0
  obtain ⟨W, _, _, π₀, h₀⟩ := sorted_hasIrreducibleHead.{uF, uV} hHead F hN (B.flatten S)
    (firstBlocks F B S δ) (firstParameter B S v)
    (fun i => ⟨(hT ((B.flattenBlockEquiv S).symm i).1 ((B.flattenBlockEquiv S).symm i).2).1,
      (hT ((B.flattenBlockEquiv S).symm i).1 ((B.flattenBlockEquiv S).symm i).2).2.2⟩)
    (firstParameter_im B S v) r hr
  have hhead := isIrreducibleHead_of_surjective h₀ hτ _ hfs
  have hadm := (CuspidalSupport.cuspidalEmbedding.{uF, max uF uV} F
    F.canonicalTopologicalData N (induced F.canonicalTopologicalData B L 0) hτ).1
  exact ⟨hf0, hfs, hhead, fun r' => exists_smul_eq_of_isIrreducibleHead hhead hadm _ hfs r'⟩

/-- AGIKMS Lemma 3.3.1 for strictly decreasing rows: the normalized Langlands
projection is nonzero and surjective, its image is the irreducible head of the
first standard module, and every intertwiner to that head is a scalar multiple of
it. -/
theorem langlandsProjectionOrderedRows : LanglandsProjectionStatement.{uF, uV} :=
  langlandsProjection_of_components.{uF, uV} rowQuotientFactorization.{uF, uV}
    reorderingNonzero.{uF, uV} temperedStandardHead.{uF, uV}

end Langlands.Endoscopy.TwistedGL
