import Langlands.Stabilization.Geometric.GeometricCorollary
import Langlands.Stabilization.Geometric.LocalizationProof
import Langlands.Stabilization.Geometric.OrbitalSupportProof
import Langlands.Stabilization.Geometric.LeviCoefficientFormulaProof
import Langlands.Stabilization.Geometric.EndoscopicLevelProof
import Langlands.Stabilization.Geometric.InvariantGenerationProof
import Langlands.Stabilization.Geometric.OrbitalGenerationProof
import Langlands.Stabilization.Geometric.CoefficientInductionProof

/-!
# Proof of the geometric corollary and its restriction to each part

This module proves `GeometricCorollaryStatement` as the theorem `geometricCorollary`.
Corollary 10.4 of J. Arthur, *A stable trace formula I. General expansions* (2002),
p. 141 of the author’s manuscript, deduces Global Theorem 1′ from Global Theorem 1.
The proof here also gives the consequences for the orbital forms in
Lemma 7.2 (pp. 95–96), the two expansions of Proposition 10.3 with one threshold on each
semisimple part, and the comparison on each part.
-/

noncomputable section

open Langlands.Global Filter
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {L : OrbitalLevis A}

namespace OrbitalLevis

/-- Over one part, a discrete set of indices of a family of bases has finitely many members. -/
private theorem finite_part {J : A.ζ.Part A.V → Type u}
    (B : ∀ p, Module.Basis (J p) ℂ (A.D.U p)) (E : Set (Σ p, J p))
    (he : A.T.DiscreteIndices E) (p : A.ζ.Part A.V) :
    {j | (⟨p, j⟩ : Σ q, J q) ∈ E}.Finite := by
  by_cases h : Nonempty (J p)
  · obtain ⟨j⟩ := h
    obtain ⟨f, hf⟩ : ∃ f : A.T.space, ¬ Disjoint (A.T.support f) (A.ζ.locus A.V p) := by
      by_contra! hn
      apply (B p).ne_zero j
      apply Subtype.ext
      exact LinearMap.ext fun f => (localization A.D).1 p (B p j) f (hn f)
    have hs := he (A.T.support f) ⟨{f}, by simp⟩
    exact (hs.preimage_embedding (Function.Embedding.sigmaMk p)).subset fun _ hj => ⟨hj, hf⟩
  · exact Set.finite_empty.subset fun j _ => (h ⟨j⟩).elim

/-- Global Theorem 1′ and the supports of the coefficients give the comparison on one part. -/
private theorem compare_part (hr : ∀ j, (L.levi j).RestrictionLaws)
    (hc : A.C.Covers .orbital L.ΓE L.ΔE) (he : L.OrbitalComparison)
    (p : A.ζ.Part A.V) : PartComparison A p := by
  constructor
  · unfold CoefficientFamilies.invariantBlocks
    apply congrArg (A.D.A p).repr.symm
    ext j
    by_cases hj : (⟨p, j⟩ : A.D.Γ) ∈ L.ΓE
    · exact he.1 _ hj
    exact (not_ne_iff.mp (mt (hc.2.1 ⟨p, j⟩) hj)).trans (not_ne_iff.mp (mt (hc.1 ⟨p, j⟩) hj)).symm
  intro h
  have hz (d : A.D.delta p) (hd : (⟨p, d⟩ : A.D.ΔE) ∉ A.D.Δ) :
      A.C.residualCoordinates .orbital p d = 0 := by
    by_contra hn
    have hm := hc.2.2 h ⟨p, d⟩ hn
    apply hn
    apply he.2 h _ hm
    rw [(orbitalSupport L).2.2.1 hr]
    exact fun hs => hd hs.2
  refine ⟨?_, hz⟩
  intro f hf
  apply LinearMap.mem_ker.mpr
  let R := A.C.invariantBlocks .orbital p - A.C.properSum .orbital p
  let b := (A.D.B p).repr R
  have expand : R.val f = ∑ d ∈ b.support, b d * (A.D.B p d).val f := by
    have hh := congrArg (fun a : A.D.U p => a.val f) ((A.D.B p).repr.symm_apply_apply R).symm
    simpa only [b, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul] using hh
  refine expand.trans (Finset.sum_eq_zero fun d hd => mul_eq_zero_of_right _ ?_)
  have hs : (⟨p, d⟩ : A.D.ΔE) ∈ A.D.Δ := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hd) (hz d hn)
  exact LinearMap.mem_ker.mp (hs hf)

namespace OrdinaryData

variable [DecidableEq (Place F)] (O : L.OrdinaryData)

include O in
/-- The ordinary expansion (2.8) generates the invariant blocks. -/
private theorem generated : L.InvariantGenerated := by
  have hf (p : A.ζ.Part A.V) : {j | (⟨p, j⟩ : A.D.Γ) ∈ L.Γ}.Finite :=
    (finite_part (A := A) A.D.A L.ΓE O.discrete p).subset fun _ hj => (orbitalSupport L).2.1 hj
  exact ((invariantGeneration L O.W O.restriction).2 O.X hf O.elliptic O.expansion).2.1

variable {Vram Vfund : Finset (Place F)} (H : O.ComparisonInputs.{u,v,w,r,s} Vram Vfund)

/-- The expansions (10.10) and (10.11) with one threshold on each part. -/
private theorem uniform (he : L.EndoscopicFormula O.W O.X H.sM H.quasi) : O.FormulasOnParts H := by
  intro p
  have hf := finite_part (A := A) A.D.A L.ΓE O.discrete p
  have hg := finite_part (A := A) A.D.B L.ΔE H.discrete p
  have he' : ∀ᶠ S in atTop, ∀ j ∈ {j | (⟨p, j⟩ : A.D.Γ) ∈ L.ΓE},
      ∀ h : A.V ⊆ S, (O.X S h).EndoscopicFormulaAt O.W ⟨p, j⟩ :=
    (eventually_all_finite hf).mpr fun j hj => he.1 _ hj
  by_cases hG : A.G.toMultipleGroup.IsQuasiSplit
  · have hs : ∀ᶠ S in atTop, ∀ d ∈ {d | (⟨p, d⟩ : A.D.ΔE) ∈ L.ΔE},
        ∀ h : A.V ⊆ S, (O.X S h).StableFormulaAt O.W hG (H.quasi hG) (H.sM S h) ⟨p, d⟩ :=
      (eventually_all_finite hg).mpr fun d hd => he.2 hG _ hd
    exact (he'.and hs).mono fun _ hh h => ⟨fun j hj => hh.1 j hj h, fun _ d hd => hh.2 d hd h⟩
  · exact he'.mono fun _ hh h => ⟨fun j hj => hh j hj h, fun h => (hG h).elim⟩

/-- Global Theorem 1′ for one setting, by `orbitalComparisonOfElliptic`. -/
private theorem compare (he : L.EndoscopicFormula O.W O.X H.sM H.quasi) : L.OrbitalComparison := by
  refine orbitalComparisonOfElliptic L O.W O.X H.sM H.quasi O.restriction O.expansion he
    ?_ H.largeΓ H.largeΔ
  refine (O.elliptic.and H.global).mono fun S hh h => ?_
  obtain ⟨he, hj⟩ := hh.1 h
  obtain ⟨hc, hk, hd⟩ := hh.2 h
  exact ⟨he.1, hc, fun j => ⟨(hj j).1, hk j⟩, hd⟩

end OrdinaryData

end OrbitalLevis

/-- Corollary 10.4 of *A stable trace formula I*, with its consequences for the orbital forms
and for each semisimple part. -/
theorem geometricCorollary : GeometricCorollaryStatement.{u,v,w,r,s} := by
  intro E F _ _ _ C b L O hC hb ht i Vram Vfund hV H
  have gen := orbitalGeneration C b L hb (fun j => (O j).generated)
    (fun j => (O j).restriction) ht i
  have hf := leviCoefficientFormula E (O i).W (O i).X H.sM H.quasi Vram Vfund hV
    H.variation (O i).discrete H.discrete gen.2.2 H.level
  have hc := (O i).compare H hf
  have hs := (((coefficientInduction C).2 hC).2 b hb).1 i
  have form := (((orbitalSupport (L i)).2.2.2.2 (O i).generated gen.1).2.2.2
    (hs.2 .orbital).1).2.2.2.1 (O i).restriction hc
  exact ⟨(O i).uniform H hf, hc, form.1, form.2,
    OrbitalLevis.compare_part (O i).restriction gen.2.2 hc⟩

end Langlands.Stabilization.Geometric
