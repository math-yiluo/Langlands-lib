import Langlands.Global.AdelicEisensteinConstantTermPartsPremises
import Langlands.Global.AdelicBruhatSummandConstantTermFibreStatement
import Langlands.Global.AdelicEisensteinPartsBruhatIdentificationStatement
import Langlands.Global.AdelicBruhatFibreCombinatorics
import Langlands.Global.AdelicBruhatSummandExponentExpansion
import Langlands.Global.LocalWavePacketStandardRegularity
import Langlands.Global.AdelicEisensteinFamilyLinearity

/-! # Regular expansions of the main part and the remainder from the fibre formula

`EisensteinPartsRegularExpansionReductionStatement` derives
`EisensteinPartsRegularExpansionStatement` (Lapid 2011, Proposition 4, (12), (13)) from
`BruhatSummandConstantTermFibreStatement` (the constant term along `R ⊆ Q` of a Bruhat summand
along `Q` is the sum over the fibre of `ι_{Q,R}`) and
`EisensteinPartsBruhatIdentificationStatement` (the main part and the remainder are the sums of
the full-source and of the other Bruhat summands along `Q`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces Langlands.Aubert.General.RationalPointFamily
  StandardParabolicFamily Langlands.Group.RelativeWeylIndexing

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

/-- The fibre formula for the Bruhat summands and the identification of the main part and the
remainder with sums of Bruhat summands imply the regular expansions of
`EisensteinPartsRegularExpansionStatement`. -/
def EisensteinPartsRegularExpansionReductionStatement : Prop :=
  BruhatSummandConstantTermFibreStatement.{0} → EisensteinPartsBruhatIdentificationStatement →
    EisensteinPartsRegularExpansionStatement

set_option maxHeartbeats 8000000 in
theorem eisensteinPartsRegularExpansionReduction :
    EisensteinPartsRegularExpansionReductionStatement := by
  intro hFib hId F _ _ G _ _ T i _ ν hG hi hν 𝓕 idx K hKmax hK hKlevi D N d rho hsmooth hcalc hrho
    π hπ J q v b E DE hv hb hEmer hEreg Ω _ w cw hw hinj hsurj k ψ coeff DM hψ hcoeff hexp Kinf Δ0
    wpar IsReduced Erel DR hErel φM φE bruhat SQ hSQ S hSQS IsLabel
  classical
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Mono 𝓕.i.hom.hom.left := ‹Mono i.hom.hom.left›
  let instW : Fintype (relativeWeylGroup 𝓕.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  have instF : ∀ L : StandardIndex F G 𝓕.i 𝓕.ν,
      Mono (CommGroupScheme.groupHom (𝓕.f L)).hom.hom.left :=
    fun L => (𝓕.rootPresentation L).mono_groupHom_f
  have : IsClosedImmersion (𝓕.p (idx J)).hom.hom.left := 𝓕.isClosedImmersion_p (idx J)
  have : Mono (CommGroupScheme.groupHom (𝓕.f (idx J))).hom.hom.left := instF (idx J)
  -- the Iwasawa property for the minimal standard parabolic
  have hKmin : IsIwasawaCompact (𝓕.p (𝓕.indexOfSimpleRoots ∅)) K := by
    have he : 𝓕.indexOfSimpleRoots ∅ = idx ⟨∅, Finset.empty_mem_powerset _⟩ :=
      Subtype.ext (by simp [StandardParabolicFamily.indexOfSimpleRoots, idx,
        ArthurTruncation.StandardIndex.roots]; rfl)
    rw [he]
    exact hK _
  have hK₀ : IsIwasawaCompact (𝓕.p ⟨∅, Set.empty_subset _⟩) K := by
    have he : (⟨∅, Set.empty_subset _⟩ : StandardIndex F G 𝓕.i 𝓕.ν) =
        idx ⟨∅, Finset.empty_mem_powerset _⟩ :=
      Subtype.ext (by simp [idx, ArthurTruncation.StandardIndex.roots]; rfl)
    rw [he]
    exact hK _
  -- standard regularity gives regularity for the root presentation of `P`
  have htorus : restrictToTorus F 𝓕.i 𝓕.ν (idx J).val = 𝓕.torusRestrictReal (idx J) := by
    have h : torusToParabolic F 𝓕.i 𝓕.ν (idx J).val = 𝓕.torus (idx J) ≫ 𝓕.l (idx J) := by
      have : Mono (𝓕.p (idx J)) := by
        let : Mono (𝓕.p (idx J)).hom.hom.left :=
          (𝓕.isCompatible (idx J)).parabolic.isClosedSubgroup.mono
        have hpOver : Mono (𝓕.p (idx J)).hom.hom := Over.mono_of_mono_left _
        exact (Grp.forget _).mono_of_mono_map (f := 𝓕.p (idx J)) hpOver
      apply (cancel_mono (𝓕.p (idx J))).mp
      exact (torusToParabolic_comp F 𝓕.i 𝓕.ν (idx J).val).trans (by
        rw [Category.assoc]
        exact (𝓕.torus_comp (idx J)).symm)
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [h]
    rfl
  have hreg (R₁ : ℝ) : ∃ R : ℝ, ∀ lam : ComplexCharacterParameter F (𝓕.P (idx J)),
      IsStandardRegularParameter D J.roots R lam →
      (𝓕.rootPresentation (idx J)).IsRegularParameter
        (𝓕.isCompatible (idx J)).splitComponent.isCentralSplitTorus.1.1
        𝓕.maximalSplit.isSplitSubtorus.1 R₁ lam := by
    obtain ⟨R, hR⟩ := 𝓕.exists_isRegularParameter_of_coroot_lt D (idx J)
      (𝓕.isCompatible (idx J)).splitComponent.isCentralSplitTorus.1.1
      𝓕.maximalSplit.isSplitSubtorus.1 R₁
    exact ⟨R, fun lam hlam => hR lam fun α hα hαJ => by
      rw [← htorus]
      exact hlam α hα hαJ⟩
  have hmono {R R' : ℝ} (h : R ≤ R') {lam : ComplexCharacterParameter F (𝓕.P (idx J))}
      (hlam : IsStandardRegularParameter D J.roots R' lam) :
      IsStandardRegularParameter D J.roots R lam :=
    fun α hα hαJ => h.trans_lt (hlam α hα hαJ)
  -- the Bruhat data for `(P, Q)` and `(P, R)`
  obtain ⟨bQ⟩ := 𝓕.nonempty_standardBruhatConstantTermData (idx J) (𝓕.finsetIndex SQ)
  let bR := bruhat S
  -- the identification of the two parts with sums of Bruhat summands along `Q`
  obtain ⟨RB, hRB⟩ := hId F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc hrho π hπ J q
    v b E hv hEreg Ω w cw hw hinj hsurj k ψ coeff hexp Erel
    (fun SQ' S' t a hLJ => (hErel SQ' S' t a hLJ).2.2.1) hKmin SQ hSQ bQ
  -- the fibre formula and the Bruhat formula along `R`, for each inducing form
  have hA (l : Fin q) := hFib F G 𝓕 (idx J) (𝓕.finsetIndex SQ) S hSQS bQ bR K hKmin hKmax rho
    hsmooth hrho (v l) (hv l).1
  choose RA hRA using hA
  have hC (l : Fin q) := StandardParabolicFamily.standardBruhatConstantTerm bR (hK J) hKmin
    (𝓕.rootPresentation (idx J)) (𝓕.isCompatible (idx J)).splitComponent.isCentralSplitTorus.1.1
    𝓕.maximalSplit.isSplitSubtorus.1 rho hsmooth hKmax hrho (v l) (hv l).1
  choose RC hRC using hC
  choose RA' hRA' using fun l => hreg (RA l)
  choose RC' hRC' using fun l => hreg (RC l)
  -- exponent decompositions of the inducing constant terms along the sources of the cells
  have hdec (s : bR.Index) (l : Fin q) :=
    StandardParabolicFamily.exists_nonzero_isAutomorphicExponentDecomposition (fam := 𝓕) K hKmax
      hK₀ hKlevi rho hsmooth hrho (bR.sourceIndex s) (𝓕.constantTerm (bR.sourceIndex s) (v l))
      (constantTermAutomorphy F G 𝓕 Kinf rho hsmooth hrho (idx J) (bR.sourceIndex s)
        (bR.sourceIndex_le s) (v l) (hv l).1)
  choose es ec nd hdecomp hne hnd using hdec
  let n := Finset.univ.sup (fun p : bR.Index × Fin q => nd p.1 p.2)
  have hn (s : bR.Index) (l : Fin q) : nd s l ≤ n :=
    Finset.le_sup (f := fun p : bR.Index × Fin q => nd p.1 p.2) (Finset.mem_univ (s, l))
  -- the cells conjugating `M_P` into `M_Q`
  let main (s : bR.Index) : Prop := ∀ β ∈ J.roots,
    schemeWeylCharacterAction 𝓕.i s.val β ∈ AddSubgroup.closure (SQ : Set (characterLattice T))
  have hQval : ((𝓕.finsetIndex SQ).val : Set (characterLattice 𝓕.T)) =
      (SQ : Set (characterLattice T)) :=
    Set.inter_eq_left.mpr fun α hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp hSQ hα)
  have hfull (s : bR.Index) : bQ.sourceIndex (bQ.fibreIndex bR s) = idx J ↔ main s := by
    rw [bQ.sourceIndex_fibreIndex_eq_iff bR s, hQval]
    exact Iff.rfl
  -- the regularity threshold
  let R₀ := max RB (∑ l, (max 0 (RA' l) + max 0 (RC' l)))
  have hle (l : Fin q) : max 0 (RA' l) + max 0 (RC' l) ≤ R₀ :=
    (Finset.single_le_sum (f := fun l => max 0 (RA' l) + max 0 (RC' l))
      (fun l _ => add_nonneg (le_max_left _ _) (le_max_left _ _)) (Finset.mem_univ l)).trans
      (le_max_right _ _)
  have hRA'le (l : Fin q) : RA' l ≤ R₀ :=
    (le_max_right 0 _).trans ((le_add_of_nonneg_right (le_max_left _ _)).trans (hle l))
  have hRC'le (l : Fin q) : RC' l ≤ R₀ :=
    (le_max_right 0 _).trans ((le_add_of_nonneg_left (le_max_left _ _)).trans (hle l))
  -- constant terms along `R` of sums of Bruhat summands along `Q`
  have hct (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))
      (hlam : IsStandardRegularParameter D J.roots R₀ lam) (p : bQ.Index → Prop) [DecidablePred p] :
      𝓕.constantTerm S (∑ x ∈ Finset.univ.filter p, ∑ l, b l lam • bQ.summand hKmin x (v l) lam) =
        ∑ l, b l lam • ∑ s ∈ Finset.univ.filter (fun s : bR.Index => p (bQ.fibreIndex bR s)),
          bR.summand hKmin s (v l) lam := by
    convert StandardParabolicFamily.constantTerm_sum_fibres bQ bR (fun l => b l lam)
      (fun x l => bQ.summand hKmin x (v l) lam) (fun s l => bR.summand hKmin s (v l) lam)
      (fun x l => ((hRA l) lam (hRA' l lam (hmono (hRA'le l) hlam)) x).1)
      (fun x l => ((hRA l) lam (hRA' l lam (hmono (hRA'le l) hlam)) x).2) p
  -- packaging the exponent expansions of the cells into labelled lists
  have hpack (m : bR.Index → Prop) [DecidablePred m] (flag : Prop)
      (hflag : ∀ s, m s → (main s ↔ flag))
      (P : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) →
        AdelicGroupPoints F G → ℂ)
      (hP : ∀ lam, IsStandardRegularParameter D J.roots R₀ lam →
        𝓕.constantTerm S (P lam) =
          ∑ l, b l lam • ∑ s ∈ Finset.univ.filter m, bR.summand hKmin s (v l) lam) :
      ∃ (mm : ℕ) (L : Fin mm → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
          →ₗ[ℂ] ComplexCharacterParameter F (𝓕.P S)) (c : Fin mm → ComplexCharacterParameter F
          (𝓕.P S)),
        (∀ j, IsLabel (L j) (c j) flag) ∧
        ∀ lam, IsStandardRegularParameter D J.roots R₀ lam →
          ∃ e : Fin mm → AdelicGroupPoints F G → ℂ,
            (∀ j, 𝓕.HasPolynomialOrbit S (L j lam + c j) n (e j)) ∧
            𝓕.constantTerm S (P lam) = ∑ j, e j := by
    let X := Σ s : {s : bR.Index // m s}, Σ l : Fin q, ↥(es s.val l)
    let eX := Fintype.equivFin X
    let L (x : X) := (bR.piece x.1.val).exponentSlope (bR.targetIndex_le x.1.val)
      (bR.targetLeviRetraction x.1.val)
    let c (x : X) := (bR.piece x.1.val).exponentOffset (bR.targetIndex_le x.1.val)
      (bR.targetLeviRetraction x.1.val)
      (x.2.2.val + halfModulusParameter F (𝓕.P (bR.sourceIndex x.1.val)))
    refine ⟨Fintype.card X, fun j => L (eX.symm j), fun j => c (eX.symm j), fun j => ?_,
      fun lam hlam => ?_⟩
    · let x := eX.symm j
      exact ⟨x.1.val, x.2.1, es x.1.val x.2.1, ec x.1.val x.2.1, hflag x.1.val x.1.property,
        hdecomp x.1.val x.2.1, x.2.2.val, x.2.2.property, hne _ _ _ x.2.2.property, rfl, rfl⟩
    · have hcell (s : bR.Index) (l : Fin q) :=
        bR.summand_exponentExpansion hKmin rho hsmooth hrho (v l) (hv l).1 s (es s l) (ec s l)
          (hdecomp s l) n (fun ex hex => (hnd s l ex hex).mono (hn s l)) lam
          (fun g => ((hRC l) lam (hRC' l lam (hmono (hRC'le l) hlam))).1 s g)
          (fun g => ((hRC l) lam (hRC' l lam (hmono (hRC'le l) hlam))).2.1 s g)
      choose terms hterms hsumm using hcell
      let e (x : X) : AdelicGroupPoints F G → ℂ :=
        b x.2.1 lam • terms x.1.val x.2.1 x.2.2.val
      refine ⟨fun j => e (eX.symm j), fun j => ?_, ?_⟩
      · let x := eX.symm j
        exact 𝓕.hasPolynomialOrbit_const_mul S
          (hterms x.1.val x.2.1 x.2.2.val x.2.2.property) (b x.2.1 lam)
      · rw [hP lam hlam, Equiv.sum_comp eX.symm e, Fintype.sum_sigma]
        simp_rw [Fintype.sum_sigma, hsumm, Finset.smul_sum]
        rw [Finset.sum_comm, Finset.sum_subtype (Finset.univ.filter m) (p := m) (by simp)
          (fun s => ∑ l, ∑ ex ∈ es s l, b l lam • terms s l ex)]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => ?_
        exact (Finset.sum_coe_sort (es s.val l) (fun ex => b l lam • terms s.val l ex)).symm
  refine ⟨R₀, n, hpack main True (fun s hs => iff_true_intro hs) (φM SQ) ?_,
    hpack (fun s => ¬ main s) False (fun s hs => iff_false_intro hs) (φE SQ) ?_⟩
  · intro lam hlam
    have h1 : φM SQ lam = ∑ x ∈ Finset.univ.filter (fun x : bQ.Index => bQ.sourceIndex x = idx J),
        ∑ l, b l lam • bQ.summand hKmin x (v l) lam := (hRB lam (hmono (le_max_left _ _) hlam)).1
    rw [h1, hct lam hlam]
    have hfilt : Finset.univ.filter (fun s : bR.Index => bQ.sourceIndex (bQ.fibreIndex bR s) = idx J)
        = Finset.univ.filter main := Finset.filter_congr fun s _ => hfull s
    rw [hfilt]
  · intro lam hlam
    have h2 : φE SQ lam = ∑ x ∈ Finset.univ.filter (fun x : bQ.Index => bQ.sourceIndex x ≠ idx J),
        ∑ l, b l lam • bQ.summand hKmin x (v l) lam := (hRB lam (hmono (le_max_left _ _) hlam)).2
    rw [h2, hct lam hlam]
    have hfilt : Finset.univ.filter (fun s : bR.Index => bQ.sourceIndex (bQ.fibreIndex bR s) ≠ idx J)
        = Finset.univ.filter (fun s => ¬ main s) :=
      Finset.filter_congr fun s _ => not_congr (hfull s)
    rw [hfilt]

end Langlands.Global
