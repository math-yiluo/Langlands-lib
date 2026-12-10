import Langlands.Covering.CentralCoverMaximalConstantTermAscent
import Langlands.Global.AdelicLeadingCuspidalInjectivityReduction

/-! Injectivity from the leading exponents at minimal nonzero constant-term rank. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set TensorProduct Polynomial Multiplicative
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupPoints InfiniteAdelicGroupPoints StandardParabolicFamily AdelicSubgroupPoints

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (j : CoverStandardRadicalLifts fam π σ)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {d N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG) (rho : MatrixRepresentation G (Fin N))
  (s : ∀ Q : StandardIndex F G fam.i fam.ν, CoverPositiveSplitSection fam π Q) (f : E → ℂ)

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "B₀" => (Subtype.mk ∅ (empty_subset Δ) : Idx)
local notation "Param[" P "]" => ComplexCharacterParameter F (fam.P P)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem mem_translateSpan_of_exponent_sum (J : Idx)
    (sJ : Multiplicative (RealCharacterDual F (fam.P J)) →* E) (g : E → ℂ)
    (S : Finset Param[J]) (parts : Param[J] → E → ℂ) (k : Param[J] → ℕ)
    (hsum : g = ∑ mu ∈ S, parts mu)
    (hdeg : ∀ mu ∈ S, HasCoverSplitExponentOfDegree sJ mu (k mu) (parts mu))
    (nu : Param[J]) (hnu : nu ∈ S) :
    parts nu ∈ Submodule.span ℂ (Set.range fun a => fun x => g (sJ a * x)) := by
  obtain ⟨a, hSep⟩ := exists_coverSplitParameterSeparatingLog fam J nu (S.erase nu) (by simp)
  let T := leftTranslationEnd (sJ (ofAdd a))
  let c (mu : Param[J]) := Complex.exp (complexParameterPairing F (fam.P J) mu a)
  let r (mu : Param[J]) : ℂ[X] := (X - C (c mu)) ^ (k mu + 1)
  let q : ℂ[X] := ∏ mu ∈ S.erase nu, r mu
  have hkill (mu : Param[J]) (hm : mu ∈ S) : aeval T (r mu) (parts mu) = 0 :=
    coverSplitExponentPolynomial sJ mu (k mu) (parts mu) (hdeg mu hm) a
  have hOthers (mu : Param[J]) (hm : mu ∈ S) (hne : mu ≠ nu) : aeval T q (parts mu) = 0 := by
    have hmem : mu ∈ S.erase nu := Finset.mem_erase.mpr ⟨hne, hm⟩
    rw [show q = (∏ x ∈ (S.erase nu).erase mu, r x) * r mu from ((S.erase nu).prod_erase_mul r hmem).symm,
      map_mul, Module.End.mul_apply, hkill mu hm, map_zero]
  have heval : aeval T q g = aeval T q (parts nu) := by
    rw [hsum, map_sum, Finset.sum_eq_single nu (fun mu hm hne => hOthers mu hm hne) (fun h => (h hnu).elim)]
  have hCoprime (mu : Param[J]) (hm : mu ∈ S.erase nu) : IsCoprime (r mu) (r nu) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hSep mu hm)).isUnit).pow
  obtain ⟨b, c', hb⟩ := IsCoprime.prod_left (t := S.erase nu) hCoprime
  change b * q + c' * r nu = 1 at hb
  have hp := congrArg (fun p : ℂ[X] => aeval T p (parts nu)) hb
  rw [map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply, ← heval, map_mul, Module.End.mul_apply,
    hkill nu hnu, map_zero, add_zero, map_one, Module.End.one_apply] at hp
  have hp' : aeval T (b * q) g = parts nu := by
    rw [map_mul, Module.End.mul_apply]
    exact hp
  rw [← hp']
  exact aeval_mem_splitTranslateSpan sJ g (mem_splitTranslateSpan_self sJ g) (ofAdd a) (b * q)

/-- An automorphic covering function vanishes if every constant term whose
proper lower terms vanish has a finite split decomposition with no nonzero leading exponent. -/
def CoverLeadingConstantTermInjectivityStatement : Prop :=
  have := hπ
  have := hσ
  have := ‹IsTopologicalGroup E›
  0 < N → ∀ {K : Subgroup A}, IsIwasawaCompact (fam.p B₀) K →
  ∀ (Ki : Subgroup (InfiniteAdelicGroupPoints F G)), CompactIwasawa.IsMaximalCompact Ki →
  IsCoverAutomorphicFunctionOn hG hcalc π σ.range Ki rho f →
  (∀ P : Idx, (∀ Q, Q < P → j.constantTerm Q f = 0) →
    ∃ (S : Finset Param[P]) (parts : Param[P] → E → ℂ), j.constantTerm P f = ∑ mu ∈ S, parts mu ∧
      ∀ mu ∈ S, HasCoverSplitExponent (s P).lift mu (parts mu) ∧
        (parts mu ≠ 0 → ¬ fam.IsLeadingExponent P mu)) →
  f = 0

set_option maxHeartbeats 4800000 in
theorem coverLeadingConstantTermInjectivity : j.CoverLeadingConstantTermInjectivityStatement hπ hσ
    hG hcalc rho s f := by
  intro hN K hK Ki hKi hf hData
  have : Finite Idx := fam.finite_standardIndex
  let := Fintype.ofFinite Idx
  have hAll (n : ℕ) : ∀ J : Idx, J.val.ncard = n → j.constantTerm J f = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro J₀ hJ₀
      by_contra hNonzero
      have hLower (Q : Idx) (hQ : Q.val.ncard < n) : j.constantTerm Q f = 0 := ih _ hQ Q rfl
      have hChoice (J : Idx) : ∃ (S : Finset Param[J]) (parts : Param[J] → E → ℂ) (k : Param[J] → ℕ),
          (J.val.ncard = n → j.constantTerm J f = ∑ mu ∈ S, parts mu) ∧
          ∀ mu ∈ S, HasCoverSplitExponentOfDegree (s J).lift mu (k mu) (parts mu) ∧
            (parts mu ≠ 0 → ¬ fam.IsLeadingExponent J mu) := by
        by_cases hJ : J.val.ncard = n
        · obtain ⟨S, parts, hsum, hParts⟩ := hData J fun Q hQ => hLower Q
            ((Set.ncard_lt_ncard hQ (fam.finite_index_set J)).trans_le hJ.le)
          choose! k hk using fun mu hm => (hParts mu hm).1
          exact ⟨S, parts, k, fun _ => hsum, fun mu hm => ⟨hk mu hm, (hParts mu hm).2⟩⟩
        · exact ⟨∅, 0, 0, fun h => (hJ h).elim, by simp⟩
      choose S parts k hsum hParts using hChoice
      have hEx : ∃ mu ∈ S J₀, parts J₀ mu ≠ 0 := by
        by_contra! hz
        exact hNonzero ((hsum J₀ hJ₀).trans (Finset.sum_eq_zero hz))
      let Candidates := (Finset.univ.sigma S).filter fun z => z.1.val.ncard = n ∧ parts z.1 z.2 ≠ 0
      have hMem (J : Idx) (mu : Param[J]) : (⟨J, mu⟩ : Sigma fun P => Param[P]) ∈ Candidates ↔
          mu ∈ S J ∧ J.val.ncard = n ∧ parts J mu ≠ 0 := by simp [Candidates, Finset.mem_sigma]
      have hExists : Candidates.Nonempty := by
        obtain ⟨mu, hm, hne⟩ := hEx
        exact ⟨⟨J₀, mu⟩, (hMem J₀ mu).mpr ⟨hm, hJ₀, hne⟩⟩
      let score (z : Sigma fun P => Param[P]) :=
        pair fam.T (fam.realExponent z.1 z.2) ((1 : ℝ) ⊗ₜ[ℤ] fam.ν)
      obtain ⟨⟨P, lam⟩, hSel, hMax⟩ := Candidates.exists_max_image score hExists
      obtain ⟨hLam, hP, hNZ⟩ := (hMem P lam).mp hSel
      have hNotLead := (hParts P lam hLam).2 hNZ
      unfold IsLeadingExponent closedPositiveChamber at hNotLead
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hNotLead
      obtain ⟨α, hα, hαNeg⟩ := hNotLead
      change pair fam.T (fam.realExponent P lam) ((1 : ℝ) ⊗ₜ[ℤ] fam.coroots.coroot α) < 0 at hαNeg
      have hαP : α.val ∉ P.val := by
        intro h
        rw [fam.pair_realExponent_coroot_eq_zero P lam α h] at hαNeg
        exact lt_irrefl _ hαNeg
      let R : Idx := ⟨insert α.val P.val, insert_subset hα P.property⟩
      let a₀ : R.val := ⟨α.val, mem_insert _ _⟩
      let Q (a : R.val) := fam.removeSimpleRoot R a.val
      have hEq : P = Q a₀ := Subtype.ext (by
        ext x
        change x ∈ P.val ↔ x ∈ insert α.val P.val ∩ (Δ \ {α.val})
        exact ⟨fun hx => ⟨Or.inr hx, P.property hx, fun he => hαP (he ▸ hx)⟩,
          fun hx => hx.1.resolve_left hx.2.2⟩)
      have hCard (a : R.val) : (Q a).val.ncard = n := by
        have ha : a.val ∉ (Q a).val := fun h => h.2.2 rfl
        have h1 := Set.ncard_insert_of_notMem ha (fam.finite_index_set (Q a))
        have h2 := Set.ncard_insert_of_notMem hαP (fam.finite_index_set P)
        rw [show insert a.val (Q a).val = R.val from fam.insert_removeSimpleRoot a.property] at h1
        change R.val.ncard = P.val.ncard + 1 at h2
        omega
      have hAsc (P' : Idx) (he : P' = Q a₀) (nu : Param[P']) (hnu : nu ∈ S P') (hnuNZ : parts P' nu ≠ 0) :
          ∃ (a : R.val) (mu : Param[Q a]), mu ∈ S (Q a) ∧ parts (Q a) mu ≠ 0 ∧
            (0 ≤ pair fam.T (fam.realExponent (Q a) mu)
              ((1 : ℝ) ⊗ₜ[ℤ] fam.coroots.coroot ⟨a.val, (R.property a.property).1.1⟩)) ∧
            fam.realExponent P' nu - fam.realExponent (Q a) mu ∈ fam.rootSpanReal R.val := by
        subst P'
        refine j.coverMaximalConstantTermAscent hπ hσ hG hcalc rho R s f hN hK Ki hKi hf ?_
          (fun a => S (Q a)) (fun a => parts (Q a)) (fun a => k (Q a))
          (fun a => hsum (Q a) (hCard a)) ?_ a₀ nu hnu hnuNZ
        · intro a J hJ
          exact hLower J ((Set.ncard_lt_ncard hJ (fam.finite_index_set (Q a))).trans_le (hCard a).le)
        · intro a mu hm
          exact ⟨mem_translateSpan_of_exponent_sum (Q a) (s (Q a)).lift (j.constantTerm (Q a) f)
            (S (Q a)) (parts (Q a)) (k (Q a)) (hsum (Q a) (hCard a))
            (fun z hz => (hParts (Q a) z hz).1) mu hm, (hParts (Q a) mu hm).1⟩
      obtain ⟨a, mu, hm, hMuNZ, hPos, hRootSpan⟩ := hAsc P hEq lam hLam hNZ
      let β : relativeRoots fam.i := ⟨a.val, (R.property a.property).1.1⟩
      have hmax := hMax ⟨Q a, mu⟩ ((hMem (Q a) mu).mpr ⟨hm, hCard a, hMuNZ⟩)
      have hLeft (b : relativeRoots fam.i) (hb : b.val ∈ R.val) :
          pair fam.T (fam.realExponent P lam) ((1 : ℝ) ⊗ₜ[ℤ] fam.coroots.coroot b) ≤ 0 := by
        rcases hb with hb | hb
        · rw [show b = α from Subtype.ext hb]
          exact hαNeg.le
        · exact (fam.pair_realExponent_coroot_eq_zero P lam b hb).le
      have hRight (b : relativeRoots fam.i) (hb : b.val ∈ R.val) :
          0 ≤ pair fam.T (fam.realExponent (Q a) mu) ((1 : ℝ) ⊗ₜ[ℤ] fam.coroots.coroot b) := by
        rw [← show insert a.val (Q a).val = R.val from fam.insert_removeSimpleRoot a.property] at hb
        rcases hb with hb | hb
        · rw [show b = β from Subtype.ext hb]
          exact hPos
        · exact (fam.pair_realExponent_coroot_eq_zero (Q a) mu b hb).ge
      have hgt := fam.pair_generic_neg_of_antidominant R.val R.property hRootSpan
        (fun b hb => by rw [map_sub, LinearMap.sub_apply]; linarith [hLeft b hb, hRight b hb]) α
        (by rw [map_sub, LinearMap.sub_apply]; linarith [hRight α (mem_insert _ _)])
      rw [map_sub, LinearMap.sub_apply] at hgt
      change score ⟨Q a, mu⟩ ≤ score ⟨P, lam⟩ at hmax
      simp only [score] at hmax
      linarith
  have hU := fam.isUnipotentRadical fam.top
  let u := fam.iU fam.top ≫ fam.p fam.top
  let : IsClosedImmersion u.hom.hom.left := fam.closedU fam.top
  let : IsAffine (fam.U fam.top).X.left := fam.affineU fam.top
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range u)) :=
    compactSpace_rationalQuotient_range_unipotent F u hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
  have hTop : coverSubgroupConstantTerm u (j.representedRadicalLift fam.top) f = f := by
    apply coverSubgroupConstantTerm_eq_self
    intro x e
    have hx : x = 1 := by
      obtain ⟨y, hm⟩ := x
      apply Subtype.ext
      change y = 1
      rw [show SubgroupFunctor.range u = standardUnipotent fam.i fam.ν Δ from fam.range_radical_eq_standardUnipotent fam.top,
        standardUnipotent_simple_eq_bot] at hm
      exact Subgroup.mem_bot.mp hm
    rw [hx, map_one, one_mul]
  exact hTop.symm.trans ((j.coverSubgroupConstantTerm_representedRadicalLift fam.top f).trans (hAll _ _ rfl))

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
