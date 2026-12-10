import Langlands.Covering.CentralCoverNegativeMaximalConstantTerms
import Langlands.Covering.CentralCoverParabolicSplitSpan
import Langlands.Covering.CentralCoverNestedSplitFilter
import Langlands.Covering.CentralCoverCuspidalConstantTermSupport

/-! Ascent among the exponents of actual maximal relative constant terms. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set TensorProduct Polynomial Multiplicative
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupPoints InfiniteAdelicGroupPoints StandardParabolicFamily WeightedSiegel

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
  (R : StandardIndex F G fam.i fam.ν)
  (s : ∀ Q : StandardIndex F G fam.i fam.ν, CoverPositiveSplitSection fam π Q) (f : E → ℂ)

local notation "A" => AdelicGroupPoints F G
local notation "B₀" => (Subtype.mk ∅ (empty_subset (simpleRelativeRoots fam.i fam.ν)) :
  StandardIndex F G fam.i fam.ν)
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ (Standard.parabolicHom fam.i fam.ν ∅))
local notation "Qα" => fun α : R.val => fam.removeSimpleRoot R (Subtype.val α)
local notation "Param[" α "]" => ComplexCharacterParameter F (fam.P (Qα α))
local notation "spanOf[" Q "]" => Submodule.span ℂ (Set.range fun a => fun x => j.constantTerm Q f
  (CoverPositiveSplitSection.lift (s Q) a * x))

private def missingRoot (α : R.val) : relativeRoots fam.i := ⟨α.val, (R.property α.property).1.1⟩

local notation "root[" α "]" => missingRoot R α

/-- A nonzero component of a maximal constant term forces a component with
the same real restriction to the larger split component and nonnegative
pairing with its complementary coroot, provided all smaller terms vanish. -/
def CoverMaximalConstantTermAscentStatement : Prop :=
  have := hπ
  have := hσ
  have := ‹IsTopologicalGroup E›
  0 < N → ∀ {K : Subgroup A}, IsIwasawaCompact (fam.p B₀) K →
  ∀ (Ki : Subgroup (InfiniteAdelicGroupPoints F G)), CompactIwasawa.IsMaximalCompact Ki →
  IsCoverAutomorphicFunctionOn hG hcalc π σ.range Ki rho f →
  (∀ (α : R.val) P, P < Qα α → j.constantTerm P f = 0) →
  ∀ (S : ∀ α : R.val, Finset Param[α]) (parts : ∀ α : R.val, Param[α] → E → ℂ)
    (k : ∀ α : R.val, Param[α] → ℕ),
  (∀ α, j.constantTerm (Qα α) f = ∑ mu ∈ S α, parts α mu) →
  (∀ α mu, mu ∈ S α → parts α mu ∈ spanOf[Qα α] ∧
    HasCoverSplitExponentOfDegree (s (Qα α)).lift mu (k α mu) (parts α mu)) →
  ∀ (α₀ : R.val) (nu : Param[α₀]), nu ∈ S α₀ → parts α₀ nu ≠ 0 →
    ∃ (α : R.val) (mu : Param[α]), mu ∈ S α ∧ parts α mu ≠ 0 ∧
      0 ≤ pair fam.T (fam.realExponent (Qα α) mu) ((1 : ℝ) ⊗ₜ[ℤ] fam.coroots.coroot root[α]) ∧
      fam.realExponent (Qα α₀) nu - fam.realExponent (Qα α) mu ∈ fam.rootSpanReal R.val

set_option maxHeartbeats 4400000 in
theorem coverMaximalConstantTermAscent : j.CoverMaximalConstantTermAscentStatement hπ hσ hG hcalc rho
    R s f := by
  intro hN K hK Ki hKi hf hlow S parts k hsum hParts α₀ nu hnu hNonzero
  let Q : R.val → StandardIndex F G fam.i fam.ν := Qα
  let hQR (α : R.val) : Q α ≤ R := (fam.removeSimpleRoot_lt R α.property).le
  have hRf := (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).subset R.property
  let : Fintype R.val := hRf.fintype
  have hfΛ : IsLeftInvariantUnder Λ f := by
    rintro _ ⟨a, rfl⟩ x
    exact hf.1 _ ⟨_, rfl⟩ x
  obtain ⟨a, p, hgNonzero, hFilter⟩ := j.coverNestedSplitFilter hπ hσ (s R) Q hQR (fun α => s (Q α))
    S parts k α₀ nu f hf.2.1.1 hfΛ hsum (fun α mu hm => (hParts α mu hm).2) hnu hNonzero
  by_contra hNo
  let T := leftTranslationEnd ((s R).lift a)
  let g := aeval T p (j.constantTerm R f)
  let kept (α : R.val) := (S α).filter (SameRealRestriction (hQR α₀) (hQR α) nu)
  let gparts (α : R.val) (mu : Param[α]) := aeval T p (parts α mu)
  have hgSpan : g ∈ spanOf[R] := aeval_mem_splitTranslateSpan (s R).lift (j.constantTerm R f)
    (mem_splitTranslateSpan_self (s R).lift (j.constantTerm R f)) a p
  have hgAuto := j.coverParabolicSplitSpan hπ hσ R rho hN hG hcalc Ki (s R) f g hf hgSpan
  have hgCoset : IsCoverAutomorphicFunctionOn hG hcalc π (j.coverCosetSubgroup R) Ki rho g :=
    ⟨fun x hx => hgAuto.1 x (j.coverCosetSubgroup_le_parabolicCoverSubgroup R hx), hgAuto.2⟩
  have hgRat (q : rationalSubgroup F G) (hq : q.val ∈ rationalImage F (fam.p R)) (x : E) :
      g (σ q * x) = g x := hgAuto.1 _ (j.rational_mem_parabolicCoverSubgroup R q hq) x
  have hSpan (α : R.val) (mu : Param[α]) (hm : mu ∈ S α) : gparts α mu ∈ spanOf[Q α] := by
    have hshift := (s (Q α)).lift_nestedLog hπ (s R) (hQR α) a
    change aeval (leftTranslationEnd ((s R).lift a)) p (parts α mu) ∈ spanOf[Q α]
    rw [← hshift]
    exact aeval_mem_splitTranslateSpan (s (Q α)).lift (j.constantTerm (Q α) f) (hParts α mu hm).1 _ p
  have hBlock (α : R.val) (mu : Param[α]) (hm : mu ∈ kept α) :
      IsCoverAutomorphicFunctionOn hG hcalc π (j.coverCosetSubgroup (Q α)) Ki rho (gparts α mu) ∧
      j.IsCuspidalAlong (Q α) (gparts α mu) ∧
      HasCoverSplitExponent (s (Q α)).lift mu (gparts α mu) := by
    have hmem := (Finset.mem_filter.mp hm).1
    have hSp := hSpan α mu hmem
    have hA := j.coverParabolicSplitSpan hπ hσ (Q α) rho hN hG hcalc Ki (s (Q α)) f (gparts α mu) hf hSp
    exact ⟨⟨fun x hx => hA.1 x (j.coverCosetSubgroup_le_parabolicCoverSubgroup (Q α) hx), hA.2⟩,
      coverSplitSpan_isCuspidalAlong fam (Q α) hπ hσ j (s (Q α)).lift (s (Q α)).lift_mem
        hf.2.1.1 hf.1 (hlow α) hSp,
      ⟨k α mu, (hFilter α).2 mu hmem⟩⟩
  have hNeg (α : R.val) (mu : Param[α]) (hm : mu ∈ kept α) (hgNonzero : gparts α mu ≠ 0) :
      pair fam.T (fam.realExponent (Q α) mu) ((1 : ℝ) ⊗ₜ[ℤ] fam.coroots.coroot root[α]) < 0 := by
    apply lt_of_not_ge
    intro hge
    have hne : parts α mu ≠ 0 := by
      intro hz
      exact hgNonzero (by simp [gparts, hz])
    obtain ⟨hmS, hmRestr⟩ := Finset.mem_filter.mp hm
    exact hNo ⟨α, mu, hmS, hne, hge,
      fam.realExponent_sub_mem_rootSpanReal (hQR α₀) (hQR α) nu mu hmRestr⟩
  have hz := j.coverNegativeMaximalConstantTerms hπ hσ hG hcalc rho R s g hN hK Ki hKi hgCoset hgRat kept
    gparts (fun α => (hFilter α).1) hBlock hNeg α₀
  exact hgNonzero hz

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
