import Langlands.Stabilization.Geometric.AdmissibleCoefficientRange
import Langlands.Stabilization.Geometric.CoefficientRecursionProof
import Langlands.Stabilization.Geometric.Descent.Induction
import Langlands.Stabilization.Geometric.EllipticUnipotentReductionProof

/-! # Descent on the products in the elliptic expansion -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r v₁ w₁ r₁

namespace Langlands.Stabilization.Geometric

open Descent GlobalCentralTorus GlobalCentralTorus.UnramifiedProduct

namespace GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type u} [Field F] [NumberField F] {G H : GlobalKGroup F}
    {q : GlobalCentralExtension G H} {ζ : q.globalKernel.Character} [DecidableEq (Place F)]
    {V S : Finset (Place F)} {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)
    {Q : GlobalCentre G} {hT : Q.TranslationInvariant q.globalKernel V TV.space}
    (J : DV.CentralJordan Q hT)

/-- Restriction of elliptic and central classes and preservation of the stable kernel
when adjoining the unramified test. Centrality at `S` is tested in the quotient by
the central torus. At `V` the central part must have a bounded rational lift. -/
structure JordanRestriction (u : P.tests) : Prop where
  projects : ∀ e k, I.product e k ∈ DS.Γell → e ∈ DV.Γell
  central : ∀ e k, I.product e k ∈ C.ΓEell → DS.admissibleΓ (I.product e k) →
    CentralΓ q DS (I.product e k) → J.IsCentral e
  centralE : ∀ d l, I.productE d l ∈ C.ΔEell → DS.admissibleΔE (I.productE d l) →
    CentralΔE q DS (I.productE d l) → J.IsCentralE d
  null_tensor : ∀ f ∈ DV.stablyNull, P.tensor f u ∈ DS.stablyNull

variable {I C J} {u : P.tests}

private theorem unrestricted {ι : Type*} (s : Set ι) (a r : ι → ℂ)
    (ha : ∀ i, a i ≠ 0 → i ∈ s) : (∑ᶠ i ∈ s, a i * r i) = ∑ᶠ i, a i * r i := by
  rw [finsum_mem_def]
  refine finsum_congr fun i => ?_
  by_cases hi : i ∈ s
  · exact Set.indicator_of_mem hi _
  · rw [Set.indicator_of_notMem hi, show a i = 0 from not_ne_iff.mp (mt (ha i) hi), zero_mul]

private theorem ordinary_row (R : I.JordanRestriction C J u) (hC : C.EllipticInputs) (e : DV.Γ) :
    DV.Γell.indicator (I.aEllS C u) e =
      ∑ᶠ k, C.aEll (I.product e k) * P.unramifiedOrbital u k := by
  by_cases he : e ∈ DV.Γell
  · rw [Set.indicator_of_mem he, aEllS]
    exact unrestricted _ (fun k => C.aEll (I.product e k)) _ fun k hk =>
      ⟨e, I.product e k, by simp [I.pair_eq], (hC.1 _ hk).1⟩
  rw [Set.indicator_of_notMem he]
  have hz (k) : C.aEll (I.product e k) = 0 := by
    by_contra hk
    exact he (R.projects e k (hC.1 _ hk).1)
  simp [hz]

private theorem extended_row (I : P.Indexed) (hC : C.EllipticInputs) (e : DV.Γ) :
    I.aEndEllS C u e = ∑ᶠ k, C.aEndEll (I.product e k) * P.unramifiedOrbital u k := by
  exact unrestricted _ (fun k => C.aEndEll (I.product e k)) _ fun k hk =>
    ⟨e, ((coefficientRecursion C).2.2.2.2.2.2 hC).2 _ hk⟩

private theorem stable_row (I : P.Indexed) (hC : C.EllipticInputs)
    (h : G.toMultipleGroup.IsQuasiSplit) (d : DV.ΔE) :
    I.bEllS C h u d = ∑ᶠ l, C.bEll h (I.productE d l) * I.stableUnramifiedOrbital u l := by
  exact unrestricted _ (fun l => C.bEll h (I.productE d l)) _ fun l hl =>
    ⟨d, ((coefficientRecursion C).2.2.2.2.2.2 hC).1 (I.productE d l) hl⟩

namespace JordanRestriction

/-- The ordinary and endoscopic summation ranges may differ. Off the central classes,
Proposition 2.1(a) at `S` identifies the two zero-extended summands at every `k`. -/
theorem invariant_noncentral (R : I.JordanRestriction C J u) (hC : C.EllipticInputs)
    (hp : C.AdmissibleParts) (hn : NoncentralComparison q C) (e : DV.Γ) (he : ¬ J.IsCentral e) :
    I.aEndEllS C u e = DV.Γell.indicator (I.aEllS C u) e := by
  rw [extended_row I hC e, ordinary_row R hC e]
  refine finsum_congr fun k => congrArg (· * P.unramifiedOrbital u k) ?_
  let x := I.product e k
  change C.aEndEll x = C.aEll x
  by_cases hx : x ∈ C.ΓEell
  · rcases hp x.1 with ha | hz
    · exact hn.1 x hx (ha.1 x.2) fun hc => he (R.central e k hx (ha.1 x.2) hc)
    rw [CoefficientFamilies.aEndEll, (C.zero_part hz).1, CoefficientFamilies.aEll, hz.1]
  have h₁ : C.aEndEll x = 0 := by
    by_contra h
    exact hx (((coefficientRecursion C).2.2.2.2.2.2 hC).2 x h)
  have h₂ : C.aEll x = 0 := by
    by_contra h
    exact hx ((coefficientRecursion C).2.2.2.2.2.1 (hC.1 x h).1)
  exact h₁.trans h₂.symm

/-- A stable product with nonzero unramified evaluation has stable first factor. -/
theorem stable_of_product (R : I.JordanRestriction C J u) {d : DV.ΔE} {l : I.Stable}
    (hl : I.stableUnramifiedOrbital u l ≠ 0) (hs : I.productE d l ∈ DS.Δ) : d ∈ DV.Δ := by
  intro f hf
  have hz := LinearMap.mem_ker.mp (hs (R.null_tensor f hf))
  rw [I.productE_apply] at hz
  exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp hz).resolve_right hl)

/-- Proposition 2.1(b) at `S` suffices on the unstable complement at `V`. -/
theorem stable_noncentral (R : I.JordanRestriction C J u) (hC : C.EllipticInputs)
    (hp : C.AdmissibleParts) (hn : NoncentralComparison q C) (h : G.toMultipleGroup.IsQuasiSplit)
    (d : DV.ΔE) (hd : d ∉ DV.Δ) (hc : ¬ J.IsCentralE d) : I.bEllS C h u d = 0 := by
  rw [stable_row I hC h d]
  have hz (l : I.Stable) : C.bEll h (I.productE d l) * I.stableUnramifiedOrbital u l = 0 := by
    by_contra hz
    have hb := left_ne_zero_of_mul hz
    have hl := right_ne_zero_of_mul hz
    have hd' := ((coefficientRecursion C).2.2.2.2.2.2 hC).1 (I.productE d l) hb
    rcases hp (I.productE d l).1 with ha | hzero
    · have hadm := ha.2 (I.productE d l).2
      exact hb (hn.2 h _ hd' hadm (fun hcen => hc (R.centralE d l hd' hadm hcen))
        fun hs => hd (R.stable_of_product hl hs.2))
    apply hb
    rw [CoefficientFamilies.bEll, (C.zero_part hzero).2, Finsupp.zero_apply]
  simp only [hz, finsum_zero]

end JordanRestriction

/-- Both weighted summands have finite support in the unramified index. This
allows subtraction inside the `finsum` even when the unramified set is infinite. -/
def FiniteEllipticRows (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)
    (u : P.tests) (e : DV.Γ) : Prop :=
  (Function.support fun k => C.aEndEll (I.product e k) * P.unramifiedOrbital u k).Finite ∧
  (Function.support fun k => C.aEll (I.product e k) * P.unramifiedOrbital u k).Finite

variable (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV)

/-- Sufficient product hypotheses for the central part of III, Lemma 2.1(a).
The descent identity compares differences before summation, only where the
unramified orbital integral contributes. -/
structure CentralProductDescent (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)
    (J : DV.CentralJordan Q hT) (u : P.tests) : Prop where
  unipotent : ∀ α ∈ CV.ΓEunip, ∀ k, I.product α k ∈ C.ΓEell → I.product α k ∈ DS.Γunip
  finite : ∀ α ∈ CV.ΓEunip, I.FiniteEllipticRows C u α
  finite_translate : ∀ z, ∀ α ∈ CV.ΓEunip, I.FiniteEllipticRows C u (J.translate z α)
  transport : ∀ z, ∀ α ∈ CV.ΓEunip, ∃ σ : Equiv.Perm (q.globalKernel.unramifiedClasses V S),
    ∀ k, P.unramifiedOrbital u (σ k) = P.unramifiedOrbital u k ∧
      (P.unramifiedOrbital u k ≠ 0 →
        C.aEndEll (I.product (J.translate z α) (σ k)) - C.aEll (I.product (J.translate z α) (σ k)) =
          C.aEndEll (I.product α k) - C.aEll (I.product α k))

/-- The product descent used for III, Lemma 2.1(b) must cover translates
outside the stable subset of the extended basis. -/
structure CentralProductDescentE (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)
    (J : DV.CentralJordan Q hT) (h : G.toMultipleGroup.IsQuasiSplit) (u : P.tests) : Prop where
  unipotent : ∀ β ∈ CV.ΔEunip, ∀ l, I.productE β l ∈ C.ΔEell → I.productE β l ∈ DS.ΔEunip
  transport : ∀ z, ∀ β ∈ CV.ΔEunip, J.translateE z β ∉ DV.Δ → ∃ σ : Equiv.Perm I.Stable,
    ∀ l, I.stableUnramifiedOrbital u (σ l) = I.stableUnramifiedOrbital u l ∧
      (I.stableUnramifiedOrbital u l ≠ 0 →
        C.bEll h (I.productE (J.translateE z β) (σ l)) = C.bEll h (I.productE β l))

variable {CV}

namespace JordanRestriction

private theorem difference_row (R : I.JordanRestriction C J u) (hC : C.EllipticInputs)
    (e : DV.Γ) (hf : I.FiniteEllipticRows C u e) :
    I.aEndEllS C u e - DV.Γell.indicator (I.aEllS C u) e =
      ∑ᶠ k, (C.aEndEll (I.product e k) - C.aEll (I.product e k)) * P.unramifiedOrbital u k := by
  rw [extended_row I hC e, ordinary_row R hC e, ← finsum_sub_distrib hf.1 hf.2]
  exact finsum_congr fun k => (sub_mul _ _ _).symm

/-- The invariant central difference after summation over the unramified indices. -/
theorem invariant_central (R : I.JordanRestriction C J u) (hC : C.EllipticInputs)
    (D : I.CentralProductDescent CV C J u) (z : Q.BoundedQuotient q.globalKernel V)
    (α : DV.Γ) (hα : α ∈ CV.ΓEunip) :
    I.aEndEllS C u (J.translate z α) - DV.Γell.indicator (I.aEllS C u) (J.translate z α) =
      I.aEndUnipS C u α - DV.Γell.indicator (I.aUnipS C u) α := by
  have h₁ : I.aEndUnipS C u α = I.aEndEllS C u α := by
    rw [extended_row I hC α]
    refine unrestricted _ (fun k => C.aEndEll (I.product α k)) _ fun k hk => ?_
    have he := ((coefficientRecursion C).2.2.2.2.2.2 hC).2 _ hk
    exact ⟨α, he, D.unipotent α hα k he⟩
  have h₂ : DV.Γell.indicator (I.aUnipS C u) α = DV.Γell.indicator (I.aEllS C u) α := by
    by_cases ha : α ∈ DV.Γell
    · rw [Set.indicator_of_mem ha, ordinary_row R hC α]
      refine unrestricted _ (fun k => C.aEll (I.product α k)) _ fun k hk => ?_
      have he := (hC.1 _ hk).1
      exact ⟨α, I.product α k, by simp [I.pair_eq], he,
        D.unipotent α hα k ((coefficientRecursion C).2.2.2.2.2.1 he)⟩
    rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
  obtain ⟨σ, hσ⟩ := D.transport z α hα
  rw [h₁, h₂, R.difference_row hC _ (D.finite_translate z α hα),
    R.difference_row hC _ (D.finite α hα), ← finsum_comp_equiv σ]
  refine finsum_congr fun k => ?_
  rw [(hσ k).1]
  by_cases hk : P.unramifiedOrbital u k = 0
  · simp only [hk, mul_zero]
  rw [(hσ k).2 hk]

/-- The central identity used on the unstable complement after summation. -/
theorem stable_central (hC : C.EllipticInputs) (h : G.toMultipleGroup.IsQuasiSplit)
    (D : I.CentralProductDescentE CV C J h u) (z : Q.BoundedQuotient q.globalKernel V)
    (β : DV.ΔE) (hβ : β ∈ CV.ΔEunip) (hd : J.translateE z β ∉ DV.Δ) :
    I.bEllS C h u (J.translateE z β) = I.bUnipS C h u β := by
  have h₁ : I.bUnipS C h u β = I.bEllS C h u β := by
    rw [stable_row I hC h β]
    refine unrestricted _ (fun l => C.bEll h (I.productE β l)) _ fun l hl => ?_
    have he := ((coefficientRecursion C).2.2.2.2.2.2 hC).1 (I.productE β l) hl
    exact ⟨β, he, D.unipotent β hβ l he⟩
  obtain ⟨σ, hσ⟩ := D.transport z β hβ hd
  rw [h₁, stable_row I hC h, stable_row I hC h, ← finsum_comp_equiv σ]
  refine finsum_congr fun l => ?_
  rw [(hσ l).1]
  by_cases hl : I.stableUnramifiedOrbital u l = 0
  · simp only [hl, mul_zero]
  rw [(hσ l).2 hl]

/-- III, Lemma 2.1(a), from the noncentral comparison at `S` and central
descent on products. All remaining finiteness assumptions refer to the
test and its translates at `V`. -/
theorem endoscopic_reduction (R : I.JordanRestriction C J u) (hC : C.EllipticInputs)
    (hp : C.AdmissibleParts) (hn : NoncentralComparison q C)
    (D : I.CentralProductDescent CV C J u) (f : TV.space)
    (hΓ : ∀ z, ∀ α ∈ DV.Γunip, J.translate z α ∈ CV.ΓEell ↔ α ∈ CV.ΓEell)
    (hfinE : (CV.ΓEell ∩ Function.support fun e => I.aEndEllS C u e * DV.invariant e f).Finite)
    (hfin : (DV.Γell ∩ Function.support fun e => I.aEllS C u e * DV.invariant e f).Finite)
    (hfinE' : ∀ z, (CV.ΓEunip ∩ Function.support fun α =>
      I.aEndUnipS C u α * DV.invariant α (Q.classTranslate TV hT z f)).Finite)
    (hfin' : ∀ z, (DV.ΓellUnip ∩ Function.support fun α =>
      I.aUnipS C u α * DV.invariant α (Q.classTranslate TV hT z f)).Finite) :
    I.endoscopicEllipticForm C CV u f - I.ellipticForm C u f =
      ∑ᶠ z : Q.BoundedQuotient q.globalKernel V, (I.translateEndoscopicUnipotentForm C Q hT CV u z f -
        I.translateUnipotentForm C Q hT u z f) :=
  endoscopicEllipticReduction I C CV Q hT J u f hΓ
    (fun e _ he => R.invariant_noncentral hC hp hn e he)
    (R.invariant_central hC D) hfinE hfin hfinE' hfin'

/-- III, Lemma 2.1(b), from the same noncentral comparison and the stable
coefficient identity on products indexed by the unstable complement at `V`. -/
theorem stable_reduction (R : I.JordanRestriction C J u) (hC : C.EllipticInputs)
    (hp : C.AdmissibleParts) (hn : NoncentralComparison q C) (h : G.toMultipleGroup.IsQuasiSplit)
    (D : I.CentralProductDescentE CV C J h u) (f : TV.space) (hf : f ∈ DV.stablyNull)
    (hΔ : ∀ z, ∀ β ∈ DV.ΔEunip, J.translateE z β ∈ CV.ΔEell ↔ β ∈ CV.ΔEell)
    (hfin : (CV.ΔEell ∩ Function.support fun d => I.bEllS C h u d * DV.endoscopic d f).Finite) :
    I.stableEllipticForm C CV h u f =
      ∑ᶠ z : Q.BoundedQuotient q.globalKernel V, I.translateStableUnipotentForm C Q hT CV h u z f :=
  stableEllipticReduction I C CV Q hT J h u f hf hΔ
    (fun d _ hd hc => R.stable_noncentral hC hp hn h d hd hc)
    (stable_central hC h D) hfin

end JordanRestriction

end GlobalCentralTorus.UnramifiedProduct.Indexed

end Langlands.Stabilization.Geometric
