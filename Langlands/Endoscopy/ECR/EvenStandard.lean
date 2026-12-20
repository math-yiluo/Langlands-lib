import Langlands.Endoscopy.ECR.EvenRestriction
import Langlands.Endoscopy.ECR.MVWQuotient

/-! # The even predecessor as a standard quotient -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open CoTempered Packet Finsupp Multiset SmoothRep Langlands.Endoscopy.Classification
open scoped Classical
universe g₀ v₀ g v
variable {U W : Type*} {S : DerivativeSystem W} {j : S.Rep ↪ U}
    {F C : Module.End ℕ (U →₀ ℕ)} {k : ℕ} {p : U}

/-- Both the first derivative at multiplicity two and its subsequent
induction by the shorter segments have multiplicity one. -/
theorem PreviousDerivative.even_single (D : PreviousDerivative F p k) (hk : Even k)
    (hz : (F ^ k) (Finsupp.single p 1) = 0) (hc : CuspidalDerivative F C) :
    ∃ q z, F (Finsupp.single D.r 1) = Finsupp.single q 1 ∧
      (D.B ^ D.l) (Finsupp.single q 1) = Finsupp.single z 1 ∧
      (F ^ (k-1)) (Finsupp.single p 1) = Finsupp.single z (k-1).factorial := by
  obtain ⟨q,hq,h⟩ := D.even hk hz hc
  obtain ⟨z,hz',hb⟩ := D.single hz hc (by
    intro u
    rw [h,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _)
  have hn : D.n = 1 := by
    have := D.size
    obtain ⟨m,hm⟩ := hk
    rcases D.base with h' | ⟨h',_⟩ <;> omega
  rw [hn,pow_one,hq] at hb
  exact ⟨q,z,hq,hb,hz'⟩

/-- The negative induction at multiplicity two, the shorter segment
induction and the two signs of the standard induction at the final rank.
`transport` is preservation of inclusions and `reorder` exchanges nested
segments. `negative` is the exclusion of negative exponents for tempered
subrepresentations. -/
structure EvenStandard (S : DerivativeSystem W) (j : S.Rep ↪ U) {σ : S.Rep}
    (D : PreviousDerivative F (j σ) k) (r : S.Rep) (φ : Multiset (W × ℕ))
    (G : LocalGroup.{g}) (P : ∀ τ, S.param τ = φ → StandardModule.{g,v} G.X) where
  small : LocalGroup.{g₀}
  src : LocalGroup.Irr.{g₀,v₀} small ↪ U
  tgt : LocalGroup.Irr.{g,v} G ↪ U
  N₀ : SmoothRep.{0,g₀,v₀} ℂ small.X
  N : ∀ τ, S.param τ = φ → SmoothRep.{0,g,v} ℂ G.X
  induce : SmoothRep.{0,g₀,v₀} ℂ small.X → SmoothRep.{0,g,v} ℂ G.X
  sourceRank : ∀ u, F (single D.r 1) u ≠ 0 → ∃ q, src q = u
  targetRank : ∀ u, (F ^ (k-1)) (single (j σ) 1) u ≠ 0 → ∃ z, tgt z = u
  reciprocity : ∀ q, F (single D.r 1) = single (src q) 1 →
    ∃ i : (small.model q).representation.IntertwiningMap N₀.representation, i ≠ 0
  transport : ∀ {V V' : SmoothRep.{0,g₀,v₀} ℂ small.X} (i : V.representation.IntertwiningMap V'.representation),
    Function.Injective i →
    ∃ a : (induce V).representation.IntertwiningMap (induce V').representation, Function.Injective a
  realize : ∀ q z, (D.B ^ D.l) (single (src q) 1) = single (tgt z) 1 →
    Nonempty ((G.model z).representation.Equiv (induce (small.model q)).representation)
  reorder : ∀ τ h, (D.B ^ D.l) (single (j r) 1) = single (j τ) 1 →
    Nonempty ((induce N₀).representation.Equiv (N τ h).representation)
  θ : G.X ≃ₜ* G.X
  mvw : ∀ τ h, MVWExchange θ (N τ h) (P τ h)
  negative : ∀ τ h (z : LocalGroup.Irr.{g,v} G), G.Tempered z →
    ∀ i : (G.model z).representation.IntertwiningMap (N τ h).representation, i = 0

namespace EvenStandard
variable {σ r s : S.Rep} {D : PreviousDerivative F (j σ) k} {φ : Multiset (W × ℕ)}
    {G : LocalGroup.{g}} {P : ∀ τ, S.param τ = φ → StandardModule.{g,v} G.X}
    (E : EvenStandard S j D r φ G P)

/-- The integral divided derivative indexed by all irreducible classes. -/
def derivative : IrreducibleIsoClass.{0,g,v} ℂ G.X →₀ ℤ :=
  embDomain (Function.Embedding.subtype _) (DerivativeRank.integralCoeff F (k-1) j E.tgt σ)

/-- Transport the first derivative inclusion to the final negative induction. -/
theorem embedding (q : E.small.Irr) (z : G.Irr) (τ : S.Rep) (h : S.param τ = φ)
    (hq : F (single D.r 1) = single (E.src q) 1)
    (hb : (D.B ^ D.l) (single (E.src q) 1) = single (E.tgt z) 1)
    (ht : (D.B ^ D.l) (single (j r) 1) = single (j τ) 1) :
    ∃ i : (G.model z).representation.IntertwiningMap (E.N τ h).representation,
      Function.Injective i := by
  obtain ⟨i,hi⟩ := E.reciprocity q hq
  let _ : (E.small.model q).representation.IsIrreducible := q.val.exists_eq.choose_spec.choose
  obtain ⟨a,ha⟩ := E.transport i ((Representation.IsIrreducible.injective_or_eq_zero i).resolve_right hi)
  obtain ⟨e⟩ := E.realize q z hb
  obtain ⟨f⟩ := E.reorder τ h ht
  exact ⟨f.toIntertwiningMap.comp (a.comp e.toIntertwiningMap),
    f.injective.comp (ha.comp e.injective)⟩

/-- The divided derivative immediately below the vanishing power is a
non-tempered standard quotient with the indicated tempered tail. -/
theorem tail [DecidableEq W] {b : W} {d : ℕ} (hk : Even k) (hd : 2 ≤ d)
    (hc : CuspidalDerivative F C) (hp : S.Criterion) (hz : S.deriv b d σ = none)
    (hz' : (F ^ k) (single (j σ) 1) = 0) (R : EvenRestriction S j D s r b d)
    (hφ : φ = S.param σ - replicate k (b,d) +
      (if 2 < d then replicate (k-2) (b,d-2) else 0)) :
    ∃ τ, ∃ h : S.param τ = φ,
      (∀ c e, (c,e) ∈ S.param τ → S.gen τ c e = S.gen σ c e) ∧
      ∃ z : LocalGroup.Irr.{g,v} G, ¬G.Tempered z ∧ z.val = (P τ h).label ∧
        E.derivative = single z.val 1 ∧
        ∃ i : (G.model z).representation.IntertwiningMap (E.N τ h).representation,
          Function.Injective i := by
  obtain ⟨τ,ht,he,hg⟩ := R.tail hk hd hp hz
  have h := he.trans hφ.symm
  obtain ⟨q,z,hq,hb,hdv⟩ := D.even_single hk hz' hc
  obtain ⟨a,rfl⟩ := E.sourceRank q (by rw [hq]; simp)
  obtain ⟨w,rfl⟩ := E.targetRank z (by rw [hdv]; simp [Nat.factorial_ne_zero])
  obtain ⟨i,hi⟩ := E.embedding a w τ h hq hb ht
  have hn : i ≠ 0 := by
    let _ : (G.model w).representation.IsIrreducible := w.val.exists_eq.choose_spec.choose
    let _ : Nontrivial (G.model w) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G.X)
      (G.model w).representation.asModule
    obtain ⟨x,hx⟩ := exists_ne (0 : G.model w)
    exact fun h0 => hx (hi (by rw [h0]; rfl))
  refine ⟨τ,h,hg,w,fun hw => hn (E.negative τ h w hw i),((E.mvw τ h).head (z := w) i hn).2,
    ?_,i,hi⟩
  rw [derivative,(DerivativeRank.divided_single hdv).1,embDomain_single]
  rfl

end EvenStandard
end Langlands.Endoscopy.ECR
