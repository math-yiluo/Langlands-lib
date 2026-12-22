import Langlands.Endoscopy.Tempered.CriticalSumStatement
import Langlands.Endoscopy.Tempered.PureLocalizationProof
import Langlands.Endoscopy.Tempered.MokSignsProof
import Langlands.Endoscopy.Tempered.ArthurSummedProof
import Langlands.Endoscopy.Tempered.MokSummedProof

/-! # Restricting the critical comparisons to the ordered pure products -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Simultaneous MokComponents

universe j x c g v f h s a w y k r d b e u t u' t' m n l p i o z

namespace WeakGlobalization.Signs
variable {ι : Type j} [Fintype ι] {B : Signs ι} {A : B.Presentation.{j,x}} {cse : Regime}
    [Fintype (X A cse)] {N : Lifts.{x,c} (X A cse)} {F : Type f}
    {D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N F} {C : ComponentTerms.{u,t}}

/-- The common final step: a bijection compatible with every lift and with the
summation range localizes `D.comparison` by `pureLocalization`, and `SummedOn`
gives the sum. -/
private theorem apply_pure (hD : D.Inputs) {T : Finset C.S} (hc : C.Generic)
    (hs : C.SummedOn.{u,t,x,f,h,s,y,k,max a r,max x f h s y k a r d w b e} T)
    {ρ : B.raw → C.S} (hp : PureAt A cse D C ρ) (α : A.S ≃ C.S)
    (hα : ∀ a, α (A.project a) = ρ a) (hr : ∀ p, InSum A cse p ↔ α p ∈ T) :
    D.comparison.Summed := by
  obtain ⟨index, test, hi, ht⟩ := hp
  have eq : index = fun i => α i.val := by
    funext i
    obtain ⟨a, ha⟩ := A.onto i.val
    exact (hi i a ha).trans ((hα a).symm.trans (congrArg α ha))
  rw [eq] at ht
  obtain ⟨L, _, _⟩ := pureLocalization A cse D hD C T α hr test ht
  exact hs.2.2 D.comparison hc L

/-- In the exceptional regimes every component lies in the summation range. -/
private theorem full_range (hcase : cse = .symplecticDouble ∨ cse = .orthogonalTriple)
    (α : A.S ≃ C.S) (p : A.S) : InSum A cse p ↔ α p ∈ Finset.univ := by
  rcases hcase with rfl | rfl <;> simp [InSum]

/-- Arthur's pairs: the determinant homomorphism induces a bijection on the
presented component group, and the determinant criterion identifies the ranges. -/
private theorem arthur_case (hD : D.Inputs) {T : Finset C.S} (hc : C.Generic)
    (hs : C.SummedOn.{u,t,x,f,h,s,y,k,max a r,max x f h s y k a r d w b e} T)
    (hcase : (cse = .regular ∧ T = C.ell) ∨
      ((cse = .symplecticDouble ∨ cse = .orthogonalTriple) ∧ T = Finset.univ))
    (ht : ArthurTerms A cse D C) : D.comparison.Summed := by
  obtain ⟨ρ, hρ, hk, hell, hp⟩ := ht
  have eq (a b : B.raw) : ρ a = ρ b ↔ A.project a = A.project b := by
    rw [← sub_eq_zero, ← map_sub, hk, ← A.zero, map_sub, sub_eq_zero]
  obtain ⟨σ, hσ⟩ := A.onto.hasRightInverse
  let f : A.S → C.S := fun p => (ρ (σ p)).toMul
  have hf (a : B.raw) : f (A.project a) = (ρ a).toMul := by
    exact congrArg Additive.toMul ((eq _ _).mpr (hσ _))
  have bij : Function.Bijective f := by
    constructor
    · intro p q h
      have he := (eq (σ p) (σ q)).mp (Additive.toMul.injective h)
      rwa [hσ p, hσ q] at he
    · intro y
      obtain ⟨a, ha⟩ := hρ (Additive.ofMul y)
      exact ⟨A.project a, (hf a).trans (congrArg Additive.toMul ha)⟩
  let α := Equiv.ofBijective f bij
  apply apply_pure hD hc hs hp α hf
  rcases hcase with ⟨hcse, rfl⟩ | ⟨hcse, rfl⟩
  · intro p
    rw [hcse]
    constructor
    · rintro ⟨a, rfl, ha⟩
      change f (A.project a) ∈ C.ell
      rw [hf, hell hcse]
      exact ha
    · intro h
      obtain ⟨a, rfl⟩ := A.onto p
      exact ⟨a, rfl, (hell hcse a).mp ((hf a) ▸ (show f (A.project a) ∈ C.ell from h))⟩
  · exact full_range (C := C) hcse α

/-- Mok's regular pairs: `mokSigns` with the localization of the pair, and the
image of the elliptic set under that localization. -/
private theorem mok_regular (hD : D.Inputs) (hcase : cse = .regular) (hc : C.Generic)
    (hs : C.SummedOn.{u,t,x,f,h,s,y,k,max a r,max x f h s y k a r d w b e} C.ell)
    {q n : ℕ} {loc : Case1 q n ≃* C.S}
    (hell : C.ell = (ell1 q n).map loc.toEquiv.toEmbedding)
    (ht : MokRegular A cse D q n C loc) : D.comparison.Summed := by
  obtain ⟨tag, ⟨hl, hp⟩, hd⟩ := ht
  obtain ⟨α, hα, hr⟩ := (mokSigns A).2 q n tag hl hd
  apply apply_pure hD hc hs hp (α.trans loc.toEquiv) (fun a => congrArg loc (hα.2 a))
  intro p
  rw [hcase, hr, hell]
  exact (Finset.mem_map' loc.toEquiv.toEmbedding).symm

/-- Mok's exceptional pairs: the quotient identification of `mokSigns` on the
whole component group. -/
private theorem mok_full (hD : D.Inputs)
    (hcase : cse = .symplecticDouble ∨ cse = .orthogonalTriple) (hc : C.Generic)
    (hs : C.SummedOn.{u,t,x,f,h,s,y,k,max a r,max x f h s y k a r d w b e} Finset.univ)
    {κ : Type} {odd : κ → Bool} {loc : Components odd ≃* C.S}
    (ht : ∃ tag, MokTerms A cse D odd C loc tag) : D.comparison.Summed := by
  obtain ⟨tag, hl, hp⟩ := ht
  obtain ⟨α, hα⟩ := (mokSigns A).1 odd tag hl
  exact apply_pure hD hc hs hp (α.trans loc.toEquiv) (fun a => congrArg loc (hα.2 a))
    (full_range (C := C) hcase _)

end WeakGlobalization.Signs

open WeakGlobalization.Signs in
/-- The summed comparison on simultaneous families from the global pairs of
Arthur and Mok in all regular, doubled and exceptional branches. -/
theorem criticalSum :
    CriticalSumStatement.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,u',t',m,n,l,p,i,o,z} := by
  intro ι _ B A cse _ N F D hD h
  have haSum := arthurSummed.{u,t,u',t',m,n,l,p,i,o,z,x,f,h,s,y,k,max a r,max x f h s y k a r d w b e}
  have hmSum := mokSummed.{u,t,m,n,l,p,i,o,z,x,f,h,s,y,k,max a r,max x f h s y k a r d w b e}
  rcases h with ha | hm
  · rcases ha with ⟨hr, ⟨P, ht⟩ | ⟨P, ht⟩⟩ | ⟨he, P, hc, ht⟩
    · exact arthur_case hD P.generic (haSum.1 P) (.inl ⟨hr, rfl⟩) ht
    · exact arthur_case hD P.generic (haSum.2.1 P).1 (.inl ⟨hr, rfl⟩) ht
    · exact arthur_case hD hc (haSum.2.2 P) (.inr ⟨he, rfl⟩) ht
  · rcases hm with ⟨hr, ⟨q, n, P, ht⟩ | ⟨P, ht⟩⟩ | ⟨he, n, hn, P, ht⟩ | ⟨he, n, hn, P, ht⟩
    · exact mok_regular hD hr P.generic (hmSum.1 P).1 P.ell_eq ht
    · exact mok_regular hD hr P.generic (hmSum.2.1 P).1 P.ell_eq ht
    · exact mok_full hD (.inl he) P.generic (hmSum.2.2.1 n hn P).2.1 ht
    · exact mok_full hD (.inr he) P.generic (hmSum.2.2.2 n hn P).2.1 ht

end Langlands.Endoscopy.Tempered
