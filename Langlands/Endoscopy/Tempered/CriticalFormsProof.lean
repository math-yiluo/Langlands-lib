import Langlands.Endoscopy.Tempered.CriticalFormsStatement
import Langlands.Endoscopy.Tempered.PureLocalizationProof

/-! # Critical determinant classes on the global test -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Simultaneous
open Langlands.Stabilization.StandardModel ParameterImage

universe j x c g v f h s a w y k r d b e U V

private theorem commonQuotient {I : Type j} [Fintype I] {B : Signs I}
    (A : B.Presentation.{j,x}) {T : Type} [Group T] (ρ : B.raw →+ Additive T)
    (onto : Function.Surjective ρ) (ker : ∀ a, ρ a = 0 ↔ A.project a = 0) :
    ∃ α : A.S ≃ T, ∀ a, α (A.project a) = (ρ a).toMul := by
  have fibers (a b : B.raw) : ρ a = ρ b ↔ A.project a = A.project b := by
    rw [← sub_eq_zero, ← map_sub, ker, map_sub, sub_eq_zero]
  obtain ⟨l, hl⟩ := A.onto.hasRightInverse
  let f : A.S → T := fun s => (ρ (l s)).toMul
  have hf (a : B.raw) : f (A.project a) = (ρ a).toMul :=
    congrArg Additive.toMul ((fibers _ _).mpr (hl _))
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro p q he
    exact (hl p).symm.trans (((fibers _ _).mp (Additive.toMul.injective he)).trans (hl q))
  · intro z
    obtain ⟨a, ha⟩ := onto (Additive.ofMul z)
    exact ⟨A.project a, (hf a).trans (congrArg Additive.toMul ha)⟩

private theorem criticalRange {I : Type j} [Fintype I] {B : Signs I}
    (A : B.Presentation.{j,x}) (cse : Regime) (C : ComponentTerms.{0,0}) (α : A.S ≃ C.S)
    (hr : cse = .regular → ∀ t, α (A.project t) ∈ C.ell ↔
      ∀ i, B.mult i = 2 → t.val i = 1) :
    ∀ z, Signs.InSum A cse z ↔ α z ∈ C.criticalSet cse := by
  cases cse with
  | regular =>
    intro z
    constructor
    · rintro ⟨t, rfl, ht⟩
      exact (hr rfl t).2 ht
    · obtain ⟨t, rfl⟩ := A.onto z
      exact fun h => ⟨t, rfl, (hr rfl t).1 h⟩
  | symplecticDouble | orthogonalTriple => simp [Signs.InSum, ComponentTerms.criticalSet]

theorem criticalForms : CriticalFormsStatement.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,U,V} := by
  intro hcomp hsign htor hmok I inst B A cse N E D hD W grp L P grpP ψ det
  obtain ⟨ρ, hρ, hm, he⟩ := hcomp hsign htor ψ det
  obtain ⟨α, hα⟩ := commonQuotient A ρ hρ.1 (fun a => (hρ.2.1 a).trans (A.zero a).symm)
  refine ⟨ρ, α, hρ, hα, hm hmok, ?_⟩
  intro hs ha F fld nf G aff H σ p X hX C test hp
  obtain ⟨l, hl⟩ := A.onto.hasRightInverse
  let Q : Signs.StandardProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,0,0,U,V} A cse D C :=
    { W := W
      L := L
      T := P
      ψ := ψ
      det := det
      ρ := ρ
      reads := hρ
      comp := MulEquiv.refl _
      lift := fun i => l i.val
      section_eq := fun i => hl i.val
      test := test
      products := by
        have hi : (fun i : Signs.X A cse => (ρ (l i.val)).toMul) = fun i => α i.val := by
          funext i
          exact (hα _).symm.trans (congrArg α (hl i.val))
        exact hi.symm ▸ hp }
  refine ⟨hX.2.2.2.1, ?_, ?_⟩
  · intro κ odd tag loc hloc
    exact ⟨Q, hloc⟩
  · intro hreg
    refine ⟨⟨Q, fun h => ⟨X.barred, (hreg h).1, (hreg h).2, hX.2.1⟩⟩, ?_⟩
    refine pureLocalization A cse D hD C (C.criticalSet cse) α (criticalRange A cse C α ?_) test hp
    intro h t
    refine (hX.2.1 (α (A.project t))).trans ?_
    rw [hα]
    exact (he X.barred (hreg h).1 (hreg h).2.some).1 t

end Langlands.Endoscopy.Tempered
