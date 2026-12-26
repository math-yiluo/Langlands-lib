import Langlands.Endoscopy.CoTempered.OrderedDescent

/-! # Removing the common correction from the reflection comparison -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted
open MeasureTheory ComponentEuler

universe u v w i g r o j a l z

namespace OrderedDescent
variable {L : LocalGroup.{g}} {V W : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ L.X V} {σ : Representation ℂ L.X W}
    (D : IndexTwo L.identity.toSubgroup) (χ : L.X →* ℂˣ) (hχ : L.identity.toSubgroup ≤ χ.ker)
    (F : SmoothRep.{0,g,r} ℂ L.X ⥤ SmoothRep.{0,g,r} ℂ L.X)
    (A : ρ.IntertwiningMap ρ) (T : σ.IntertwiningMap σ) (s : IsSmooth σ)

include hχ in
private theorem reflection (h : Reflection.{g,r,z} (L := L) D χ F A T s) :
    Nonempty ((F.obj (SmoothRep.of σ s)).representation.Equiv (twist χ ρ)) ∧
      ∃ N : AubertModel.{g,r,z} ρ A σ T,
        N.Descent ∧ (Nonempty N.Ordinary ∨ Nonempty N.Componentwise) := by
  obtain ⟨N, E, stable, range, out, pieces⟩ := h
  have hi : L.identity.toSubgroup ≤ (χ⁻¹).ker := by
    intro y hy
    change (χ y)⁻¹ = 1
    exact inv_eq_one.mpr (hχ hy)
  let G := F ⋙ SmoothRep.twistFunctor.{0,g,r} χ⁻¹ (ComponentAssignment.open_kernel D _ hi)
  let E' : N.TerminalComparison s G := {
    ident := {
      toLinearEquiv := E.ident.toLinearEquiv
      isIntertwining' := by
        intro y
        have hy : (χ⁻¹) (N.restrict y) = 1 :=
          hi (range ▸ (show N.restrict y ∈ N.restrict.range from ⟨y,rfl⟩))
        change E.ident.toLinearEquiv.toLinearMap.comp
          (((χ⁻¹) (N.restrict y) : ℂ) • (F.obj (SmoothRep.of σ s)).representation (N.restrict y)) = _
        rw [hy, Units.val_one, one_smul]
        exact E.ident.isIntertwining' y }
    natural := E.natural }
  refine ⟨⟨E.signedEquiv D range.ge χ (fun y => hχ y.property) out⟩, N,
    ⟨stable, Or.inr ⟨s, G, L.identity.toSubgroup, D, E', 1, range.ge, Or.inl rfl, ?_⟩⟩, pieces⟩
  intro x
  change F.obj (SmoothRep.of σ s) at x
  change E.comparison (((χ D.ε)⁻¹ : ℂˣ) • (F.obj (SmoothRep.of σ s)).representation D.ε x) =
    (1 : ℂ) • ρ D.ε (E.comparison x)
  rw [Units.smul_def, map_smul, out, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]

end OrderedDescent

set_option maxHeartbeats 6000000 in
theorem orderedDescent : OrderedDescentStatement.{u,v,w,i,g,r,o,j,a,l,z} := by
  refine ⟨OrderedDescent.reflection, ?_⟩
  intro images W _ _ K B T I x X J p Y q R h e₀ D M hM compat lab cmp
  obtain ⟨ι, lc, na, fi, lo, C, Z, μ, ha, labels, ind⟩ := cmp
  have full : OrderedImages.Comparisons.{u,v,w,i,g,r,o,j,a,l} X p Y q R h e₀ D M ι := by
    refine ⟨lc, na, fi, lo, C, Z, μ, ha, labels, ?_⟩
    intro d
    obtain ⟨s,n,E,many,one⟩ := ind d
    refine ⟨s,n,E,?_⟩
    by_cases ht : p.t = 1
    · have h₁ := OrderedDescent.reflection (L := B.group x) D _ (Z.trivial_on D)
        (C.fullFunctor.{j,g,max j r} n) _ _ _ (one ht)
      exact h₁.1
    · exact many ht
  obtain ⟨terms, act⟩ := images.2 X J p Y q R h e₀ D M hM compat ⟨ι,full⟩
  refine ⟨terms,e₀,lab,Or.inr act,?_⟩
  intro ht d
  obtain ⟨s,n,_,_,one⟩ := ind d
  have h₁ := OrderedDescent.reflection (L := B.group x) D _ (Z.trivial_on D)
    (C.fullFunctor.{j,g,max j r} n) _ _ _ (one ht)
  exact ⟨OrderedImages.along (B := B)
      (B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm)), h₁.2⟩

end Langlands.Endoscopy.CoTempered
