import Langlands.Endoscopy.CoTempered.AubertLeviTermStatement
import Langlands.Representation.Classification.JuxtaposedJacquetImage
import Langlands.Representation.Exponents.WeylBranchPiecesSubquotient

/-! # Evaluation on the residual group in an induction-Jacquet term -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.AubertLevi

open GeneralLinear Aubert Aubert.General WeylBranchPieces

universe u v

variable {G E H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Field E] [TopologicalSpace E] [Group H] [TopologicalSpace H] {n : ℕ}
  (e : G ≃ₜ* GeneralLinear n E × H) {P U : Subgroup G}
  (hPU : P ≤ Subgroup.normalizer U)
  {V W : Type v} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (X : Representation ℂ G V) (ρ : Representation ℂ (GeneralLinear n E) W)

/-- A GL embedding in the term has a nonzero evaluation on the residual factor.
That evaluation intertwines the part of GL contained in the parabolic. -/
theorem exists_evaluation [Nontrivial W]
    (i : ρ.IntertwiningMap ((SubgroupTransition.term P U hPU X).comp (first e)))
    (hi : Function.Injective i) :
    ∃ f : W →ₗ[ℂ] Jacquet.Localization.Coinvariants X U 1, f ≠ 0 ∧
      ∀ a (ha : first e a ∈ P) w,
        f (ρ a w) = SubgroupTransition.inducing P U hPU X ⟨first e a, ha⟩ (f w) := by
  let ev (b : H) : W →ₗ[ℂ] Jacquet.Localization.Coinvariants X U 1 :=
    { toFun := fun w => (i w).1.1 (e.symm (1,b))
      map_add' := fun w w' => by rw [map_add]; rfl
      map_smul' := fun c w => by rw [map_smul]; rfl }
  have htrans (a : GeneralLinear n E) (w : W) (b : H) :
      ev b (ρ a w) = (i w).1.1 (e.symm (a,b)) := by
    change (i (ρ a w)).1.1 _ = _
    rw [Representation.IntertwiningMap.isIntertwining _ _ i]
    change (i w).1.1 (e.symm (1,b) * e.symm (a,1)) = _
    rw [← map_mul]
    simp
  have hex : ∃ b, ev b ≠ 0 := by
    by_contra! hzero
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    apply hw
    apply hi
    rw [map_zero]
    apply Subtype.ext
    apply Subtype.ext
    funext g
    obtain ⟨⟨a,b⟩, rfl⟩ := e.symm.surjective g
    change (i w).1.1 (e.symm (a,b)) = 0
    rw [← htrans, hzero]
    rfl
  obtain ⟨b, hb⟩ := hex
  refine ⟨ev b, hb, ?_⟩
  intro a ha w
  rw [htrans]
  have heq : e.symm (a,b) = first e a * e.symm (1,b) := by
    change _ = e.symm (a,1) * _
    rw [← map_mul]
    simp
  rw [heq]
  exact (i w).1.2 ⟨_, ha⟩ _

/-- Evaluation kills a supercuspidal representation if the radical splits the GL
block. Otherwise the whole GL acts on the quotient and evaluation gives occurrence
in the original representation. -/
theorem term_subquotient (hUP : U ≤ P) (hb : BlockCondition e P U) (hir : ρ.IsIrreducible)
    (hc : IsSupercuspidal ρ)
    (i : ρ.IntertwiningMap ((SubgroupTransition.term P U hPU X).comp (first e)))
    (hi : Function.Injective i) :
    ¬ SplitsBlock e U ∧ IsSubquotient (X.comp (first e)) ρ := by
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n E)) ρ.asModule
  obtain ⟨f, hf, he⟩ := exists_evaluation e hPU X ρ i hi
  have hn : ¬ SplitsBlock e U := by
    rintro ⟨B, hB, g, hg⟩
    let N := B.conjugateUnipotent g
    have hN : Subsingleton (Jacquet.Coinvariants ρ N) := hc.2 B hB g
    have hinv : ∀ a : N, f ∘ₗ ρ a = f := by
      intro a
      apply LinearMap.ext
      intro w
      change f (ρ a w) = f w
      have hu := hg a a.property
      rw [he a (by exact hUP hu)]
      obtain ⟨v, hv⟩ := Jacquet.Localization.mk_surjective X U 1 (f w)
      rw [← hv]
      change Jacquet.Localization.mk X U 1 (X (first e a) v) = _
      simpa using Jacquet.Localization.mk_apply_subgroup X U 1 ⟨_,hu⟩ v
    apply hf
    apply LinearMap.ext
    intro w
    change Jacquet.lift ρ N f hinv (Jacquet.mk ρ N w) = 0
    rw [Subsingleton.elim (Jacquet.mk ρ N w) 0, map_zero]
  have hm := hb.resolve_right hn
  let j : GeneralLinear n E →* P := (first e).codRestrict P hm
  let A := (SubgroupTransition.inducing P U hPU X).comp j
  let q : Representation.IntertwiningMap (X.comp (first e)) A :=
    { toLinearMap := Jacquet.Localization.mk X U 1, isIntertwining' := fun _ => rfl }
  let l : ρ.IntertwiningMap A :=
    { toLinearMap := f, isIntertwining' := fun a => LinearMap.ext (he a (hm a)) }
  have hl : Function.Injective l := by
    rcases Representation.IsIrreducible.injective_or_eq_zero l with h | h
    · exact h
    · exact False.elim (hf (congrArg Representation.IntertwiningMap.toLinearMap h))
  let d := Classification.JuxtaposedShuffle.rangeEquivOfInjective l hl
  exact ⟨hn, IsSubquotient.of_surjective_left q (Jacquet.Localization.mk_surjective X U 1)
    ⟨l.range, d.symm.toIntertwiningMap, d.symm.surjective⟩⟩

end Langlands.Endoscopy.CoTempered.AubertLevi
