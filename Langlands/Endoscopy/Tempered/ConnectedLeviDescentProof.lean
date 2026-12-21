import Langlands.Endoscopy.Tempered.ConnectedLeviDescentStatement
import Langlands.Endoscopy.Tempered.ResidualSplittingProof
import Langlands.Representation.Clifford.RestrictionHomCount
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple
import Langlands.Representation.Twist.SubquotientProof

/-! # Restriction of paired Levi extensions via the two eigenspaces of conjugation -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Clifford
open scoped Classical

universe g r o j

namespace ConnectedLevi
variable {M : Type g} [Group M] [TopologicalSpace M]
    {L : OpenSubgroup M} {F : Type o} {Z : F → Type r}
    [∀ b, AddCommGroup (Z b)] [∀ b, Module ℂ (Z b)]
    {π : ∀ b, Representation ℂ M (Z b)} {J : Type j}
    {C : CharacterFamily.{g,j,r} L J} {w : M ≃* M} {W : L ≃* L}
    {A : ∀ b, Representation.Equiv ((π b).comp w.symm.toMonoidHom) (π b)}

private theorem natural [L.toSubgroup.Normal]
    (hL : (∀ x : M, x ∈ L) ∨ ∃ (χ : M →* ℂˣ) (ε : M), ε ∉ L ∧ ε ^ 2 = 1 ∧
      ∀ x, (χ x : ℂ) = if x ∈ L then 1 else -1)
    (h : PacketRestriction L π C) (p : PairedTwists L π C w W A)
    (d : FixedClass C W) (b : F)
    (hi : ∃ f : (C.rep d.val).IntertwiningMap (res L π b), Function.Injective f)
    (c : F) (f : Representation.IntertwiningMap (res L π b) (res L π c)) (v : Z b) :
    f (A b v) = A c (f v) := by
  let R := restrictedConjugation L.toSubgroup (π b) (π c)
  have trivial (x : M) (hx : x ∈ L) : R x = 1 :=
    restrictedConjugation_of_mem L.toSubgroup (π b) (π c) hx
  have eig (χ : M →* ℂˣ) (hk : L.toSubgroup ≤ χ.ker)
      (t : Representation.IntertwiningMap (res L π b) (res L π c)) (ht : ∀ x, R x t = (χ x : ℂ) • t) :
      t (A b v) = A c (t v) := by
    let a := eigenIntertwiningEquiv L.toSubgroup (π b) (π c) χ hk ⟨t,ht⟩
    change a (A b v) = A c (a v)
    have := h.irreducible b
    have := (isIrreducible_twist_iff χ⁻¹ (π c)).mpr (h.irreducible c)
    rcases Representation.IsIrreducible.bijective_or_eq_zero a with ha | ha
    · exact p.compatible d b hi c χ⁻¹ (fun x hx => by
        rw [MonoidHom.inv_apply, show χ x = 1 from hk hx, inv_one]) (a.ofBijective ha) v
    · rw [ha]
      exact (map_zero (A c).toLinearEquiv).symm
  have pos (t : Representation.IntertwiningMap (res L π b) (res L π c)) (ht : ∀ x, R x t = t) :
      t (A b v) = A c (t v) := eig 1 (fun _ _ => rfl) t (by simp [ht])
  rcases hL with all | ⟨χ, ε, he, he2, hχ⟩
  · exact pos f (fun x => by rw [trivial x (all x)]; rfl)
  have hk : L.toSubgroup ≤ χ.ker := fun x hx =>
    Units.ext ((hχ x).trans (ite_eq_left_of_eq_true _ _ (eq_true hx)))
  have other (x : M) (hx : x ∉ L) : R x = R ε := by
    have hm : x * ε ∈ L := by
      by_contra hn
      have ht := hχ (x * ε)
      simp [map_mul, hχ x, hχ ε, hx, he, hn] at ht
      norm_num at ht
    calc R x = R (x * ε) * R ε := by rw [← map_mul, mul_assoc, ← sq, he2, mul_one]
         _ = R ε := by rw [trivial _ hm, one_mul]
  have twice : R ε (R ε f) = f := by
    rw [← Module.End.mul_apply, ← map_mul, ← sq, he2, map_one, Module.End.one_apply]
  have hp := pos (f + R ε f) (by
    intro x
    by_cases hx : x ∈ L
    · rw [trivial _ hx]; rfl
    rw [other x hx, map_add, twice, add_comm])
  have hm := eig χ hk (f - R ε f) (by
    intro x
    rw [hχ]
    by_cases hx : x ∈ L
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx), trivial _ hx, one_smul]; rfl
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx), other x hx, map_sub, twice, neg_one_smul, neg_sub])
  change f _ + R ε f _ = A c (f _ + R ε f _) at hp
  change f _ - R ε f _ = A c (f _ - R ε f _) at hm
  have heq := congrArg₂ (· + ·) hp hm
  rw [← map_add, add_add_sub_cancel, add_add_sub_cancel, map_add] at heq
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  simpa only [two_smul] using heq

private theorem summands [IsTopologicalGroup M] [L.toSubgroup.Normal] [L.toSubgroup.FiniteIndex]
    (h : PacketRestriction L π C) (b : F) :
    ∃ (I : Type) (_ : Fintype I) (a : I → J),
      Nonempty (Summands (res L π b) (fun k => C.rep (a k))) := by
  obtain ⟨S⟩ := (residualSplitting L (π b) (h.admissible b) (h.irreducible b)).2
  choose a ha using fun k => h.contains (S.rep k) (S.irr k) b
    ⟨S.inc k, Function.LeftInverse.injective (S.retract k)⟩
  let e := fun k => (ha k).some
  refine ⟨S.I, S.finite, a, ⟨⟨fun k => (S.inc k).comp (e k).symm.toIntertwiningMap,
    fun k => (e k).toIntertwiningMap.comp (S.proj k), ?_, ?_, ?_⟩⟩⟩
  · intro k x
    change e k (S.proj k (S.inc k ((e k).symm x))) = x
    rw [S.retract, Representation.Equiv.apply_symm_apply]
  · intro k l hkl x
    change e k (S.proj k (S.inc l ((e l).symm x))) = 0
    rw [S.orthogonal k l hkl, map_zero]
  · intro x
    change ∑ k, S.inc k ((e k).symm (e k (S.proj k x))) = x
    simp only [Representation.Equiv.symm_apply_apply, S.total]

private theorem all_labels (h : PacketRestriction L π C) {I : F → Type} [∀ b, Fintype (I b)]
    (a : ∀ b, I b → J) (S : ∀ b, Summands (res L π b) (fun k => C.rep (a b k))) (d : J) :
    ∃ b k, a b k = d := by
  obtain ⟨b, f, hf⟩ := h.realized d
  by_contra! hn
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change f x = 0
  rw [← (S b).total (f x)]
  apply Finset.sum_eq_zero
  intro k _
  have := C.irr d
  have := C.irr (a b k)
  let t := ((S b).proj k).comp f
  rcases Representation.IsIrreducible.bijective_or_eq_zero t with ht | ht
  · exact (h.distinct (Ne.symm (hn b k)) ⟨t.ofBijective ht⟩).elim
  change (S b).inc k (t x) = 0
  rw [ht]; simp

private def diagonal (p : PairedTwists L π C w W A) {a : J} {b : F}
    (i : (C.rep a).IntertwiningMap (res L π b))
    (q : Representation.IntertwiningMap (res L π b) (C.rep a)) :
    Representation.IntertwiningMap ((C.rep a).comp W.symm.toMonoidHom) (C.rep a) where
  toLinearMap := q.toLinearMap ∘ₗ (A b).toLinearEquiv.toLinearMap ∘ₗ i.toLinearMap
  isIntertwining' x := by
    apply LinearMap.ext
    intro v
    change q (A b (i (C.rep a (W.symm x) v))) = C.rep a x (q (A b (i v)))
    rw [i.isIntertwining]
    change q (A b (π b (W.symm x : M) (i v))) = _
    rw [p.restricts]
    exact (congrArg q (LinearMap.congr_fun ((A b).isIntertwining' (x : M)) (i v))).trans
      (LinearMap.congr_fun (q.isIntertwining' x) (A b (i v)))

private theorem common [L.toSubgroup.Normal]
    (hL : (∀ x : M, x ∈ L) ∨ ∃ (χ : M →* ℂˣ) (ε : M), ε ∉ L ∧ ε ^ 2 = 1 ∧
      ∀ x, (χ x : ℂ) = if x ∈ L then 1 else -1)
    (h : PacketRestriction L π C) (p : PairedTwists L π C w W A)
    {I : F → Type} [∀ b, Fintype (I b)]
    (a : ∀ b, I b → J) (S : ∀ b, Summands (res L π b) (fun k => C.rep (a b k)))
    (onto : ∀ d, ∃ b k, a b k = d) (d : FixedClass C W) :
    ∃ e : Representation.Equiv ((C.rep d.val).comp W.symm.toMonoidHom) (C.rep d.val),
      ∀ b (f : (C.rep d.val).IntertwiningMap (res L π b)) x, A b (f x) = f (e x) := by
  rcases d with ⟨d, hd⟩
  obtain ⟨b,k,rfl⟩ := onto d
  let i := (S b).inc k
  let q := (S b).proj k
  have hi : Function.Injective i := Function.LeftInverse.injective ((S b).retract k)
  let T := diagonal p i q
  have ht (c) (f : (C.rep (a b k)).IntertwiningMap (res L π c)) (x) :
      A c (f x) = f (T x) := by
    have he := natural hL h p ⟨a b k,hd⟩ b ⟨i,hi⟩ c (f.comp q) (i x)
    change f (T x) = A c (f ((S b).proj k ((S b).inc k x))) at he
    rw [(S b).retract] at he
    exact he.symm
  have := C.irr (a b k)
  have := Induction.isIrreducible_comp_of_surjective _ W.symm.toMonoidHom
    W.symm.surjective (C.irr (a b k))
  rcases Representation.IsIrreducible.bijective_or_eq_zero T with hb | hz
  · exact ⟨T.ofBijective hb, ht⟩
  have : Nontrivial (C.V (a b k)) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) (C.rep (a b k)).asModule
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (C.V (a b k))
  exfalso
  apply hxy
  apply hi
  apply (A b).toLinearEquiv.injective
  change A b (i x) = A b (i y)
  rw [ht, ht, hz]
  rfl

end ConnectedLevi

open ConnectedLevi

theorem connectedLeviDescent : ConnectedLeviDescentStatement.{g,r,o,j} := by
  intro M _ _ _ L _ _ hL F Z _ _ π J C w W A h p
  choose I fin a hS using summands h
  let := fin
  let S := fun b => (hS b).some
  have onto := all_labels h a S
  choose B fixed using common hL h p a S onto
  refine ⟨⟨I, a, S, onto, B, fixed, ?_⟩⟩
  intro b k hn x
  let T := diagonal p ((S b).inc k) ((S b).proj k)
  have := C.irr (a b k)
  have := Induction.isIrreducible_comp_of_surjective _ W.symm.toMonoidHom
    W.symm.surjective (C.irr (a b k))
  rcases Representation.IsIrreducible.bijective_or_eq_zero T with hb | hz
  · exact (hn ⟨T.ofBijective hb⟩).elim
  change T x = 0
  rw [hz]
  rfl

end Langlands.Endoscopy.Tempered
