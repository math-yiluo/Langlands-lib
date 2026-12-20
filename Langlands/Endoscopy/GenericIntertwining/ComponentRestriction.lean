import Langlands.Endoscopy.GenericIntertwining.ComponentWhittaker
import Langlands.Endoscopy.Outer.EvenWhittakerProof
import Langlands.BaseChange.OpenSubgroupCliffordCharacter

/-! # Nonzero proper subrepresentations on restriction to the special orthogonal group -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Component

open Whittaker

universe g v

variable {G : Type g} [Group G] {H : Subgroup G} {ε : G}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- A component representative for a subgroup of index two. -/
structure Reflection (H : Subgroup G) (ε : G) : Prop where
  sq : ε * ε = 1
  outside : ε ∉ H
  coset : ∀ g : G, g ∉ H → ε * g ∈ H

namespace Reflection

variable (r : Reflection H ε) (W : Subrepresentation (ρ.comp H.subtype))

include r in
private theorem twice (ρ : Representation ℂ G V) (x : V) : ρ ε (ρ ε x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, r.sq, map_one, Module.End.one_apply]

include r in
private theorem stable (S : Submodule ℂ V)
    (hi : ∀ g ∈ H, ∀ x ∈ S, ρ g x ∈ S) (he : ∀ x ∈ S, ρ ε x ∈ S) :
    ∀ g : G, ∀ x ∈ S, ρ g x ∈ S := by
  intro g x hx
  by_cases hg : g ∈ H
  · exact hi g hg x hx
  have h := he _ (hi _ (r.coset g hg) x hx)
  rwa [map_mul, Module.End.mul_apply, r.twice] at h

include r in
private theorem conjugate_mem (g : G) (hg : g ∈ H) :
    ε * g * ε ∈ H := by
  rw [mul_assoc]
  apply r.coset
  intro hx
  exact r.outside ((H.mul_mem_cancel_left hg).mp hx)

include r in
private theorem disjoint (hir : ρ.IsIrreducible) (ht : W ≠ ⊤)
    (x : V) (hx : x ∈ W.toSubmodule) (hy : ρ ε x ∈ W.toSubmodule) : x = 0 := by
  let S := W.toSubmodule ⊓ W.toSubmodule.comap (ρ ε)
  have hstable : ∀ g : G, ∀ z ∈ S, ρ g z ∈ S := by
    apply r.stable
    · intro g hg z hz
      refine ⟨W.apply_mem_toSubmodule ⟨g, hg⟩ hz.1, ?_⟩
      have h : ρ (ε * g * ε) (ρ ε z) ∈ W.toSubmodule :=
        W.apply_mem_toSubmodule ⟨_, r.conjugate_mem g hg⟩ hz.2
      rwa [map_mul, Module.End.mul_apply, r.twice, map_mul, Module.End.mul_apply] at h
    · intro z hz
      refine ⟨hz.2, ?_⟩
      change ρ ε (ρ ε z) ∈ W.toSubmodule
      rw [r.twice]
      exact hz.1
  let X : Subrepresentation ρ := ⟨S, fun g _ hz => hstable g _ hz⟩
  rcases hir.eq_bot_or_eq_top X with hb | hT
  · have hm : x ∈ X.toSubmodule := ⟨hx, hy⟩
    rw [hb] at hm
    exact (Submodule.mem_bot ℂ).mp hm
  · exfalso
    apply ht
    refine eq_top_iff.mpr fun z _ => ?_
    have hz : z ∈ X.toSubmodule := by rw [hT]; trivial
    exact hz.1

include r in
private theorem spans (hir : ρ.IsIrreducible) (hb : W ≠ ⊥) (x : V) :
    ∃ a b : W.toSubmodule, a.val + ρ ε b.val = x := by
  let S := W.toSubmodule ⊔ W.toSubmodule.map (ρ ε)
  have hstable : ∀ g : G, ∀ z ∈ S, ρ g z ∈ S := by
    apply r.stable
    · intro g hg z hz
      obtain ⟨a, ha, _, ⟨b, hb', rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add]
      refine Submodule.add_mem_sup (W.apply_mem_toSubmodule ⟨_, hg⟩ ha)
        ⟨ρ (ε * g * ε) b, W.apply_mem_toSubmodule ⟨_, r.conjugate_mem g hg⟩ hb', ?_⟩
      rw [mul_assoc, map_mul, Module.End.mul_apply, r.twice, map_mul, Module.End.mul_apply]
    · intro z hz
      obtain ⟨a, ha, _, ⟨b, hb', rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add, r.twice, add_comm]
      exact Submodule.add_mem_sup hb' ⟨a, ha, rfl⟩
  let X : Subrepresentation ρ := ⟨S, fun g _ hz => hstable g _ hz⟩
  have hT := (hir.eq_bot_or_eq_top X).resolve_left (by
    intro h
    apply hb
    refine bot_unique fun y hy => ?_
    have hmem : y ∈ X.toSubmodule := (le_sup_left : W.toSubmodule ≤ S) hy
    rw [h] at hmem
    exact hmem)
  have hm : x ∈ X.toSubmodule := by rw [hT]; trivial
  obtain ⟨a, ha, _, ⟨b, hb', rfl⟩, he⟩ := Submodule.mem_sup.mp hm
  exact ⟨⟨a, ha⟩, ⟨b, hb'⟩, he⟩

def inclusion : W.toRepresentation.IntertwiningMap (ρ.comp H.subtype) where
  toLinearMap := W.toSubmodule.subtype
  isIntertwining' _ := rfl

include r in
theorem pieces (hir : ρ.IsIrreducible) (hb : W ≠ ⊥) (ht : W ≠ ⊤) :
    Tempered.ConjugatePieces H ε ρ W.toRepresentation (inclusion W) := by
  unfold Tempered.ConjugatePieces
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x, y⟩ he
    change x.val + ρ ε y.val = 0 at he
    have hy : ρ ε y.val ∈ W.toSubmodule := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact W.toSubmodule.neg_mem x.property
    have hy0 := r.disjoint W hir ht y.val y.property hy
    rw [hy0, map_zero, add_zero] at he
    exact Prod.ext (Subtype.ext he) (Subtype.ext hy0)
  · intro x
    obtain ⟨a, b, h⟩ := r.spans W hir hb x
    exact ⟨(a,b), h⟩

include r in
theorem irreducible (hir : ρ.IsIrreducible) (hb : W ≠ ⊥) (ht : W ≠ ⊤) :
    W.toRepresentation.IsIrreducible := by
  let e := LinearEquiv.ofBijective _ (r.pieces W hir hb ht)
  let P := W.toSubmodule.subtype.comp
    ((LinearMap.fst ℂ W.toSubmodule W.toSubmodule).comp e.symm.toLinearMap)
  have hp (x y : W.toSubmodule) : P (x.val + ρ ε y.val) = x.val := by
    change (e.symm (e (x,y))).1.val = _
    rw [e.symm_apply_apply]
  have hf (x : V) (hx : x ∈ W.toSubmodule) : P x = x := by
    simpa using hp ⟨x, hx⟩ 0
  apply BaseChange.isIrreducible_of_cut H ρ hir W hb P hf
  · intro g hg x hx
    exact hf _ (W.apply_mem_toSubmodule ⟨g, hg⟩ hx)
  · intro g hg x hx
    have h := hp 0 ⟨ρ (ε * g) x, W.apply_mem_toSubmodule ⟨_, r.coset g hg⟩ hx⟩
    change P (0 + ρ ε (ρ (ε * g) x)) = 0 at h
    rwa [zero_add, map_mul, Module.End.mul_apply, r.twice] at h

end Reflection

open EvenOrthogonal

variable {F : Type g} [Field F] [CharZero F] {m : ℕ} {d : Fˣ}

theorem evenReflection (m : ℕ) (d : Fˣ) : Reflection (special m d) (epsilon m d) where
  sq := by rw [← sq, epsilon_sq]
  outside := by
    rw [notMem_special_iff, matrix_det, det_epsilon]
    rfl
  coset g hg := by
    have hd : det m d g = -1 :=
      Units.ext (by rw [← matrix_det]; exact (notMem_special_iff g).mp hg)
    rw [special, MonoidHom.mem_ker, map_mul, hd, det_epsilon]
    simp

omit [CharZero F] in
theorem unipotent_le (m : ℕ) (d : Fˣ) : unipotent m d ≤ special m d :=
  fun _ hg => hg.1

variable (ψ : AddChar F ℂ) (π : Representation ℂ (full m d) V)

omit [CharZero F] in
/-- Connected uniqueness on the whole restriction gives dimension one. -/
theorem even_one (hg : Nontrivial (functionals (unipotent m d) (whittaker m d ψ) π))
    (hu : Outer.AtMostOne ((unipotent m d).subgroupOf (special m d))
      ((whittaker m d ψ).comp (Subgroup.subgroupOfEquivOfLe (unipotent_le m d)).toMonoidHom)
      (π.comp (special m d).subtype)) :
    Module.finrank ℂ (functionals (unipotent m d) (whittaker m d ψ) π) = 1 := by
  unfold Outer.AtMostOne at hu
  have he := componentSpace_restrict (unipotent_le m d) (whittaker m d ψ) π
  unfold componentSpace at he
  rw [he] at hu
  exact hu.resolve_left fun hs => not_nontrivial _ hg

/-- Each nonzero proper subrepresentation is irreducible and generic. -/
theorem even_summand (hir : π.IsIrreducible)
    (hg : Nontrivial (functionals (unipotent m d) (whittaker m d ψ) π))
    (W : Subrepresentation (π.comp (special m d).subtype)) (hb : W ≠ ⊥) (ht : W ≠ ⊤) :
    W.toRepresentation.IsIrreducible ∧
      Nontrivial (componentSpace (unipotent_le m d) (whittaker m d ψ) W.toRepresentation) := by
  have r := evenReflection m d
  have hc := (evenWhittaker.{g,g} F m d ψ).1
  exact ⟨r.irreducible W hir hb ht,
    (generic_iff (unipotent_le m d) hc (r.pieces W hir hb ht) r.sq).mp hg⟩

/-- Multiplicity two in the reducible case, using uniqueness only on the
irreducible summands of the restriction. -/
theorem even_two (hir : π.IsIrreducible)
    (hg : Nontrivial (functionals (unipotent m d) (whittaker m d ψ) π))
    (hr : ¬Representation.IsIrreducible (π.comp (special m d).subtype))
    (hu : ∀ W : Subrepresentation (π.comp (special m d).subtype), W.toRepresentation.IsIrreducible →
      Outer.AtMostOne ((unipotent m d).subgroupOf (special m d))
        ((whittaker m d ψ).comp (Subgroup.subgroupOfEquivOfLe (unipotent_le m d)).toMonoidHom)
        W.toRepresentation) :
    Module.finrank ℂ (functionals (unipotent m d) (whittaker m d ψ) π) = 2 := by
  obtain ⟨W, hb, ht⟩ : ∃ W : Subrepresentation (π.comp (special m d).subtype),
      W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra! h
    apply hr
    refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩
             eq_bot_or_eq_top := fun X => or_iff_not_imp_left.mpr (h X) }
    intro he
    have hne : (⊥ : Subrepresentation π) ≠ ⊤ := bot_ne_top
    apply hne
    apply Subrepresentation.toSubmodule_injective
    have ee := congrArg Subrepresentation.toSubmodule he
    exact ee
  obtain ⟨hi, hn⟩ := even_summand ψ π hir hg W hb ht
  have h1 : Module.finrank ℂ
      (componentSpace (unipotent_le m d) (whittaker m d ψ) W.toRepresentation) = 1 :=
    (hu W hi).resolve_left (fun hs => not_nontrivial _ hn)
  have := Module.finite_of_finrank_eq_succ h1
  have r := evenReflection m d
  have hc := (evenWhittaker.{g,g} F m d ψ).1
  rw [finrank (unipotent_le m d) hc (r.pieces W hir hb ht) r.sq, h1, mul_one]

end Langlands.Endoscopy.GenericIntertwining.Component
