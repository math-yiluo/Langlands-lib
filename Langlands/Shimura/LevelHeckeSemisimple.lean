import Langlands.Shimura.LevelHeckeIrreducible
import Langlands.Shimura.LevelHeckeScalarExtension
import Langlands.Representation.FiniteQuotientSemisimplicity
import Mathlib.RepresentationTheory.Semisimple

/-!
# Semisimple level Hecke modules from semisimple smooth representations

A semisimple representation over a field extension `L` of `k` that comes from a representation
over `k` was already semisimple over `k`, and the fixed vectors of a compact open level in a
semisimple smooth representation over a field of characteristic zero form a semisimple module
over the level Hecke algebra.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.Shimura.LevelHecke

open Langlands.Cohomology (baseChangeRepresentation baseChangeRepresentation_apply_tmul)
open Representation
open Langlands.Compact.CharZero (fixedProjection fixedProjection_fixed)

section Descent

variable {k L G V : Type*} [Field k] [Field L] [Algebra k L] [Monoid G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V)

variable (L) in
/-- The scalar extension `L ⊗_k S` of a subrepresentation `S`, as a subrepresentation of the
scalar extension of the ambient representation. -/
def baseChangeSubrepresentation (S : Subrepresentation ρ) :
    Subrepresentation (baseChangeRepresentation L ρ) where
  toSubmodule := LinearMap.range (S.toSubmodule.subtype.baseChange L)
  apply_mem_toSubmodule g := by
    rintro _ ⟨y, rfl⟩
    refine ⟨((S.toRepresentation g).baseChange L) y, ?_⟩
    change (S.toSubmodule.subtype.baseChange L ∘ₗ (S.toRepresentation g).baseChange L) y =
      ((ρ g).baseChange L ∘ₗ S.toSubmodule.subtype.baseChange L) y
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    rfl

omit [Monoid G] in
variable (k L) in
/-- A field extension has a `k`-linear retraction onto `k`. -/
theorem exists_retraction : ∃ φ : L →ₗ[k] k, φ 1 = 1 := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k L)
    (LinearMap.ker_eq_bot.mpr (algebraMap k L).injective)
  refine ⟨φ, ?_⟩
  have h := LinearMap.congr_fun hφ 1
  simpa using h

/-- **Descent of semisimplicity.** A representation over `k` whose scalar extension to a field
`L ⊇ k` is semisimple is semisimple. A complement of `L ⊗_k S` gives an equivariant projection
onto `L ⊗_k S`; composing it with `v ↦ 1 ⊗ v` and with `l ⊗ v ↦ φ(l) v` for a `k`-linear
retraction `φ : L → k` gives an equivariant projection onto `S`. -/
theorem isSemisimpleRepresentation_of_baseChange
    (h : IsSemisimpleRepresentation (baseChangeRepresentation L ρ)) :
    IsSemisimpleRepresentation ρ := by
  obtain ⟨φ, hφ⟩ := exists_retraction k L
  refine ⟨fun S => ?_⟩
  let SL := baseChangeSubrepresentation L ρ S
  obtain ⟨T, hT⟩ := h.exists_isCompl SL
  have hc : IsCompl SL.toSubmodule T.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hT.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hT.sup_eq_top)⟩
  let P := SL.toSubmodule.projection T.toSubmodule hc
  have hid : IsIdempotentElem P := Submodule.isIdempotentElem_projection hc
  have hcomm : ∀ g : G, Commute P (baseChangeRepresentation L ρ g) := fun g =>
    (LinearMap.IsIdempotentElem.commute_iff hid).mpr (by
      simp only [P, Submodule.range_projection, Submodule.ker_projection]
      exact ⟨SL.apply_mem_toSubmodule g, T.apply_mem_toSubmodule g⟩)
  let Φ : L ⊗[k] V →ₗ[k] V := TensorProduct.lift ((LinearMap.lsmul k V).comp φ)
  have hΦ : ∀ (l : L) (v : V), Φ (l ⊗ₜ v) = φ l • v := fun l v => by
    simp [Φ]
  have hΦρ : ∀ (g : G) (x : L ⊗[k] V), Φ (baseChangeRepresentation L ρ g x) = ρ g (Φ x) := by
    intro g x
    induction x using TensorProduct.inductionOn with
    | tmul l v => rw [baseChangeRepresentation_apply_tmul, hΦ, hΦ, map_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  let q₀ : V →ₗ[k] V :=
    Φ ∘ₗ (P.restrictScalars k) ∘ₗ TensorProduct.mk k L V 1
  have hq₀ : ∀ (v : V), q₀ v = Φ (P (1 ⊗ₜ v)) := fun v => rfl
  have hint : ∀ g : G, q₀ ∘ₗ ρ g = ρ g ∘ₗ q₀ := by
    intro g
    ext v
    simp only [LinearMap.comp_apply, hq₀]
    have hpg := LinearMap.congr_fun (hcomm g).eq (1 ⊗ₜ v)
    simp only [Module.End.mul_apply] at hpg
    rw [← hΦρ, ← hpg]
    rfl
  let q : IntertwiningMap ρ ρ := ⟨q₀, hint⟩
  have hmem : ∀ v, q₀ v ∈ S.toSubmodule := by
    intro v
    rw [hq₀]
    have hΦS : ∀ y, Φ (S.toSubmodule.subtype.baseChange L y) ∈ S.toSubmodule := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul l s =>
        rw [LinearMap.baseChange_tmul, hΦ]
        exact S.toSubmodule.smul_mem _ s.property
      | add x y hx hy => rw [map_add, map_add]; exact S.toSubmodule.add_mem hx hy
    obtain ⟨y, hy⟩ := Submodule.projection_apply_mem hc (1 ⊗ₜ v)
    change Φ (P (1 ⊗ₜ v)) ∈ S.toSubmodule
    rw [← hy]
    exact hΦS y
  have hidS : ∀ v ∈ S.toSubmodule, q₀ v = v := by
    intro v hv
    rw [hq₀]
    have hv' : (1 : L) ⊗ₜ[k] v ∈ SL.toSubmodule :=
      ⟨(1 : L) ⊗ₜ[k] (⟨v, hv⟩ : S.toSubmodule), rfl⟩
    rw [Submodule.projection_apply_of_mem_left hc hv', hΦ, hφ, one_smul]
  have hproj : LinearMap.IsProj S.toSubmodule q₀ := ⟨hmem, hidS⟩
  refine ⟨q.ker, ⟨?_, ?_⟩⟩
  · apply disjoint_iff.mpr
    apply Subrepresentation.toSubmodule_injective
    exact hproj.isCompl.inf_eq_bot
  · apply codisjoint_iff.mpr
    apply Subrepresentation.toSubmodule_injective
    exact hproj.isCompl.sup_eq_top

end Descent

section Equivalence

variable {k G V V' : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V'] {ρ : Representation k G V} {σ : Representation k G V'}

/-- Semisimplicity is invariant under equivalence of representations: for an equivalence
`e : ρ ≃ σ`, a complement of `e(S)` pulls back along `e` to a complement of `S`. -/
theorem isSemisimpleRepresentation_of_equiv (e : ρ.Equiv σ)
    (h : IsSemisimpleRepresentation σ) : IsSemisimpleRepresentation ρ := by
  let e₀ : V ≃ₗ[k] V' := e.toLinearEquiv
  have he : ∀ (g : G) (v : V), e₀ (ρ g v) = σ g (e₀ v) := fun g v =>
    IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v
  have hs : ∀ (g : G) (w : V'), e₀.symm (σ g w) = ρ g (e₀.symm w) := fun g w => by
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  refine ⟨fun S => ?_⟩
  let S' : Subrepresentation σ :=
    { toSubmodule := S.toSubmodule.comap e₀.symm.toLinearMap
      apply_mem_toSubmodule := fun g w hw => by
        change e₀.symm (σ g w) ∈ S.toSubmodule
        rw [hs]
        exact S.apply_mem_toSubmodule g hw }
  obtain ⟨T', hT'⟩ := h.exists_isCompl S'
  have hc : IsCompl S'.toSubmodule T'.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hT'.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hT'.sup_eq_top)⟩
  let T : Subrepresentation ρ :=
    { toSubmodule := T'.toSubmodule.comap e₀.toLinearMap
      apply_mem_toSubmodule := fun g v hv => by
        change e₀ (ρ g v) ∈ T'.toSubmodule
        rw [he]
        exact T'.apply_mem_toSubmodule g hv }
  have hcT : IsCompl S.toSubmodule T.toSubmodule := by
    constructor
    · rw [Submodule.disjoint_def]
      intro v hvS hvT
      have h1 : e₀ v ∈ S'.toSubmodule := by
        change e₀.symm (e₀ v) ∈ S.toSubmodule
        rwa [LinearEquiv.symm_apply_apply]
      have h0 : e₀ v = 0 := (Submodule.disjoint_def.mp hc.disjoint) _ h1 hvT
      simpa using h0
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : e₀ v ∈ S'.toSubmodule ⊔ T'.toSubmodule := by
        rw [hc.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
      have hvab : v = e₀.symm a + e₀.symm b := by
        rw [← map_add, hab, LinearEquiv.symm_apply_apply]
      have ha' : e₀.symm a ∈ S.toSubmodule := ha
      have hb' : e₀.symm b ∈ T.toSubmodule := by
        change e₀ (e₀.symm b) ∈ T'.toSubmodule
        rwa [LinearEquiv.apply_symm_apply]
      rw [hvab]
      exact Submodule.add_mem_sup ha' hb'
  refine ⟨T, ⟨?_, ?_⟩⟩
  · apply disjoint_iff.mpr
    apply Subrepresentation.toSubmodule_injective
    exact hcT.inf_eq_bot
  · apply codisjoint_iff.mpr
    apply Subrepresentation.toSubmodule_injective
    exact hcT.sup_eq_top

end Equivalence

section ScalarExtension

variable {k L B : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup B] [Module k B]

variable (L) in
/-- A vector space whose scalar extension to a field `L ⊇ k` is zero is zero. -/
theorem subsingleton_of_subsingleton_baseChange (h : Subsingleton (L ⊗[k] B)) :
    Subsingleton B := by
  obtain ⟨φ, hφ⟩ := exists_retraction k L
  let Φ : L ⊗[k] B →ₗ[k] B := TensorProduct.lift ((LinearMap.lsmul k B).comp φ)
  have hΦ : ∀ x : B, Φ ((1 : L) ⊗ₜ x) = x := fun x => by simp [Φ, hφ]
  refine ⟨fun x y => ?_⟩
  rw [← hΦ x, ← hΦ y, Subsingleton.elim ((1 : L) ⊗ₜ[k] x) ((1 : L) ⊗ₜ[k] y)]

variable (L) in
/-- A vector space whose scalar extension to a field `L ⊇ k` is finite-dimensional is
finite-dimensional. -/
theorem finite_of_finite_baseChange (h : Module.Finite L (L ⊗[k] B)) : Module.Finite k B := by
  let b := Module.Free.chooseBasis k B
  have : Finite (Module.Free.ChooseBasisIndex k B) :=
    Module.Finite.finite_basis (Algebra.TensorProduct.basis L b)
  exact Module.Finite.of_basis b

end ScalarExtension

section FixedVectors

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup V] [Module k V]
  (K : CompactOpenLevel G) (ρ : Representation k G V)

/-- The subrepresentation generated by a set of vectors: the span of its translates. -/
def spanSubrepresentation (s : Set V) : Subrepresentation ρ where
  toSubmodule := Submodule.span k (Set.range fun x : G × s => ρ x.1 x.2)
  apply_mem_toSubmodule g v hv := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨h, y⟩, rfl⟩ := hx
      exact Submodule.subset_span ⟨(g * h, y), by simp⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

local notation "ℋ" => LevelHeckeAlgebra k K.subgroup

/-- **Fixed vectors of a semisimple smooth representation.** In characteristic zero, the
vectors fixed by a compact open level `K` in a semisimple smooth representation form a
semisimple module over the level Hecke algebra of `K`. For a Hecke submodule `P`, let `W` be the
subrepresentation generated by `P` and `W'` a complement. Averaging over `K` maps `W` into `P`
(an average of a translate of `p ∈ P` is a normalized double-coset operator applied to `p`), so
the `K`-fixed vectors of `W` are `P`; the `K`-fixed vectors of `W'` are then a Hecke complement
of `P`, since the components of a `K`-fixed vector in `W ⊕ W'` are `K`-fixed. -/
theorem isSemisimpleModule_fixedVectors_of_isSemisimpleRepresentation (hρ : IsSmooth ρ)
    (hss : IsSemisimpleRepresentation ρ) :
    IsSemisimpleModule ℋ (fixedVectors ρ K.subgroup) := by
  refine (isSemisimpleModule_iff _ _).mpr ⟨fun P => ?_⟩
  let s : Set V := Subtype.val '' (P : Set (fixedVectors ρ K.subgroup))
  let W := spanSubrepresentation ρ s
  obtain ⟨W', hW'⟩ := hss.exists_isCompl W
  have hc : IsCompl W.toSubmodule W'.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hW'.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hW'.sup_eq_top)⟩
  let Q : Submodule ℋ (fixedVectors ρ K.subgroup) :=
    { carrier := {v | (v : V) ∈ W'.toSubmodule}
      add_mem' := fun ha hb => W'.toSubmodule.add_mem ha hb
      zero_mem' := W'.toSubmodule.zero_mem
      smul_mem' := fun a v hv => by
        let b : HeckeSpace k K.subgroup K.subgroup := a
        change (heckeAct ρ K.subgroup K.subgroup b v : V) ∈ W'.toSubmodule
        rw [heckeAct_apply]
        exact Submodule.finsuppSum_mem _ _ _ _ fun q _ =>
          W'.toSubmodule.smul_mem _ (W'.apply_mem_toSubmodule _ hv) }
  -- Averaging over `K` maps `W` into `P`.
  let E := fixedProjection ρ hρ K.openSubgroup K.isCompact
  have hE : ∀ x ∈ W.toSubmodule, E x ∈ P := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨g, ⟨y, ⟨p, hp, rfl⟩⟩⟩, rfl⟩ := hx
      rw [← inv_card_smul_doubleCoset_apply K ρ hρ g p]
      exact P.smul_mem _ hp
    | zero => rw [map_zero]; exact P.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact P.smul_of_tower_mem a hx
  refine ⟨Q, ⟨?_, ?_⟩⟩
  · rw [Submodule.disjoint_def]
    intro v hvP hvQ
    have hvW : (v : V) ∈ W.toSubmodule :=
      Submodule.subset_span ⟨(1, ⟨(v : V), ⟨v, hvP, rfl⟩⟩), by simp⟩
    have h0 : (v : V) = 0 := (Submodule.disjoint_def.mp hc.disjoint) _ hvW hvQ
    exact Subtype.ext h0
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : (v : V) ∈ W.toSubmodule ⊔ W'.toSubmodule := by
      rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv
    have hfix : ∀ g : K.subgroup, ρ g y = y ∧ ρ g z = z := by
      intro g
      have hvg : ρ g (v : V) = v := v.property g
      have hdiff : ρ g y - y = z - ρ g z := by
        rw [← hyz, map_add] at hvg
        rw [sub_eq_sub_iff_add_eq_add, hvg, add_comm]
      have hmem₁ : ρ g y - y ∈ W.toSubmodule :=
        W.toSubmodule.sub_mem (W.apply_mem_toSubmodule _ hy) hy
      have hmem₂ : ρ g y - y ∈ W'.toSubmodule := by
        rw [hdiff]; exact W'.toSubmodule.sub_mem hz (W'.apply_mem_toSubmodule _ hz)
      have h0 := (Submodule.disjoint_def.mp hc.disjoint) _ hmem₁ hmem₂
      refine ⟨sub_eq_zero.mp h0, ?_⟩
      rw [h0] at hdiff
      exact (sub_eq_zero.mp hdiff.symm).symm
    let y' : fixedVectors ρ K.subgroup := ⟨y, fun g => (hfix g).1⟩
    let z' : fixedVectors ρ K.subgroup := ⟨z, fun g => (hfix g).2⟩
    have hyP : y' ∈ P := by
      have h := hE y hy
      rwa [show E y = y' from fixedProjection_fixed ρ hρ K.openSubgroup K.isCompact y'] at h
    have hzQ : z' ∈ Q := hz
    have hsum : y' + z' = v := Subtype.ext hyz
    rw [← hsum]
    exact Submodule.add_mem_sup hyP hzQ

end FixedVectors

end Langlands.Shimura.LevelHecke
