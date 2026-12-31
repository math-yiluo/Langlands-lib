import Langlands.Endoscopy.Rigid.Global.TateLatticeInduction
import Langlands.Endoscopy.Rigid.Global.TateCanonical
import Langlands.ClassFieldTheory.Global.IdeleFiniteSection
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.RealComponents

/-! # Projections of idèles onto the chosen places -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.TateLattice

open NumberField IsDedekindDomain Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality FundamentalClass
open scoped Classical NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "Q" => i.level.Quot
local notation "A" => Additive J

attribute [local instance] Index.quotientIdeleAction additiveAction

/-- Projection to the distinguished place above `v`, with values still in the idèles. -/
def proj : Place F → A →+ A
  | .inl v => ((IdeleGroup.ofCompletion (𝓞 E) E (realPlace ι E v)).comp
      (ideleInfiniteCoordinate (realPlace ι E v))).toAdditive
  | .inr v => ((IdeleGroup.ofAdicCompletion (𝓞 E) E (i.finiteAbove ι v).val).comp
      (ideleCoordinate (i.finiteAbove ι v).val)).toAdditive

theorem proj_proj (v : Place F) (a : A) : proj ι i v (proj ι i v a) = proj ι i v a := by
  cases v with
  | inl v =>
    let w := realPlace ι E v
    change Additive.ofMul (IdeleGroup.ofCompletion _ E w (ideleInfiniteCoordinate w
      (IdeleGroup.ofCompletion _ E w (ideleInfiniteCoordinate w a.toMul)))) = _
    rw [ideleInfiniteCoordinate_ofCompletion_self]; rfl
  | inr v =>
    let w := (i.finiteAbove ι v).val
    change Additive.ofMul (IdeleGroup.ofAdicCompletion _ E w (ideleCoordinate w
      (IdeleGroup.ofAdicCompletion _ E w (ideleCoordinate w a.toMul)))) = _
    rw [ideleCoordinate_ofAdicCompletion_self]; rfl

theorem arch_range (v : InfinitePlace F) (g : Gal(E/F)) :
    g ∈ (i.toGal ι (.inl v)).range ↔ g ∈ MulAction.stabilizer Gal(E/F) (realPlace ι E v) := by
  constructor
  · rintro ⟨d,rfl⟩
    obtain ⟨σ,rfl⟩ := QuotientGroup.mk_surjective d
    rw [i.toGal_infinite]
    exact realRestrict_mem_stabilizer ι E v σ
  intro hg
  by_cases h : g = 1
  · rw [h]; exact Subgroup.one_mem _
  obtain ⟨hc,_,hr⟩ := isComplex_and_isReal_of_ne_one ι E v hg h
  refine ⟨QuotientGroup.mk (closureConj v hr), ?_⟩
  rw [i.toGal_infinite]
  exact (isConj_embedding_mk (isConj_realRestrict_closureConj ι E v hr)).ext hc

theorem proj_smul (v : Place F) (d : (i.atPlace ι v).Quot) (a : A) :
    proj ι i v (i.incl ι v d • a) = i.incl ι v d • proj ι i v a := by
  cases v with
  | inl v =>
    let w := realPlace ι E v
    let t : MulAction.stabilizer Gal(E/F) w := ⟨i.toGal ι (.inl v) d,
      (arch_range ι i v _).mp ⟨d,rfl⟩⟩
    exact (congrArg (infiniteLocalEmbedding F w).hom
      (Rep.hom_comm_apply (infiniteLocalProjection F w) t a)).trans
        (Rep.hom_comm_apply (infiniteLocalEmbedding F w) t _)
  | inr v =>
    let w := (i.finiteAbove ι v).val
    let t := i.finiteDecomposition ι v d
    change proj ι i (.inr v) ((relativeIdeleRepresentation F E).ρ (i.toGal ι (.inr v) d) a) =
      (relativeIdeleRepresentation F E).ρ (i.toGal ι (.inr v) d) (proj ι i (.inr v) a)
    rw [← i.finiteDecomposition_spec ι v d]
    exact (congrArg (ideleLocalEmbedding v w).hom
      (Rep.hom_comm_apply (ideleLocalProjection v w) t a)).trans
        (Rep.hom_comm_apply (ideleLocalEmbedding v w) t _)

private theorem outside (v : Place F) (g : Q) (h : g ∉ (i.incl ι v).range) :
    i.galEquiv g ∉ (i.toGal ι v).range := by
  rintro ⟨d,hd⟩
  exact h ⟨d,i.galEquiv.injective hd⟩

theorem proj_other (v u : Place F) (g : Q) (h : v = u → g ∉ (i.incl ι v).range)
    (a : A) : proj ι i v (g • proj ι i u a) = 0 := by
  cases v with
  | inl v =>
    let w := realPlace ι E v
    suffices ideleInfiniteCoordinate w (relativeIdeleAut F E (i.galEquiv g)
        (proj ι i u a).toMul) = 1 by
      exact congrArg Additive.ofMul ((congrArg (IdeleGroup.ofCompletion (𝓞 E) E w) this).trans
        (map_one _))
    cases u with
    | inl u =>
      have hn : infinitePlaceEquiv (i.galEquiv g).toRingEquiv w ≠ realPlace ι E u := by
        intro he
        have hv : v = u := by
          rw [← comap_realPlace_algebraMap ι E v, ← comap_realPlace_algebraMap ι E u,
            ← he, comap_infinitePlaceEquiv]
        subst u
        exact outside ι i _ g (h rfl) ((arch_range ι i _ _).mpr
          ((infinitePlaceEquiv_eq_self_iff _ _).mp he))
      exact ideleInfiniteCoordinate_relativeIdeleAut_ofCompletion_of_ne _ hn _
    | inr u =>
      exact (ideleInfinite_eq_one_iff _).mp
        (relativeIdeleAut_mem_ideleInfiniteTrivial (i.galEquiv g) rfl) w
  | inr v =>
    let w := (i.finiteAbove ι v).val
    suffices ideleCoordinate w (relativeIdeleAut F E (i.galEquiv g)
        (proj ι i u a).toMul) = 1 by
      exact congrArg Additive.ofMul ((congrArg (IdeleGroup.ofAdicCompletion (𝓞 E) E w) this).trans
        (map_one _))
    cases u with
    | inl u =>
      apply Units.ext
      rw [ideleCoordinate_val, relativeIdeleAut_finite_eq_one _ rfl]
      rfl
    | inr u =>
      have hn : finitePlaceEquiv (i.galEquiv g).toRingEquiv w ≠ (i.finiteAbove ι u).val := by
        by_cases hv : v = u
        · subst u
          have ho := outside ι i _ g (h rfl)
          rw [i.toGal_range, mem_range_decompositionHom_iff] at ho
          exact ho
        exact finitePlaceEquiv_ne_of_base_ne u v _ _ hv _
      exact ideleCoordinate_relativeIdeleAut_ofAdicCompletion_of_ne _ _ _ hn _
/-- The sum of the translated one-coordinate projections over a base place. -/
def component (v : Place F) (a : A) : A :=
  ∑ w : i.Above ι v, translated (i.tateSection ι v) (proj ι i v) w a

theorem component_smul (v : Place F) (q : Q) (a : A) :
    component ι i v (q • a) = q • component ι i v a := by
  simp only [component, translated_smul _ _ (proj_smul ι i v), Finset.smul_sum]
  exact (Equiv.sum_comp (MulAction.toPerm q⁻¹) (fun w =>
    q • translated (i.tateSection ι v) (proj ι i v) w a))

theorem proj_component (v u : Place F) (a : A) :
    proj ι i v (component ι i u a) = if v = u then proj ι i v a else 0 := by
  rw [component, map_sum]
  by_cases hv : v = u
  · subst u
    rw [ite_eq_left rfl, Finset.sum_eq_single (QuotientGroup.mk (1 : Q))]
    · rw [translated_apply, TateSection.one, inv_one, one_smul, one_smul, proj_proj]
    · intro w _ hw
      rw [translated_apply]
      apply proj_other
      intro _ hg
      apply hw
      rw [← (i.tateSection ι v).proj w, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
      exact hg
    · simp
  rw [ite_eq_right hv]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [translated_apply]
  exact proj_other ι i _ _ _ (fun h => (hv h).elim) _

/-- The block representation at a base place, with finite and infinite indices swapped
relative to `ideleBlock`. -/
abbrev block (v : Place F) := ideleBlock (fun u => (i.finiteAbove ι u).val)
  (realPlace ι E) v.swap

abbrev integral (v : Place F) := ideleIntegralBlock (fun u => (i.finiteAbove ι u).val)
  (realPlace ι E) v.swap

abbrev inc (v : Place F) := ideleIntegralBlockInclusion (fun u => (i.finiteAbove ι u).val)
  (realPlace ι E) v.swap

abbrev pr (v : Place F) := ideleBlockProjection (fun u => (i.finiteAbove ι u).val)
  (realPlace ι E) v.swap

/-- The additive restricted product description indexed by `Place F`. -/
theorem restricted : Cohomology.IsRestrictedProduct (pr ι i) (inc ι i) := by
  have h := isRestrictedProduct_ideleBlock (fun u => (i.finiteAbove ι u).val)
    (realPlace ι E) (comap_realPlace_algebraMap ι E)
  refine ⟨fun v => h.injective v.swap, ?_, ?_, ?_⟩
  · intro a ha
    exact h.eq_zero a (fun v => by cases v with
      | inl v => exact ha (.inr v)
      | inr v => exact ha (.inl v))
  · intro a
    exact (h.finite a).preimage (Equiv.sumComm _ _).injective.injOn
  intro p hp
  let p' : ∀ v, ideleBlock (fun u => (i.finiteAbove ι u).val) (realPlace ι E) v :=
    fun v => match v with | .inl u => p (.inr u) | .inr u => p (.inl u)
  obtain ⟨a,ha⟩ := h.exists_eq p' (by
    refine (hp.image Sum.swap).subset ?_
    rintro (u|u) hu
    · exact ⟨.inr u,hu,rfl⟩
    · exact ⟨.inl u,hu,rfl⟩)
  refine ⟨a, ?_⟩
  rintro (u|u)
  · exact ha (.inr u)
  · exact ha (.inl u)

theorem pr_ext {a b : A} (h : ∀ v, (pr ι i v).hom a = (pr ι i v).hom b) : a = b := by
  apply sub_eq_zero.mp
  apply (restricted ι i).eq_zero
  intro v
  rw [map_sub, h, sub_self]

theorem pr_smul (v : Place F) (g : Q) (a : A) : (pr ι i v).hom (g • a) =
    (block ι i v).ρ (i.galEquiv g) ((pr ι i v).hom a) :=
  Rep.hom_comm_apply (pr ι i v) (i.galEquiv g) a

theorem pr_eq (v : Place F) {a b : A} : (pr ι i v).hom a = (pr ι i v).hom b ↔
    ∀ g : Q, proj ι i v (g • a) = proj ι i v (g • b) := by
  constructor
  · intro h g
    cases v with
    | inl v =>
      exact congrArg (infiniteLocalEmbedding F (realPlace ι E v)).hom
        (congrArg (fun f => f.1 (i.galEquiv g)) h)
    | inr v =>
      exact congrArg (ideleLocalEmbedding v (i.finiteAbove ι v).val).hom
        (congrArg (fun f => f.1 (i.galEquiv g)) h)
  intro h
  cases v with
  | inl v =>
    apply Subtype.ext
    funext σ
    obtain ⟨g,rfl⟩ := i.galEquiv.surjective σ
    let w := realPlace ι E v
    have e := congrArg (fun x : A => ideleInfiniteCoordinate w x.toMul) (h g)
    change ideleInfiniteCoordinate w (IdeleGroup.ofCompletion _ E w (ideleInfiniteCoordinate w (g • a).toMul)) =
      ideleInfiniteCoordinate w (IdeleGroup.ofCompletion _ E w (ideleInfiniteCoordinate w (g • b).toMul)) at e
    rw [ideleInfiniteCoordinate_ofCompletion_self, ideleInfiniteCoordinate_ofCompletion_self] at e
    exact congrArg Additive.ofMul e
  | inr v =>
    apply Subtype.ext
    funext σ
    obtain ⟨g,rfl⟩ := i.galEquiv.surjective σ
    let w := (i.finiteAbove ι v).val
    have e := congrArg (fun x : A => ideleCoordinate w x.toMul) (h g)
    change ideleCoordinate w (IdeleGroup.ofAdicCompletion _ E w (ideleCoordinate w (g • a).toMul)) =
      ideleCoordinate w (IdeleGroup.ofAdicCompletion _ E w (ideleCoordinate w (g • b).toMul)) at e
    rw [ideleCoordinate_ofAdicCompletion_self, ideleCoordinate_ofAdicCompletion_self] at e
    exact congrArg Additive.ofMul e

theorem pr_component (v u : Place F) (a : A) :
    (pr ι i v).hom (component ι i u a) = if v = u then (pr ι i v).hom a else 0 := by
  split <;> rename_i h
  · apply (pr_eq ι i v).mpr
    intro g
    rw [← component_smul, proj_component, ite_eq_left h]
  rw [← map_zero (pr ι i v).hom]
  apply (pr_eq ι i v).mpr
  intro g
  rw [← component_smul, proj_component, ite_eq_right h, smul_zero, map_zero]

end Langlands.Endoscopy.Rigid.Global.TateLattice
