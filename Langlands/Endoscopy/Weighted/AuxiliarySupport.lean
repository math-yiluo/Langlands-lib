import Langlands.Endoscopy.Weighted.RegularGeometry
import Langlands.Endoscopy.Weighted.UnitVanishingProof

/-! # Projection of translated auxiliary rows and exclusion of noncompact parameters -/

noncomputable section
open Topology Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

universe v w e k a b d s t u z r h l m o

variable {B : Tests.{a,b}} {C : Type t} [TopologicalSpace C] {D : Auxiliary B}
  {q : B.Index → C} {V : Set B.Index}

/-- Support can shrink under addition of translated terms. Every surviving
index still comes from an index of the original matching row. -/
theorem AuxiliaryRows.translated_preimage (R : AuxiliaryRows D q V) (j : R.m.regular)
    (c : D.C) {i : D.aux.Index} (hi : i ∈ (R.translatedRow j c).support) :
    ∃ y ∈ (R.m.coeff j).support, (R.z c).index y = i := by
  classical
  by_contra! hn
  apply Finsupp.mem_support_iff.mp hi
  rw [translatedRow, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun y hy => Finsupp.single_eq_of_ne (hn y hy).symm

theorem AuxiliaryRows.translated_class (R : AuxiliaryRows D q V) (j : R.m.regular)
    (c : D.C) {i : D.aux.Index} (hi : i ∈ (R.translatedRow j c).support) :
    R.p i = R.action c (R.d (q j.val)) := by
  obtain ⟨y, hy, rfl⟩ := R.translated_preimage j c hi
  rw [R.classes, R.matched j y hy]

section Compact

variable {H : Type h} [Group H] [TopologicalSpace H]
  {L : Type l} [Group L] [TopologicalSpace L] [T2Space L]

theorem compactElement_image (π : H →* L) (hπ : Continuous π)
    {x : H} (hx : IsCompactElement x) : IsCompactElement (π x) := by
  unfold IsCompactElement at *
  have h := hx.image hπ
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  intro y hy
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact ⟨x ^ n, subset_closure (Subgroup.zpow_mem_zpowers x n), map_zpow π x n⟩

omit [T2Space L] in
theorem compactElement_pullback (f : H →* L) (hf : IsClosedEmbedding f)
    {x : H} (hx : IsCompactElement (f x)) : IsCompactElement x := by
  unfold IsCompactElement at *
  refine (hf.isCompact_preimage hx).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isClosed_closure.preimage hf.continuous))
  intro y hy
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [Set.mem_preimage, map_zpow]
  exact subset_closure (Subgroup.zpow_mem_zpowers _ _)

/-- Realization of the ordinary twisted space with compact base point. -/
structure CompactOrigin {A : Tests.{a,b}} (R : Ordinary A) (H : Type h)
    [Group H] [TopologicalSpace H] where
  i : R.G →* H
  x : R.X → H
  compatible : TwistedRealization R.space i x
  compact : IsCompactElement (x R.point)

theorem CompactOrigin.of_mem [IsTopologicalGroup H] [T2Space H]
    {A : Tests.{a,b}} {R : Ordinary A} (O : CompactOrigin R H) (T : OrbitalTopology R)
    {g : R.G} {δ : R.X} (h : R.space.conj g δ ∈ R.coset) : IsCompactElement (O.x δ) := by
  let _ := T.topX
  have _ := T.t2
  obtain ⟨U, hK, ho⟩ := (unitTest A R T.space).1
  apply (realization_isCompactElement_conj_iff O.compatible g δ).mp
  obtain ⟨k, hk, he⟩ := h
  rw [← he]
  change IsCompactElement (O.x (R.space.left k R.point))
  rw [← ho]
  exact realization_unit_isCompactElement O.compatible U (ho.symm ▸ O.compact) (hK.symm ▸ hk)

end Compact

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {P : InducedRegular.{a,b,d,0,e,0} F} {j : P.L.rows.regular} {n : P.Y}
  {Γ : Type m} [Group Γ] [TopologicalSpace Γ] {γ : Γ}

namespace AuxiliaryArgument

/-- Project from the realization `H` of the auxiliary extension to geometric
points `L` of the endoscopic group. The Levi inclusion is a closed embedding.
Only orbital evaluations over the original matching row are needed. -/
structure Projection (A : AuxiliaryArgument.{e,a,b,d,t} P j n) (γ : Γ) where
  H : Type h
  [grp : Group H]
  [top : TopologicalSpace H]
  [tg : IsTopologicalGroup H]
  [t2 : T2Space H]
  L : Type l
  [grp' : Group L]
  [top' : TopologicalSpace L]
  [tg' : IsTopologicalGroup L]
  [t2' : T2Space L]
  origin : CompactOrigin (P.aux n).ordinary H
  π : H →* L
  continuous : Continuous π
  levi : Γ →* L
  closed : IsClosedEmbedding levi
  invariant : A.rows.Y → ConjClasses L
  central : ∀ c y, invariant (A.rows.action c y) = invariant y
  base : invariant (A.rows.d (A.p j.val)) = ConjClasses.mk (levi γ)
  T : OrbitalTopology (P.aux n).ordinary
  eval : ∀ c, ∀ y ∈ (A.rows.m.coeff A.index).support,
    let i := (A.rows.z c).index y
    ∃ δ S x, @IsUnitEvaluation.{a,b,e,0,0} F _ _ _ _ (P.aux n).aux (P.aux n).ordinary T.topX
      ((P.aux n).aux.eval i) δ S x ∧ ConjClasses.mk (π (origin.x δ)) = invariant (A.rows.p i)

attribute [instance] Projection.grp Projection.top Projection.tg Projection.t2
  Projection.grp' Projection.top' Projection.tg' Projection.t2'

omit [CharZero F] in
theorem Projection.misses {A : AuxiliaryArgument.{e,a,b,d,t} P j n}
    (Q : A.Projection γ) (hn : ¬ IsCompactElement γ) : A.Misses := by
  refine ⟨Q.T, fun c i hi => ?_⟩
  obtain ⟨y, hy, rfl⟩ := A.rows.translated_preimage A.index c hi
  obtain ⟨δ, S, x, he, hc⟩ := Q.eval c y hy
  refine ⟨δ, S, x, he, fun g hg => hn ?_⟩
  rw [A.rows.translated_class A.index c hi, Q.central] at hc
  obtain ⟨a, ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hc.trans Q.base))
  apply compactElement_pullback Q.levi Q.closed
  rw [← ha]
  exact isCompactElement_conj
    (compactElement_image Q.π Q.continuous (Q.origin.of_mem Q.T hg)) a

end AuxiliaryArgument

open CentralProjection ValuativeRel

/-- Apply the diagram compactness implication at each main representative.
For the auxiliary groups, apply the projection test before taking any average
or subtracting the proper elliptic terms. -/
theorem RegularGeometry.of_noncompact {E : Type} [Field E] [ValuativeRel E]
    {U : ModelField E} [CharZero U.F] {P : InducedRegular.{a,b,d,0,e,0} U.F}
    {j : P.L.rows.regular} {N : ℕ} {H : Type o} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] (O : CompactOrigin P.R H)
    (hd : ∀ i k, P.L.U.diagram k (P.L.q j.val) (P.L.p i) →
      IsCompactElement (O.x (P.L.incl (P.L.p i))) → IsCompactElement γ)
    (aux : ∀ n, ∃ A : AuxiliaryArgument.{e,a,b,d,t} P j n,
      Nonempty (AuxiliaryArgument.Projection.{e,a,b,d,t,h,l,m} A γ))
    (hn : ¬ IsCompactElement γ) :
    Nonempty (RegularGeometry.{v,w,e,k,a,b,d,s,t,u,z,r} U P j N) := by
  refine ⟨.excluded ?_ ?_⟩
  · intro i g hg
    obtain ⟨hδ, -, k, hk, -⟩ := (P.diagrams j).2 i
    rw [hδ] at hg
    exact hn (hd _ k hk (O.of_mem P.top hg))
  · intro n
    obtain ⟨A, ⟨Q⟩⟩ := aux n
    exact ⟨A, Q.misses hn⟩

end Langlands.Endoscopy.Weighted.Unramified
