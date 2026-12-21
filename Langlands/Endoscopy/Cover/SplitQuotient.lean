import Langlands.GroupTheory.ExtensionPullback
import Mathlib.Topology.Algebra.Group.Extension
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Quotienting a central cover by a lifted normal subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s

variable {K : Type u} {A : Type v} {H : Type w} {U : Type r} {G : Type s}
  [Group K] [Group A] [Group H] [Group U] [Group G]
  (D : GroupExtension K A H) (R : GroupExtension U H G)
  (i : U →* A) [i.range.Normal]

/-- The group of the descended extension, with the quotient topology when given. -/
abbrev SplitQuotient := A ⧸ i.range

/-- Projection descended along a normal lift of the relation subgroup. -/
def splitProjection (hi : D.rightHom.comp i = R.inl) : SplitQuotient i →* G :=
  QuotientGroup.lift i.range (R.rightHom.comp D.rightHom) (by
    rintro _ ⟨u, rfl⟩
    change R.rightHom (D.rightHom (i u)) = 1
    rw [show D.rightHom (i u) = R.inl u from DFunLike.congr_fun hi u]
    exact R.rightHom_inl u)

/-- Killing the lifted relation preserves the kernel and changes the base from
`H` to `G`. -/
def splitQuotientExtension (hi : D.rightHom.comp i = R.inl) :
    GroupExtension K (SplitQuotient i) G where
  inl := (QuotientGroup.mk' i.range).comp D.inl
  rightHom := splitProjection D R i hi
  inl_injective := by
    apply (injective_iff_map_eq_one _).2
    intro k hk
    have hk' : D.inl k ∈ i.range := (QuotientGroup.eq_one_iff _).mp hk
    obtain ⟨u,hu⟩ := hk'
    have he : u = 1 := R.inl_injective (by
      rw [← hi, MonoidHom.comp_apply, hu, D.rightHom_inl, map_one])
    exact D.inl_injective (by rw [← hu, he, map_one, map_one])
  rightHom_surjective := by
    intro g
    obtain ⟨h,rfl⟩ := R.rightHom_surjective g
    obtain ⟨a,rfl⟩ := D.rightHom_surjective h
    exact ⟨QuotientGroup.mk' i.range a, rfl⟩
  range_inl_eq_ker_rightHom := by
    apply Subgroup.ext
    intro z
    constructor
    · rintro ⟨k,rfl⟩
      change R.rightHom (D.rightHom (D.inl k)) = 1
      rw [D.rightHom_inl, map_one]
    · obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective i.range z
      intro ha
      have hm : D.rightHom a ∈ R.inl.range := by
        rw [R.range_inl_eq_ker_rightHom]
        exact ha
      obtain ⟨u,hu⟩ := hm
      have hk : a * (i u)⁻¹ ∈ D.inl.range := by
        rw [D.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
          show D.rightHom (i u) = R.inl u from DFunLike.congr_fun hi u, hu, mul_inv_cancel]
      obtain ⟨k,hk⟩ := hk
      have he : QuotientGroup.mk' i.range (i u) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
      refine ⟨k, ?_⟩
      rw [MonoidHom.comp_apply, hk, map_mul, map_inv, he, inv_one, mul_one]

/-- The original extension maps canonically to the pullback of its descent. -/
def recoverCover (hi : D.rightHom.comp i = R.inl) :
    A →* Pullback (splitProjection D R i hi) R.rightHom :=
  pullbackLift _ _ (QuotientGroup.mk' i.range) D.rightHom rfl

/-- The quotient step of Construction 2.3.3 and the pullback in Proposition 2.4.2
for a central topological extension and a normal lift of the kernel. -/
def SplitQuotientStatement : Prop :=
  ∀ (K : Type u) (A : Type v) (H : Type w) (U : Type r) (G : Type s)
    [Group K] [Group A] [Group H] [Group U] [Group G]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace H]
    [TopologicalSpace U] [TopologicalSpace G]
    [IsTopologicalGroup A] [T2Space A] [T2Space H] [LocallyCompactSpace A] [CompactSpace K]
    (D : GroupExtension K A H) (R : GroupExtension U H G)
    (_ : D.inl.range ≤ Subgroup.center A)
    (_ : TopologicalGroup.IsSES D.inl D.rightHom) (_ : TopologicalGroup.IsSES R.inl R.rightHom)
    (i : U →* A) [i.range.Normal] (hi : D.rightHom.comp i = R.inl) (_ : Continuous i),
    let E := splitQuotientExtension D R i hi
    IsTopologicalGroup (SplitQuotient i) ∧ T2Space (SplitQuotient i) ∧
    LocallyCompactSpace (SplitQuotient i) ∧ E.inl.range ≤ Subgroup.center _ ∧
    TopologicalGroup.IsSES E.inl E.rightHom ∧
    Function.Bijective (recoverCover D R i hi) ∧ IsOpenQuotientMap (recoverCover D R i hi)


end Langlands.Endoscopy.Cover
