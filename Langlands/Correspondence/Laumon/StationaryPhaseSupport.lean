import Langlands.Correspondence.Laumon.StationaryPhase
import Langlands.Correspondence.Laumon.LocalTermsBounds
import Langlands.Correspondence.Laumon.NearbyStalkInertia
import Langlands.Correspondence.Laumon.PerverseLisseOpenProof
import WeilConjectures.TraceFormula.Specialization.SliceSupport

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace CategoryTheory.Limits.Fan.IsLimit

/-- A limit fan on a subfamily remains a limit after adjoining zero factors. -/
def of_isZero_outside_range {C I J : Type*} [Category C] {F : I → C} {P : C}
    (π : ∀ i, P ⟶ F i) (e : J → I) (h : IsLimit (Fan.mk P (fun j ↦ π (e j))))
    (hzero : ∀ i ∉ Set.range e, IsZero (F i)) : IsLimit (Fan.mk P π) := by
  refine Fan.IsLimit.mk _ (fun s ↦ Fan.IsLimit.lift h (fun j ↦ s.proj (e j))) ?_ ?_
  · intro s i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact Fan.IsLimit.fac h (fun j ↦ s.proj (e j)) j
    · exact (hzero i hi).eq_of_tgt _ _
  · intro s m hm
    apply Fan.IsLimit.hom_ext h
    intro j
    exact (hm (e j)).trans (Fan.IsLimit.fac h (fun j ↦ s.proj (e j)) j).symm

end CategoryTheory.Limits.Fan.IsLimit

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

local notation "A" => Over.left (fourierLine k)
local notation "Dₛ" => fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
local notation "P" => Spec (CommRingCat.of (strictResidueRing k))

/-- The opens on the special fibre at infinity increase with the source opens. -/
theorem monotone_infiniteFourierLisseSpecialOpen : Monotone (infiniteFourierLisseSpecialOpen k) := by
  intro U V hUV x hx
  change (infiniteFourierSpecialToSource k) x ∈ Set.range (U.ι ≫ (fourierDualChart k).left).base at hx
  change (infiniteFourierSpecialToSource k) x ∈ Set.range (V.ι ≫ (fourierDualChart k).left).base
  obtain ⟨y, hy⟩ := hx
  exact ⟨⟨y.1, hUV y.2⟩, hy⟩

private def infiniteFourierSingularPointsInclusion {U V : Scheme.Opens A} (h : U ≤ V) :
    infiniteFourierSingularPoints k V → infiniteFourierSingularPoints k U :=
  fun x ↦ ⟨x.1, x.2.1, fun y hy ↦ x.2.2 y (monotone_infiniteFourierLisseSpecialOpen h hy)⟩

private theorem range_subset_infiniteFourierLisseSpecialOpen {U V : Scheme.Opens A} (h : U ≤ V)
    (x : infiniteFourierSingularPoints k U)
    (hx : x ∉ Set.range (infiniteFourierSingularPointsInclusion h)) :
    Set.range x.1.base ⊆ Set.range (infiniteFourierLisseSpecialOpen k V).ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro z ⟨y, rfl⟩
  by_contra hy
  apply hx
  refine ⟨⟨x.1, x.2.1, fun y' ↦ ?_⟩, Subtype.ext rfl⟩
  let uniq := @PrimeSpectrum.instUnique _ (isField_strictResidueRing (k := k)).toField
  have heq : y' = y := (uniq.uniq y').trans (uniq.uniq y).symm
  rw [heq]
  exact hy

section Derived

set_option maxHeartbeats 32000

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "𝒟[" X "]" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private theorem isZero_infiniteFourierStalk_outside_range {U V : Scheme.Opens A} (h : U ≤ V)
    (B : 𝒟[Dₛ]) (hB : IsZero (L(((infiniteFourierLisseSpecialOpen k V).ι)^*⟦Λ⟧).obj B))
    (x : infiniteFourierSingularPoints k U)
    (hx : x ∉ Set.range (infiniteFourierSingularPointsInclusion h)) :
    IsZero (L((x.1)^*⟦Λ⟧).obj B) :=
  isZero_leftDerivedUpperStar_of_range_subset Λ x.1 (infiniteFourierLisseSpecialOpen k V).ι
    (range_subset_infiniteFourierLisseSpecialOpen h x hx) hB

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private def isLimit_stalkFan_of_le {U V : Scheme.Opens A} (h : U ≤ V)
    {B : 𝒟[Dₛ]} {Q : 𝒟[P]}
    (π : ∀ (x : P ⟶ Dₛ), x ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k →
      (Q ⟶ L((x)^*⟦Λ⟧).obj B))
    (hB : IsZero (L(((infiniteFourierLisseSpecialOpen k V).ι)^*⟦Λ⟧).obj B))
    (hFan : IsLimit (Fan.mk Q (fun x : infiniteFourierSingularPoints k V ↦ π x.1 x.2.1))) :
    IsLimit (Fan.mk Q (fun x : infiniteFourierSingularPoints k U ↦ π x.1 x.2.1)) := by
  refine Fan.IsLimit.of_isZero_outside_range _ (infiniteFourierSingularPointsInclusion h) ?_ ?_
  · exact hFan
  · exact isZero_infiniteFourierStalk_outside_range ℓ h B hB

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private theorem isAdicLisseSheaf_upperStar_sup {X : Scheme.{u}} {F : AdicSheaf ℓ X}
    {U V : X.Opens} (hU : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj F))
    (hV : IsAdicLisseSheaf ((V.ι)^*ᵃ[ℓ].obj F)) :
    IsAdicLisseSheaf (((U ⊔ V).ι)^*ᵃ[ℓ].obj F) := by
  apply isAdicLisseSheaf_upperStar_ι_of_forall
  intro z hz
  obtain hz | hz := hz
  · exact ⟨U, hz, hU⟩
  · exact ⟨V, hz, hV⟩

private theorem isZero_infiniteFourierLisseSpecialOpen
    (hA : InfiniteFourierChartAcyclicityStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (K : Dᵇc(A)⟦Λ⟧)
    (U : Scheme.Opens A)
    (hU : ∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ A K n))) :
    IsZero (L(((infiniteFourierLisseSpecialOpen k U).ι)^*⟦Λ⟧).obj
      (infiniteFourierChartVanishingCycles ℓ ψ K)) :=
  ((hA k).2 ℓ ψ hψ K).2 U hU

/-- The fan of restrictions of generic monodromy to the stalks outside a source open. -/
def infiniteFourierStalkFan (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc(A)⟦Λ⟧)
    (U : Scheme.Opens A) : Fan
      (fun x : infiniteFourierSingularPoints k U ↦
        L((x.1)^*⟦Λ⟧).obj (infiniteFourierChartVanishingCycles ℓ ψ K)) :=
  Fan.mk
    (L((finiteFourierTargetPoint k)^*⟦Λ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K))
    (fun x ↦ infiniteFourierStalkRestriction ℓ ψ K x.1 x.2.1)

private theorem nonempty_isLimit_infiniteFourierStalkFan_of_le
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc(A)⟦Λ⟧)
    {U V : Scheme.Opens A} (h : U ≤ V)
    (hB : IsZero (L(((infiniteFourierLisseSpecialOpen k V).ι)^*⟦Λ⟧).obj
      (infiniteFourierChartVanishingCycles ℓ ψ K)))
    (hFan : Nonempty (IsLimit (infiniteFourierStalkFan ℓ ψ K V))) :
    Nonempty (IsLimit (infiniteFourierStalkFan ℓ ψ K U)) := by
  obtain ⟨hFan⟩ := hFan
  unfold infiniteFourierStalkFan at hFan ⊢
  refine ⟨isLimit_stalkFan_of_le ℓ h (B := infiniteFourierChartVanishingCycles ℓ ψ K)
    (Q := L((finiteFourierTargetPoint k)^*⟦Λ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K))
    (infiniteFourierStalkRestriction ℓ ψ K) ?_ ?_⟩
  · exact hB
  · exact hFan

/-- Vanishing on lisse opens extends the stalk product from nonempty lisse opens to all lisse
opens. -/
theorem infiniteFourier_support_of_nonempty_lisseOpens
    (hA : InfiniteFourierChartAcyclicityStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (K : Dᵇc(A)⟦Λ⟧)
    (hFan : ∀ V : Scheme.Opens A, Nonempty V →
      (∀ n : ℤ, IsAdicLisseSheaf ((V.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ A K n))) →
      Nonempty (IsLimit (infiniteFourierStalkFan ℓ ψ K V)))
    (U : Scheme.Opens A)
    (hU : ∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ A K n))) :
    IsZero (L(((infiniteFourierLisseSpecialOpen k U).ι)^*⟦Λ⟧).obj
      (infiniteFourierChartVanishingCycles ℓ ψ K)) ∧
      Nonempty (IsLimit (infiniteFourierStalkFan ℓ ψ K U)) := by
  refine ⟨isZero_infiniteFourierLisseSpecialOpen ℓ hA ψ hψ K U hU, ?_⟩
  have : IsIntegral A := fourierLine_isIntegral k
  have : IsNoetherian A := isNoetherian_left (fourierLine k)
  have hL := exists_isAdicLisseSheaf_curveCohomologySheaf ℓ A
    (by with_reducible_and_instances exact K)
  obtain ⟨V, ⟨v⟩, hV⟩ := hL
  have hW n := isAdicLisseSheaf_upperStar_sup ℓ (hU n) (hV n)
  have hVW : V ≤ U ⊔ V := le_sup_right
  exact nonempty_isLimit_infiniteFourierStalkFan_of_le ℓ ψ K le_sup_left
    (isZero_infiniteFourierLisseSpecialOpen ℓ hA ψ hψ K (U ⊔ V) hW)
    (hFan (U ⊔ V) ⟨⟨v.1, hVW v.2⟩⟩ hW)

end Derived

/-- If the stalk fan is a product for nonempty lisse opens, chart acyclicity gives both open
vanishing and the product for every lisse open. -/
def InfiniteFourierSupportReductionStatement : Prop :=
  InfiniteFourierChartAcyclicityStatement.{u} →
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)],
    let Λ := Profinite.padicAlgClRingObj ℓ
    ∀ (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ (K : Dᵇc((fourierLine k).left)⟦Λ⟧),
      (∀ V : (fourierLine k).left.Opens, Nonempty V →
        (∀ n : ℤ, IsAdicLisseSheaf ((V.ι)^*ᵃ[ℓ].obj
          (curveCohomologySheaf ℓ (fourierLine k).left K n))) →
        Nonempty (IsLimit (infiniteFourierStalkFan ℓ ψ K V))) →
      ∀ U : (fourierLine k).left.Opens,
        (∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj
          (curveCohomologySheaf ℓ (fourierLine k).left K n))) →
        IsZero (L(((infiniteFourierLisseSpecialOpen k U).ι)^*⟦Λ⟧).obj
          (infiniteFourierChartVanishingCycles ℓ ψ K)) ∧
        Nonempty (IsLimit (infiniteFourierStalkFan ℓ ψ K U))

theorem infiniteFourierSupportReduction : InfiniteFourierSupportReductionStatement.{u} := by
  intro hA k _ _ ℓ _ _ Λ ψ hψ K hFan U hU
  exact infiniteFourier_support_of_nonempty_lisseOpens ℓ hA ψ hψ K hFan U hU

end Langlands.Henniart.Laumon
