import Langlands.AlgebraicGeometry.DerivedFiniteSupport
import Langlands.Correspondence.Laumon.DerivedStalkProduct
import Langlands.Correspondence.Laumon.StationaryPhaseSupportGeometry
import Langlands.Correspondence.Laumon.StationaryPhaseSupport

/-!
# The stationary-phase product from invertible exchange

Vanishing on the lisse open and invertibility of the comparison at infinity imply the limit
property of the prescribed stalk restrictions. The finite closed support statement applies on
nonempty opens, and vanishing extends the product to arbitrary lisse opens.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 25000

private def Fan.IsLimit.precomposeIso {C I : Type*} [Category C] {F : I → C}
    {Q Q' : C} (π : ∀ a, Q ⟶ F a) (e : Q' ≅ Q) (h : IsLimit (Fan.mk Q π)) :
    IsLimit (Fan.mk Q' fun a ↦ e.hom ≫ π a) :=
  h.ofIsoLimit ((Cone.ext e (fun ⟨_⟩ ↦ rfl)).symm)

section Schemes

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "𝒟[" X "]" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

private def restrictionFan {X Y P : Scheme.{u}} (c : X ⟶ Y) (t : P ⟶ Y)
    {I : Type u} (x : I → (P ⟶ X)) (hx : ∀ a, x a ≫ c = t) (B : 𝒟[X])
    {Q : 𝒟[Y]} (e : Q ⟶ R((c)_*⟦Λ⟧).obj B) :=
  Fan.mk (L((t)^*⟦Λ⟧).obj Q) fun a ↦
    L((t)^*⟦Λ⟧).map e ≫ (leftDerivedUpperStarCompOfEq Λ (hx a)).hom.app _ ≫
      L((x a)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ c).counit.app B)

private theorem isLimit_restrictionFan_of_disjoint_cover {X Y P V : Scheme.{u}}
    (c : X ⟶ Y) (t : P ⟶ Y) [IsIso t] (j : V ⟶ X) [QuasiCompact j]
    {I : Type u} [Finite I] (x : I → (P ⟶ X)) (hx : ∀ a, x a ≫ c = t)
    [∀ a, IsClosedImmersion (x a)]
    (hpair : Pairwise fun a b ↦ Disjoint (Set.range (x a).base) (Set.range (x b).base))
    (hdisj : ∀ a, Disjoint (Set.range j.base) (Set.range (x a).base))
    (hcov : ∀ z, z ∈ Set.range j.base ∨ ∃ a, z ∈ Set.range (x a).base)
    (B : 𝒟[X]) (hB : IsZero (L((j)^*⟦Λ⟧).obj B))
    {Q : 𝒟[Y]} (e : Q ⟶ R((c)_*⟦Λ⟧).obj B) (hE : IsIso e) :
    Nonempty (IsLimit (restrictionFan Λ c t x hx B e)) := by
  have : IsIso e := hE
  have hUnits := Langlands.AlgebraicGeometry.isLimit_derivedClosedSupportUnitFan Λ j x
    hpair hdisj hcov B hB
  let hPts := isLimit_derivedPointStalkFan Λ c t x hx B hUnits
  have h := Fan.IsLimit.precomposeIso (fun a ↦ (derivedPointStalkFan Λ c t x hx B).proj a)
    (L((t)^*⟦Λ⟧).mapIso (asIso e)) hPts
  exact ⟨h⟩

section Chart

variable {k : Type u} [Field k] [Finite k]

local notation "A" => Over.left (fourierLine k)
local notation "p" => infiniteFourierProjection k
local notation "b" => infiniteFourierTargetTrait k
local notation "Dₛ" => fourierChartSpecial p b
local notation "Sₛ" => strictChartSpecial (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "Ωₛ" => Spec (CommRingCat.of (strictResidueRing k))
local notation "t" => finiteFourierTargetPoint k
local notation "c" => infiniteFourierChartSpecialMap k

private theorem nonempty_isLimit_specialChartRestrictionFan
    (U : Scheme.Opens A) (hU : Nonempty U) (B : 𝒟[Dₛ])
    (hB : IsZero (L(((infiniteFourierLisseSpecialOpen k U).ι)^*⟦Λ⟧).obj B))
    {Q : 𝒟[Sₛ]} (e : Q ⟶ R((c)_*⟦Λ⟧).obj B) (hE : IsIso e) :
    Nonempty (IsLimit (restrictionFan Λ c t (fun a : infiniteFourierSingularPoints k U ↦ a.1)
      (fun a ↦ a.2.1) B e)) := by
  have hG := infiniteFourierSupportGeometry k U hU
  dsimp only [HasFiniteInfiniteFourierSupport] at hG
  obtain ⟨hFin, hQC, ht, hclosed, hpair, hdisj, hcov⟩ := hG
  let V := infiniteFourierLisseSpecialOpen k U
  let I := infiniteFourierSingularPoints k U
  let x := fun a : I ↦ a.1
  have h := @isLimit_restrictionFan_of_disjoint_cover Λ _ _ Dₛ Sₛ Ωₛ V.toScheme c t ht
    V.ι hQC I hFin x (fun a ↦ a.2.1) hclosed hpair hdisj hcov
  with_reducible_and_instances exact @h B hB Q e hE

end Chart

end Schemes

section Fourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "A" => Over.left (fourierLine k)

private theorem nonempty_isLimit_infiniteFourierStalkFan_of_nonempty
    (hA : InfiniteFourierChartAcyclicityStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (K : Dᵇc(A)⟦Λ⟧)
    (hE : IsIso (infiniteFourierExchange ℓ ψ K)) (U : Scheme.Opens A) (hU : Nonempty U)
    (hL : ∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ A K n))) :
    Nonempty (IsLimit (infiniteFourierStalkFan ℓ ψ K U)) := by
  have hB := ((hA k).2 ℓ ψ hψ K).2 U hL
  have hSpecial := @nonempty_isLimit_specialChartRestrictionFan Λ _ _ k _ _ U hU
  with_reducible_and_instances
    have h := @hSpecial (infiniteFourierChartVanishingCycles ℓ ψ K) hB
      (infiniteFourierTargetNearbyCycles ℓ ψ K) (infiniteFourierExchange ℓ ψ K) hE
    dsimp only [restrictionFan] at h
    dsimp only [infiniteFourierStalkFan, infiniteFourierStalkRestriction]
    exact h

/-- The lisse-open vanishing and the stalk product at Fourier infinity follow from chart
acyclicity and invertibility of the exchange to the special-fibre pushforward. -/
theorem infiniteFourier_support_of_isIso_exchange
    (hA : InfiniteFourierChartAcyclicityStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (K : Dᵇc(A)⟦Λ⟧)
    (hE : IsIso (infiniteFourierExchange ℓ ψ K)) (U : Scheme.Opens A)
    (hL : ∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ A K n))) :
    IsZero (L(((infiniteFourierLisseSpecialOpen k U).ι)^*⟦Λ⟧).obj
      (infiniteFourierChartVanishingCycles ℓ ψ K)) ∧
      Nonempty (IsLimit (infiniteFourierStalkFan ℓ ψ K U)) :=
  infiniteFourier_support_of_nonempty_lisseOpens ℓ hA ψ hψ K
    (fun V hV hLV ↦ nonempty_isLimit_infiniteFourierStalkFan_of_nonempty ℓ hA ψ hψ K hE V hV hLV)
    U hL

end Fourier

/-- The stalk product at Fourier infinity follows from chart acyclicity and invertibility of the
exchange to the special-fibre pushforward. -/
def InfiniteFourierStalkProductReductionStatement : Prop :=
  InfiniteFourierChartAcyclicityStatement.{u} →
    ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
      (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
      ∀ (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
        IsIso (infiniteFourierExchange ℓ ψ K) →
        ∀ (U : (fourierLine k).left.Opens),
          (∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj
            (curveCohomologySheaf ℓ (fourierLine k).left K n))) →
          IsZero (L(((infiniteFourierLisseSpecialOpen k U).ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
            (infiniteFourierChartVanishingCycles ℓ ψ K)) ∧
          Nonempty (IsLimit (infiniteFourierStalkFan ℓ ψ K U))

theorem infiniteFourierStalkProductReduction : InfiniteFourierStalkProductReductionStatement.{u} := by
  intro hA k _ _ ℓ _ _ ψ hψ K hE U hU
  exact infiniteFourier_support_of_isIso_exchange ℓ hA ψ hψ K hE U hU

end Langlands.Henniart.Laumon
