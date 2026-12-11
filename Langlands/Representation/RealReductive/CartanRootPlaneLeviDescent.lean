import Langlands.Representation.RealReductive.CartanLeviRoots
import Langlands.Representation.RealReductive.CompactCartanRootPlane
import Langlands.Representation.RealReductive.EllipticCartanIdentityComponentRoots
import Langlands.Representation.RealReductive.ThetaStableCartanRootDecomposition
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Descent of a noncompact imaginary root plane to the zero Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open RealReductiveGroup
open private imaginaryRootPlane_bracket
  from Langlands.Representation.RealReductive.CompactCartanRootPlane

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : ParabolicPair R) {h : LieSubalgebra ℝ R.lieAlgebra}
  (hh : R.IsThetaStableCartan h)
  (hSplit : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "M" => Q.zeroLevi
local notation "M₁" => Q.zeroLevi.identityComponent
local notation "t" => Q.zeroLeviCartan Langlands.RealReductive.zeroLeviLieAlgebra h
local notation "t₁" => Q.zeroLevi.identityComponentCartan t
local notation "e" => Q.zeroLevi.cartanEquivFromIdentityComponent t
local notation "i" => Q.zeroLeviCartanInclusion Langlands.RealReductive.zeroLeviLieAlgebra hh hSplit

/-- Restriction of an ambient Cartan form to the compact Cartan of the
identity component of the attached zero Levi. -/
def zeroLeviIdentityCartanRootRestriction (α : h →ₗ[ℝ] ℂ) : t₁ →ₗ[ℝ] ℂ :=
  (α.comp i).comp (e).toLinearEquiv.toLinearMap

/-- The compact Cartan, the restricted root and its normalized noncompact plane
in the identity component of the attached zero Levi. -/
theorem noncompactCartanRootPlane_zeroLeviIdentity
    {α : h →ₗ[ℝ] ℂ} {T : h} {U V : R.lieAlgebra}
    (hα : R.IsImaginaryCartanRoot h α) (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hbr : ⁅U, V⁆ = (T : R.lieAlgebra)) :
    (M₁).IsCompactCartan t₁ ∧ (M₁).IsRoot t₁ (Q.zeroLeviIdentityCartanRootRestriction hh hSplit α) ∧
      ∃ (T₁ : t₁) (U₁ V₁ : (M₁).lieAlgebra),
        i (e T₁) = T ∧
        (M₁).IsNoncompactCartanRootPlane (Q.zeroLeviIdentityCartanRootRestriction hh hSplit α) U₁ V₁ ∧
        (Q.zeroLeviIdentityCartanRootRestriction hh hSplit α T₁).im = 1 ∧
        ⁅U₁, V₁⁆ = (T₁ : (M₁).lieAlgebra) := by
  let β := Q.zeroLeviIdentityCartanRootRestriction hh hSplit α
  have ht := Q.zeroLeviCartan_isCompactCartan Langlands.RealReductive.zeroLeviLieAlgebra hh hSplit
  have ht₁ := (M).isCompactCartan_identityComponentCartan t ht
  have hroot := Q.isCartanRoot_restriction Langlands.RealReductive.zeroLeviLieAlgebra hh hSplit hα
  have hroot' : (M).IsRoot t (α.comp i) := by
    refine ⟨hroot.1, ?_⟩
    have heq : (M).rootSpace t (α.comp i) = (M).cartanRootSpace t (α.comp i) := by
      ext Y
      rw [mem_rootSpace, mem_cartanRootSpace]
    rw [heq]
    exact hroot.2
  refine ⟨ht₁, ((M).isRoot_identityComponentCartan_iff t (α.comp i)).mpr hroot', ?_⟩
  obtain ⟨hU, hV, hU0, hrot, _⟩ := hUV
  have hTd : R.daggerLie (T : R.lieAlgebra) = -(T : R.lieAlgebra) := by
    have hUd : R.daggerLie U = U := Subtype.ext (R.mem_pSpace.mp hU)
    have hVd : R.daggerLie V = V := Subtype.ext (R.mem_pSpace.mp hV)
    rw [← hbr, R.daggerLie_lie, hUd, hVd, ← lie_skew]
  obtain ⟨T₀, hT₀⟩ := Q.exists_zeroLeviCartanInclusion_eq Langlands.RealReductive.zeroLeviLieAlgebra hh hSplit T
    (R.mem_realKAlgebra.mpr (congrArg Subtype.val hTd))
  have hz (X : h) (hX : (X : R.lieAlgebra) ∈ R.pSpace) : (α X).im = 0 :=
    cartanRoot_im_eq_zero_of_mem_pSpace hh hα.1 X hX
  have hmem {X Y : R.lieAlgebra} (hXY : ⁅(T : R.lieAlgebra), Y⁆ = X)
      (hc : ∀ Z : h, (Z : R.lieAlgebra) ∈ R.pSpace → ⁅(Z : R.lieAlgebra), X⁆ = 0) :
      X ∈ Q.zeroLeviLieAlgebra := by
    apply (Q.mem_zeroLeviLieAlgebra X).mpr
    rw [hSplit]
    rintro _ ⟨Z, ⟨hZ, hp⟩, rfl⟩
    have hXZ := congrArg Subtype.val (hc ⟨Z, hZ⟩ hp)
    change (Z : A) * (X : A) - (X : A) * (Z : A) = 0 at hXZ
    refine ⟨(sub_eq_zero.mp hXZ).symm, ?_⟩
    have htrace := R.lieAlgebraTraceForm_lie_left T Y Z
    rw [hXY, RealReductiveGroup.lie_eq_zero_of_isCartanSubalgebra hh.1 T.property hZ,
      map_zero, neg_zero] at htrace
    change traceForm (X : A) (Z : A) = 0
    simpa only [RealReductiveGroup.lieAlgebraTraceForm_apply, regularTrace_apply, traceForm]
      using htrace
  have hUm : U ∈ Q.zeroLeviLieAlgebra :=
    hmem (by rw [(hrot T).2, hT, one_smul])
      (fun Z hZ => by rw [(hrot Z).1, hz Z hZ, neg_zero, zero_smul])
  have hVm : V ∈ Q.zeroLeviLieAlgebra :=
    hmem (Y := -U) (by rw [lie_neg, (hrot T).1, hT, neg_smul, one_smul, neg_neg])
      (fun Z hZ => by rw [(hrot Z).2, hz Z hZ, zero_smul])
  let f := Q.zeroLeviLieHomInclusion Langlands.RealReductive.zeroLeviLieAlgebra
  let g := (M).identityComponentLieAlgEquiv
  let j := f.comp g.toLieHom
  have hj : Function.Injective j :=
    (Q.zeroLeviLieInclusion_injective Langlands.RealReductive.zeroLeviLieAlgebra).comp g.injective
  let T₁ := (e).symm T₀
  let U₁ := g.symm (Q.zeroLeviLieEquiv Langlands.RealReductive.zeroLeviLieAlgebra ⟨U, hUm⟩)
  let V₁ := g.symm (Q.zeroLeviLieEquiv Langlands.RealReductive.zeroLeviLieAlgebra ⟨V, hVm⟩)
  have hju : j U₁ = U := by
    apply Subtype.ext
    change (f (g U₁) : A) = _
    rw [g.apply_symm_apply, coe_zeroLeviLieInclusion, coe_zeroLeviLieEquiv]
  have hjv : j V₁ = V := by
    apply Subtype.ext
    change (f (g V₁) : A) = _
    rw [g.apply_symm_apply, coe_zeroLeviLieInclusion, coe_zeroLeviLieEquiv]
  have hjt (X : t₁) : j (X : (M₁).lieAlgebra) = (i (e X) : R.lieAlgebra) := rfl
  have hT₁ : i (e T₁) = T := by rw [(e).apply_symm_apply, hT₀]
  have hbr₁ : ⁅U₁, V₁⁆ = (T₁ : (M₁).lieAlgebra) := by
    apply hj
    rw [LieHom.map_lie, hju, hjv, hjt, hT₁]
    exact hbr
  have hrot₁ (X : t₁) :
      ⁅(X : (M₁).lieAlgebra), U₁⁆ = -(β X).im • V₁ ∧
        ⁅(X : (M₁).lieAlgebra), V₁⁆ = (β X).im • U₁ := by
    constructor <;> apply hj <;> rw [LieHom.map_lie, map_smul, hjt, hju, hjv]
    · exact (hrot (i (e X))).1
    · exact (hrot (i (e X))).2
  have hU₁ : U₁ ∈ (M₁).pSpace := (M₁).mem_pSpace.mpr (R.mem_pSpace.mp hU)
  have hV₁ : V₁ ∈ (M₁).pSpace := (M₁).mem_pSpace.mpr (R.mem_pSpace.mp hV)
  have hU₁0 : U₁ ≠ 0 := by
    intro he
    rw [he, map_zero] at hju
    exact hU0 hju.symm
  refine ⟨T₁, U₁, V₁, hT₁,
    ⟨hU₁, hV₁, hU₁0, hrot₁, imaginaryRootPlane_bracket M₁ ht₁.1 β hrot₁⟩, ?_, hbr₁⟩
  change (α (i (e T₁))).im = 1
  rwa [hT₁]

end Langlands.RealReductive.ParabolicPair
