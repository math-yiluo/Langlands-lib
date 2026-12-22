import Langlands.Representation.RealReductive.CayleyChainIntegrality
import Langlands.Representation.RealReductive.CayleyWallDensity
import Langlands.Representation.RealReductive.CayleyLeviRotation

/-! # Compact regularity of a lifted wall parameter -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive TensorProduct
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
set_option maxHeartbeats 2100000

namespace ParabolicPair
variable (Q : ParabolicPair R)

/-- The only roots of the original Cartan whose restrictions can be singular
are real or imaginary. -/
def IsRegularOnComplexRoots (hh : R.IsThetaStableCartan h)
    (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (p : Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra h →ₗ[ℝ] ℂ) : Prop :=
  ∀ γ, R.IsCartanRoot h γ → Q.zeroLevi.rootPairing (Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra h)
    p (γ.comp (Q.zeroLeviCartanInclusion RealReductive.zeroLeviLieAlgebra hh hQ)) = 0 →
    R.IsRealCartanRoot h γ ∨ R.IsImaginaryCartanRoot h γ

local notation "ι" => Q.zeroLeviComplexInclusion RealReductive.zeroLeviLieAlgebra

theorem zeroLeviComplexInclusion_mem_kAlgebra_iff (y : Q.zeroLevi.complexLieAlgebra) :
    ι y ∈ R.kAlgebra ↔ y ∈ Q.zeroLevi.kAlgebra := by
  refine ⟨fun hy => ?_, Q.zeroLeviComplexInclusion_mem_kAlgebra⟩
  apply Q.zeroLevi.mem_kAlgebra_iff_complexLieCartan.mpr
  apply Q.zeroLeviComplexInclusion_injective RealReductive.zeroLeviLieAlgebra
  refine Eq.trans ?_ (R.mem_kAlgebra_iff_complexLieCartan.mp hy)
  clear hy
  induction y using TensorProduct.inductionOn with
  | tmul a X =>
    rw [Q.zeroLevi.complexLieCartan_tmul, Q.zeroLeviComplexInclusion_tmul,
      Q.zeroLeviComplexInclusion_tmul, R.complexLieCartan_tmul]
    congr 1
    apply Subtype.ext
    rw [Q.coe_zeroLeviLieInclusion, R.coe_lieCartan, Q.coe_zeroLeviLieInclusion,
      Q.zeroLevi.coe_lieCartan]
    rfl
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
end ParabolicPair

namespace RealReductiveGroup.RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (hα : R.IsRealCartanRoot h α) (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1))
  (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {γ lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "N" => C.inverseCayleyNormal (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "B" => Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra h
local notation "hB" => Q.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra hh hQ
local notation "J" => C.wallParameterLift hh hα ht Q hQ
local notation "L" => C.wallLeviForm hh Q hQ
local notation "F" => C.splitWallParameter hh
local notation "ι" => Q.zeroLeviCartanInclusion RealReductive.zeroLeviLieAlgebra hh hQ
variable {p : Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra h →ₗ[ℝ] ℂ}

include hα in
theorem splitWallParameter_inverseCayleyRoot : F β = α := by
  ext X
  obtain ⟨⟨z,r⟩,rfl⟩ := C.splitWallChart.surjective X
  have hz : α z.val = 0 := Complex.ext z.property (hα.2 _)
  have hb : β (C.inverseCayleyTangent hh.1 z) = 0 := by
    rw [C.inverseCayleyRoot_apply hh.1 _ z.val 0 (by rw [zero_smul,add_zero]; rfl)]
    simp
  have hn : β N = 2 * Complex.I := by
    rw [C.inverseCayleyRoot_apply hh.1 N 0 1 (by simp; rfl)]
    simp
  rw [C.splitWallChart_apply, map_add, map_add, map_smul, map_smul,
    C.splitWallParameter_tangent hh β z, C.splitWallParameter_coroot, hb, hn, hz]
  have ha : α C.coroot = 2 := Complex.ext (by simpa using C.coroot_value) (by simp [hα.2])
  rw [ha, show -Complex.I * (2 * Complex.I) = 2 by linear_combination -2 * Complex.I_sq]

include hα ht in
/-- Compact regularity forces every other singular root to be tangent. -/
theorem isRegularOnComplexRoots_of_lift (hr : R.IsRegularOnCompactRoots (J p)) :
    Q.IsRegularOnComplexRoots hh hQ p := by
  intro η hη hs
  let δ := C.inverseCayleyForm hh.1 η
  have hδ : R.IsRoot T δ := C.isRoot_inverseCayleyForm hh hη
  have he : F δ = η := C.splitWallParameter_inverseCayleyForm hh η
  have hz : R.rootPairing T (J p) δ = 0 := by
    rw [C.rootPairing_wallParameterLift_eq, show L δ = η.comp ι by rw [← he]; rfl]
    exact hs
  by_cases hp : β = δ
  · rw [← hp,C.splitWallParameter_inverseCayleyRoot hh hα] at he
    exact Or.inl (he ▸ hα)
  by_cases hn : β + δ = 0
  · rw [eq_neg_of_add_eq_zero_left (by rwa [add_comm] : δ + β = 0), map_neg,
      C.splitWallParameter_inverseCayleyRoot hh hα] at he
    exact Or.inl ⟨hη,fun X => by rw [← he,LinearMap.neg_apply,Complex.neg_im,hα.2,neg_zero]⟩
  right
  rw [← he, C.isImaginaryCartanRoot_splitWallParameter_iff hh ht hδ,
    ← C.corootGenerator_inverseCayleyRoot hh ht, compactCartanCorootGenerator, map_smul,
    hr.orthogonal ht (C.inverseCayleyRoot_isNoncompact hh).1.1.1 hδ
      (C.rootPairing_wallParameterLift hh hα ht Q hQ p) hz hp hn, smul_zero]

include hα ht in
private theorem singular_lift_cases (hr : Q.IsRegularOnComplexRoots hh hQ p)
    (hg : R.IsRoot T γ) (hs : R.rootPairing T (J p) γ = 0) :
    γ = β ∨ γ = -β ∨ γ N = 0 := by
  rw [C.rootPairing_wallParameterLift_eq] at hs
  rcases hr _ (C.isCartanRoot_splitWallParameter hh hg) hs with ha | hi
  · rcases C.realCartanRoot_eq_or_neg_of_compact_inverse hh hα ht ha with he | he
    · have he : F γ = F β := he.trans (C.splitWallParameter_inverseCayleyRoot hh hα).symm
      left
      simpa only [C.inverseCayleyForm_splitWallParameter] using congrArg (C.inverseCayleyForm hh.1) he
    · have he : F γ = F (-β) := he.trans (by rw [map_neg, C.splitWallParameter_inverseCayleyRoot hh hα])
      right; left
      simpa only [C.inverseCayleyForm_splitWallParameter] using congrArg (C.inverseCayleyForm hh.1) he
  exact Or.inr (Or.inr ((C.isImaginaryCartanRoot_splitWallParameter_iff hh ht hg).mp hi))

include hα ht in
private theorem lie_wallPlaneVector_zero (hr : Q.IsRegularOnComplexRoots hh hQ p)
    (hg : R.IsRoot T γ) (hs : R.rootPairing T (J p) γ = 0) (hn : γ N = 0)
    {δ : T →ₗ[ℝ] ℂ} (hd : δ = β ∨ δ = -β)
    {X Y : R.complexLieAlgebra} (hx : X ∈ R.rootSpace T δ) (hy : Y ∈ R.rootSpace T γ) :
    ⁅X,Y⁆ = 0 := by
  have hb : β N = 2 * Complex.I := by
    rw [← C.corootGenerator_inverseCayleyRoot hh ht]
    exact R.compactCartanCorootGenerator_value ht (C.inverseCayleyRoot_isNoncompact hh).1.1.1
  have hd' : δ N ≠ 0 := by
    rcases hd with rfl | rfl <;> simp [hb]
  have ha : (δ + γ) N = δ N := by rw [LinearMap.add_apply,hn,add_zero]
  have hne : δ + γ ≠ 0 := fun e => hd' (ha.symm.trans (LinearMap.congr_fun e N))
  by_contra h
  have hroot : R.IsRoot T (δ + γ) := ⟨hne, (Submodule.ne_bot_iff _).mpr
    ⟨_, R.lie_mem_cartanRootSpace_add hx hy, h⟩⟩
  have hsing : R.rootPairing T (J p) (δ + γ) = 0 := by
    rw [R.rootPairing_add ht.2, hs, add_zero]
    rcases hd with rfl | rfl
    · exact C.rootPairing_wallParameterLift hh hα ht Q hQ p
    rw [R.rootPairing_neg ht.2, C.rootPairing_wallParameterLift hh hα ht Q hQ, neg_zero]
  have hne' : (δ + γ) N ≠ 0 := ha.symm ▸ hd'
  have he : δ + γ = β ∨ δ + γ = -β := by
    rcases C.singular_lift_cases hh hα ht Q hQ hr hroot hsing with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    exact (hne' e).elim
  have heq : δ + γ = δ := by
    have hbn : β N ≠ 0 := by simp [hb]
    rcases hd with rfl | rfl <;> rcases he with he | he
    · exact he
    · rw [he, LinearMap.neg_apply] at ha
      exact (hbn (neg_eq_self.mp ha)).elim
    · rw [he, LinearMap.neg_apply] at ha
      exact (hbn (neg_eq_self.mp ha.symm)).elim
    · exact he
  exact hg.1 (add_eq_left.mp heq)

include hα ht in
/-- Away from the distinguished pair, a singular root vector on the inverse
Cartan remains a root vector for the original Cartan. -/
theorem mem_cartanRootSpace_of_singular_lift (hr : Q.IsRegularOnComplexRoots hh hQ p)
    (hg : R.IsRoot T γ) (hs : R.rootPairing T (J p) γ = 0) (hn : γ N = 0)
    {Y : R.complexLieAlgebra} (hy : Y ∈ R.rootSpace T γ) : Y ∈ R.cartanRootSpace h (F γ) := by
  have hp := C.lie_wallPlaneVector_zero hh hα ht Q hQ hr hg hs hn (.inl rfl)
    (C.wallPlaneVector_mem hh).1 hy
  have hm := C.lie_wallPlaneVector_zero hh hα ht Q hQ hr hg hs hn (.inr rfl)
    (C.wallPlaneVector_mem hh).2 hy
  have hcor : ⁅(1 : ℂ) ⊗ₜ[ℝ] (C.coroot : R.lieAlgebra), Y⁆ = 0 := by
    rw [wallPlaneVector, add_lie] at hp hm
    rw [neg_smul, neg_lie] at hm
    have hsum := congrArg₂ (· + ·) hp hm
    rw [add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ,zero_add] at hsum
    exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
  rw [R.mem_cartanRootSpace]
  intro Z
  obtain ⟨⟨z,t⟩,rfl⟩ := C.splitWallChart.surjective Z
  change ⁅(1 : ℂ) ⊗ₜ[ℝ] ((z.val : R.lieAlgebra) + t • (C.coroot : R.lieAlgebra)),Y⁆ =
    F γ (z.val + t • C.coroot) • Y
  rw [TensorProduct.tmul_add,TensorProduct.tmul_smul, add_lie, ← Complex.coe_smul,
    smul_lie (R := ℂ) (t : ℂ) (_ : R.complexLieAlgebra) Y,
    hcor, smul_zero, add_zero, map_add, map_smul, C.splitWallParameter_coroot,
    hn, mul_zero, smul_zero, add_zero, C.splitWallParameter_tangent hh γ z]
  exact (R.mem_rootSpace T).mp hy (C.inverseCayleyTangent hh.1 z)

include hα ht in
/-- Compactness descends at a singular tangent root if no complex root of
the original Cartan has singular restriction. -/
theorem isCompactRoot_wallLeviForm_of_singular (hr : Q.IsRegularOnComplexRoots hh hQ p)
    (hg : R.IsCompactRoot T γ) (hs : R.rootPairing T (J p) γ = 0) :
    Q.zeroLevi.IsCompactRoot B (L γ) := by
  have hn : γ N = 0 := by
    rcases C.singular_lift_cases hh hα ht Q hQ hr hg.1 hs with rfl | rfl | e
    · exact (C.not_isCompactRoot_inverseCayleyRoot hh hg).elim
    · exact (C.not_isCompactRoot_inverseCayleyRoot hh ((R.isCompactRoot_neg_iff ht β).mp hg)).elim
    exact e
  have hi := (C.isImaginaryCartanRoot_splitWallParameter_iff hh ht hg.1).mpr hn
  obtain ⟨Y,hY,hne⟩ := (Submodule.ne_bot_iff _).mp hg.1.2
  have hY' := C.mem_cartanRootSpace_of_singular_lift hh hα ht Q hQ hr hg.1 hs hn hY
  obtain ⟨W,hw⟩ := Q.exists_zeroLeviComplexInclusion_eq RealReductive.zeroLeviLieAlgebra hh hQ hi hY'
  rw [← hw] at hY'
  have hW : W ∈ Q.zeroLevi.rootSpace B (L γ) :=
    (Q.zeroLeviComplexInclusion_mem_cartanRootSpace_iff RealReductive.zeroLeviLieAlgebra hh hQ
      (α := F γ) (fun X hx => Complex.ext (hi.2 X) (cartanRoot_im_eq_zero_of_mem_pSpace hh hi.1 X hx)) W).mp hY'
  have hW₀ : W ≠ 0 := fun he => hne (hw.symm.trans (by rw [he,map_zero]))
  have hL : Q.zeroLevi.IsRoot B (L γ) := (C.wallLeviForm_bijOn hh hα ht Q hQ).1 ⟨hg.1,hn⟩
  apply (Q.zeroLevi.isCompactRoot_iff_mem_kAlgebra_of_rootVector hB hL.1 hW hW₀).mpr
  rw [← Q.zeroLeviComplexInclusion_mem_kAlgebra_iff,hw]
  exact hg.2 hY

/-- A wall lift is regular on compact roots exactly when the inner parameter
is regular on compact Levi roots and on restrictions of complex roots. -/
theorem isRegularOnCompactRoots_wallParameterLift_iff :
    R.IsRegularOnCompactRoots (J p) ↔
      Q.zeroLevi.IsRegularOnCompactRoots p ∧ Q.IsRegularOnComplexRoots hh hQ p := by
  constructor
  · intro hr
    refine ⟨?_, C.isRegularOnComplexRoots_of_lift hh hα ht Q hQ hr⟩
    obtain ⟨_,hp⟩ := exists_isDominantWallPair ht (C.inverseCayleyRoot_isNoncompact hh).1.1.1
      (C.rootPairing_wallParameterLift hh hα ht Q hQ p)
    have he := C.isRegularOnCompactRoots_wallLeviForm hh hα ht Q hQ hp.2.2.1
      (C.wallParameterLift_normal hh hα ht Q hQ p) hr
    rwa [C.wallLeviForm_wallParameterLift] at he
  · rintro ⟨hm,hr⟩ γ hg hs
    have hc := C.isCompactRoot_wallLeviForm_of_singular hh hα ht Q hQ hr hg hs
    rw [C.rootPairing_wallParameterLift_eq] at hs
    exact hm _ hc hs

variable [ConnectedSpace G] (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (τ : HilbertRepresentation.{v,w} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)
local notation "U" => Q.zeroLeviParabolic P hle
local notation "σ₀" => Q.zeroLeviParabolicCoefficient P hle σ
local notation "ν₀" => Q.zeroLeviParabolicInnerParameter P hle ν
local notation "t₀" => Q.zeroLevi.identityComponentCartanSubalgebra B
local notation "p₀" => Q.zeroLevi.identityComponentCartanFormEquiv B p

/-- For an embedded constituent with a signed chain, only complex roots of
the split Cartan need to be checked for regularity at the next step. -/
theorem hasSignedCayleyChain_of_complexRoots (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0) (hr : Q.IsRegularOnComplexRoots hh hQ p)
    {c : P.zeroLeviSubgroup} (hc : (c : G) = C.corootSign)
    (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action c z = C.corootParitySign • z)
    (hτ : (U).IsComponentConstituent σ₀ τ) {n : ℕ}
    (hs : (U).componentPair.HasSignedCayleyChain τ ν₀ t₀ p₀ n) :
    P.HasSignedCayleyChain σ ν T (J p) (n + 1) := by
  refine C.hasSignedCayleyChain_wallParameterLift hh ht Q hQ P hle σ ν τ hR hα hd hν hclosed hz
    p ((C.isRegularOnCompactRoots_wallParameterLift_iff hh hα ht Q hQ).mpr ⟨?_,hr⟩) hc he hτ hs
  have hm := (ParabolicPair.HasSignedCayleyChain.hasLimitSumAt.{u,v,w,w} hs).2.1
  intro γ hg
  rw [← Q.zeroLevi.rootPairing_identityComponentCartanFormEquiv B (And.left hB)]
  exact hm _ ((Q.zeroLevi.isCompactRoot_identityComponentCartanFormEquiv_iff B γ).mpr hg)

end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
