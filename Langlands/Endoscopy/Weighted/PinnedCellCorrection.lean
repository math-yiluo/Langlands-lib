import Langlands.Endoscopy.Weighted.PinnedUnitSteps
import Langlands.Endoscopy.Weighted.PinnedNormalizerWord

/-! # The inversion correction for a point in the pinned cell -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie Ngo
open Nonstandard LocalGalois.Separable KostantTransition
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

namespace PinnedTransition
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
    (r : KostantRootMaps p c) (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (hc : ∀ i, IsUnit (c i : k))
open scoped Classical
include hw

private theorem lift_conjugate (l : List p.base.support) (i : p.rootIndex) (t : kˣ) :
    (l.map r.simpleLift).prod * (cartanCoroot p i t ≫ p.inclusion.hom.hom) =
      (cartanCoroot p ((simpleWord p l).val.indexEquiv i) t ≫ p.inclusion.hom.hom) *
        (l.map r.simpleLift).prod := by
  induction l with
  | nil => simp [simpleWord]
  | cons a l ih =>
    have he : (simpleWord p (a :: l)).val.indexEquiv =
        p.rootDatum.reflectionPerm a * (simpleWord p l).val.indexEquiv := by
      rw [show simpleWord p (a :: l) = RootPairing.weylGroup.ofIdx p.rootDatum a *
        simpleWord p l by simp [simpleWord]]
      exact (RootPairing.Equiv.indexHom p.rootDatum).map_mul _ _
    have ha : r.simpleLift a = representative r a :=
      PinnedWord.simpleLift_eq r (PinnedOrbit.two_ne_zero hw a.val) a
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc, ha,
      mul_inv_eq_iff_eq_mul.mp (conjugate_coroot r a _ _), he, Equiv.Perm.mul_apply, mul_assoc]

private theorem append_correction (l : List p.base.support) (a : p.base.support)
    (ha : p.base.IsPos ((simpleWord p l).val.indexEquiv a))
    {z z' : RegularCartan p} (he : z'.x = z.x.comp (toralAction k p.rootDatum (simpleWord p l))) :
    r.correction z (simpleWord p (l ++ [a])) (l ++ [a]) =
      r.correction z (simpleWord p l) l * step r a (z'.value a) := by
  obtain ⟨hn, hs⟩ := roots_step p (simpleWord p l) a ha
  have e : r.simpleLift a = representative r a :=
    PinnedWord.simpleLift_eq r (PinnedOrbit.two_ne_zero hw a.val) a
  rw [KostantRootMaps.correction, KostantRootMaps.correction, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, e, step, ← mul_assoc, ← mul_assoc, mul_assoc _ _
      (cartanCoroot p a (z'.value a) ≫ p.inclusion.hom.hom), lift_conjugate r hw,
    ← mul_assoc, translated_value _ he, word_snoc, cartanCorrection, cartanCorrection, hs,
    Finset.prod_insert hn, mul_comm (cartanCoroot _ _ _), MonObj.mul_comp]

variable {z : RegularCartan p} {Y : Additive (lieKernel G k)} {C : Lie.AffinePoints G k}
include hc

private theorem lift_word (hC : CellLift r z Y C) (l : List p.base.support)
    (hl : IsReducedSimpleWord p (simpleWord p l) l) :
    ∃ z' : RegularCartan p, z'.x = z.x.comp (toralAction k p.rootDatum (simpleWord p l)) ∧
      CellLift r z' Y (C * r.correction z (simpleWord p l) l) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨z, ?_, ?_⟩
    · apply AlgHom.ext
      intro f
      rw [show simpleWord p [] = 1 from rfl, map_one, AlgHom.comp_apply, AlgHom.one_apply]
    · rw [show simpleWord p [] = 1 from rfl, KostantRootMaps.correction, cartanCorrection,
        roots_one, Finset.prod_empty, MonObj.one_comp, List.map_nil, List.prod_nil, one_mul, mul_one]
      exact hC
  | append_singleton l a ih =>
    obtain ⟨hpre, ha⟩ := reduced_snoc p l a hl
    obtain ⟨z', he, h'⟩ := ih hpre
    obtain ⟨z'', he', h''⟩ := reflect r a hw hc h'
    refine ⟨z'', ?_, ?_⟩
    · rw [he', he, word_snoc, map_mul]
      apply AlgHom.ext
      intro f
      simp only [AlgHom.comp_apply, AlgHom.mul_apply]
    · rwa [append_correction r hw l a ha he, ← mul_assoc]

/-- The correction formula for the normalized lift from a pinned cell, with
unit Weyl order and unit scaling coefficients. -/
theorem correction_of_cellLift (hC : CellLift r z Y C) (w : p.rootDatum.weylGroup)
    {z' : RegularCartan p} {C' : Lie.AffinePoints G k}
    (hz : z'.x = z.x.comp (toralAction k p.rootDatum w))
    (hC' : IsNormalizedKostantLift p z'.vector Y C')
    (l : List p.base.support) (hl : IsReducedSimpleWord p w l) :
    C⁻¹ * C' = r.correction z w l := by
  rw [← hl.1] at hz ⊢
  obtain ⟨z'', he, h''⟩ := lift_word r hw hc hC l (hl.1.symm ▸ hl)
  rw [vector_eq (hz.trans he.symm)] at hC'
  rw [normalized_unique hw hC' h''.normalized, inv_mul_cancel_left]

end PinnedTransition

namespace LocalLieFamily
open PinnedTransition
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)}
local notation "K" => SeparableClosure F
local notation "P" => C.P.toSplitPinning
local notation "B" => Lie.affineBaseChangeEquiv F (SeparableClosure F) C.M (SeparableClosure F)

open private PinnedTransition.normalized_galois from Langlands.Endoscopy.Weighted.PinnedGalois

/-- The permutation of root indices after the pinned Galois action is
corrected by a Weyl element on the left. -/
def _root_.Langlands.Endoscopy.Weighted.LocalLevi.correctedPermutation
    (C : LocalLevi π ρ S) (σ : Gal(K/F)) (w : C.P.toSplitPinning.rootDatum.weylGroup) :
    Equiv.Perm C.P.toSplitPinning.rootIndex :=
  (C.P.galoisAction σ).indexEquiv.trans w.val.indexEquiv

/-- A single diagonalizer with the pinned correction at each Galois element.
The Weyl element matches all the conjugated root values simultaneously. -/
theorem pinned_correction (hz : toralOrbit S Z = b.val) :
    ∃ (g : Points K C.M) (z : RegularCartan P), C.Diagonalizes (U.y b) Z g ∧
      z.x = C.L.coordinates Z ∧
      (∀ τ ∈ separableInertia F, (∀ x, τ (Z x) = Z x) → τ • g = g) ∧
      ∀ σ : Gal(K/F), ∃ w : (P).rootDatum.weylGroup,
        (∀ i, σ (z.value i : K) = (z.value (C.correctedPermutation σ w i) : K)) ∧
        ∀ l, IsReducedSimpleWord P w l → g * (σ • g)⁻¹ = B (U.r.correction z w l) := by
  obtain ⟨z, he, -, A, hA, hL, hx, ha, -⟩ := U.represents b Z hz
  obtain ⟨m, hm⟩ := exists_cellLift U.r (z := z) hx
  let a := B m
  have hg : a⁻¹ • (extend K C.M (U.y b)).val = A.lie.symm z.vector := by
    apply inv_smul_eq_iff.mpr
    apply A.lie.injective
    rw [A.act, hA, show (B).symm a = m from MulEquiv.symm_apply_apply _ _,
      Equiv.apply_symm_apply, hm.normalized.1]
  have hs (σ : Gal(K/F)) : IsNormalizedKostantLift P (A.lie (σ • A.lie.symm z.vector))
      (A.lie (extend K C.M (U.y b)).val) ((B).symm (σ • a)) := by
    have h := PinnedTransition.normalized_galois σ A (X := extend K C.M (U.y b)) hm.normalized
    rw [hA, MulEquiv.symm_symm] at h
    exact h
  refine ⟨a⁻¹, z, ⟨z.ξ, he ▸ z.tangent, ?_⟩, he, ?_, ?_⟩
  · rw [hL] at hg
    exact hg.trans (Lie.kernelBaseChangeLinearEquiv_target F K K C.P.inclusion (Additive.ofMul z.ξ))
  · intro τ hτ hf
    have h := hs τ
    obtain ⟨z', hτz, hτx⟩ := ha τ
    have heq : z'.x = z.x := by
      rw [hτx, he, show π.proj τ = 1 from π.inertia hτ, map_one,
        show (1 : D.datum.Aut).weightEquiv = 1 from (RootPairing.Equiv.weightHom D.datum).map_one]
      congr 1
      apply LinearMap.ext
      exact hf
    rw [hτz, vector_eq heq] at h
    have hfix : τ • a = a := (B).symm.injective ((normalized_unique C.weylM h hm.normalized).trans
      (MulEquiv.symm_apply_apply _ _).symm)
    rw [smul_inv', hfix]
  · intro σ
    obtain ⟨z', hv, hz'⟩ := ha σ
    obtain ⟨y, hv', hy⟩ := A.stable σ
    rw [← RegularCartan.x_eq_of_vector_eq (hv.symm.trans hv')] at hy
    have : Finite (P).rootDatum.weylGroup := finite_weylGroup (P).rootDatum
    obtain ⟨w, hw⟩ := exists_weyl_of_invariants (P).rootDatum hy
    refine ⟨w, fun i => ?_, fun l hl => ?_⟩
    · rw [LocalLevi.correctedPermutation, Equiv.trans_apply, ← translated_value w hw]
      change σ (z.x (toralLinear K ((P).rootDatum.root i))) =
        z'.x (toralLinear K ((P).rootDatum.root ((C.P.galoisAction σ).indexEquiv i)))
      have hi : (P).rootDatum.root ((C.P.galoisAction σ).indexEquiv i) =
          (C.P.galoisAction σ).weightEquiv ((P).rootDatum.root i) :=
        ((C.P.galoisAction σ).root_weightMap_apply _ _ i).symm
      rw [he, hz', hi, ← C.L.root, C.levi.action, C.L.coordinates_apply, C.L.coordinates_apply]
      change _ = σ (Z ((ρ (π.proj σ)).weightEquiv.symm ((ρ (π.proj σ)).weightEquiv _)))
      rw [LinearEquiv.symm_apply_apply]
    · have h := hs σ
      rw [hv] at h
      rw [← correction_of_cellLift U.r C.weylM U.units hm w hw h l hl,
        map_mul, map_inv, MulEquiv.apply_symm_apply, smul_inv', inv_inv]

end LocalLieFamily
end Langlands.Endoscopy.Weighted
