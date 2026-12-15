import Langlands.AlgebraicGeometry.Picard.NonzeroPullbackPowerSection
import Langlands.AlgebraicGeometry.Picard.MixedEulerSectionSupport
import Langlands.AlgebraicGeometry.Picard.MixedEulerCoefficientScaling
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationRayPositivityProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsStatement
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizedBundleTransport
import Langlands.AlgebraicGeometry.Picard.AmpleFiniteAffineOpen
import Langlands.AlgebraicGeometry.Picard.LineBundleIsoLemmas
import Langlands.CategoryTheory.RationalizationDenominators

/-! # Mixed degree on rational maps into the dual -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

variable {k : Type u} [Field k] {A B : AbelianScheme (Spec (CommRingCat.of k))}

private theorem zero_of_range (f : A ⟶ B)
    (hf : Set.range (hom f) ⊆ Set.range (unitSection B)) : f = 0 := by
  let : IsIntegral A.X.left := field_isIntegral A
  have h := ComponentConstancy.eq_comp_of_range_subset_range B.X.hom
    (unitSection B) (unitSection_comp B) (hom f) hf
  have hw : hom f ≫ B.X.hom = A.X.hom := (groupHom f).hom.hom.w
  rw [hw] at h
  have hzero : hom (0 : A ⟶ B) = A.X.hom ≫ unitSection B := by
    let p : A.X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
      Over.homMk A.X.hom (by simp)
    exact congrArg (fun q : A.X ⟶ B.X => q.left)
      (MonObj.comp_one p).symm
  apply Additive.toMul.injective
  apply Grp.hom_ext
  exact Over.OverMorphism.ext (h.trans hzero.symm)

private theorem powerSection (L : LineBundle B.X.left) (hL : L.IsAmple)
    (f : A ⟶ B) (hf : f ≠ 0) :
  ∃ n : ℕ, 1 ≤ n ∧ ∃ s : ((LineBundle.pullback (hom f)).obj L).powSections n,
    ((((LineBundle.pullback (hom f)).obj L).sectionOpen s : Set A.X.left).Nonempty) ∧
      ∃ x : A.X.left, x ∉ ((LineBundle.pullback (hom f)).obj L).sectionOpen s := by
  have hout : ∃ x : A.X.left, hom f x ∉ Set.range (unitSection B) := by
    by_contra h
    push Not at h
    apply hf
    apply zero_of_range f
    rintro _ ⟨x, rfl⟩
    exact h x
  obtain ⟨x, hx⟩ := hout
  have hclosed : IsClosed (Set.range (unitSection B)) := by
    let : IsClosedImmersion (unitSection B) :=
      isClosedImmersion_of_comp_eq_id B.X.hom (unitSection B) (unitSection_comp B)
    exact (unitSection B).isClosedEmbedding.isClosed_range
  let W : B.X.left.Opens := ⟨(Set.range (unitSection B))ᶜ, hclosed.isOpen_compl⟩
  obtain ⟨n, hn, s, hs, hsW⟩ := ampleSectionOpenBasis_apply B.X.left L hL W (hom f x) hx
  refine ⟨n, hn, L.pullbackPowSection (hom f) s, ?_, ?_⟩
  · rw [LineBundle.sectionOpen_pullbackPowSection]
    exact ⟨x, hs⟩
  · let z := IsLocalRing.closedPoint k
    refine ⟨unitSection A z, ?_⟩
    rw [LineBundle.sectionOpen_pullbackPowSection]
    intro he
    have heW := hsW he
    change hom f (unitSection A z) ∉ Set.range (unitSection B) at heW
    apply heW
    refine ⟨z, ?_⟩
    exact (congrArg (fun q => q z) (unitSection_hom f)).symm

/-- A nonzero homomorphism pulls an ample bundle back to one of strictly
positive mixed Euler coefficient against any ample bundle on the source. -/
theorem mixedEuler_pos_of_nonzero_hom (d : ℕ) (hg : A.HasRelativeDimension (d + 1))
    (L : LineBundle A.X.left) (hL : L.IsAmple) (M : LineBundle B.X.left) (hM : M.IsAmple)
    (f : A ⟶ B) (hf : f ≠ 0) :
    0 < mixedLineBundleEulerCoefficient A.X.hom L
      ((LineBundle.pullback (hom f)).obj M) (d + 1) := by
  let : IsIntegral A.X.left := field_isIntegral A
  let : IsNoetherian A.X.left := field_isNoetherian A
  let : A.X.left.IsSeparated := field_isSeparated A
  obtain ⟨n, hn, s, hs, hz⟩ := powerSection M hM f hf
  let N := (LineBundle.pullback (hom f)).obj M
  let Nn : LineBundle A.X.left :=
    ⟨tensorPow N.obj n, tensorPow_isLocallyFreeRankOne A.X.left N n⟩
  have hp := mixedLineBundleEulerCoefficient_pos_of_section A.X.hom d hg
    inferInstance L Nn hL s hs hz
  have hdim : topologicalKrullDim A.X.left ≤ d + 1 := by
    rw [field_topologicalKrullDim hg]
    exact le_rfl
  rw [mixedLineBundleEulerCoefficient_tensorPow A.X.hom L N d hdim n] at hp
  exact pos_of_mul_pos_right hp (Nat.cast_nonneg n)

variable (P : Prerequisites.{u}) (W : DualWitness A) (V : DualWitness B)
    {d : ℕ} (hg : A.HasRelativeDimension (d + 1)) (L : LineBundle A.X.left)

local notation "diag" f:max => poincareDiagonalBundle A W.hasDual (groupHom f).hom.hom

private theorem mixed_iso (M N : LineBundle A.X.left) (e : M ≅ N) (g : ℕ) :
    mixedLineBundleEulerCoefficient A.X.hom L M g =
      mixedLineBundleEulerCoefficient A.X.hom L N g := by
  unfold mixedLineBundleEulerCoefficient
  rw [mixedLineBundleEulerPolynomial_iso _ L M N g ((LineBundle.forget _).mapIso e)]

include hg in
private theorem degree_add (f g : A ⟶ W.dual P) :
    mixedLineBundleEulerCoefficient A.X.hom L (diag (f + g)) (d + 1) =
      mixedLineBundleEulerCoefficient A.X.hom L (diag f) (d + 1) +
      mixedLineBundleEulerCoefficient A.X.hom L (diag g) (d + 1) := by
  let : IsIntegral A.X.left := field_isIntegral A
  let : IsNoetherian A.X.left := field_isNoetherian A
  let : A.X.left.IsSeparated := field_isSeparated A
  have hdim : topologicalKrullDim A.X.left ≤ d + 1 := by
    rw [field_topologicalKrullDim hg]
    exact le_rfl
  obtain ⟨e⟩ := LineBundle.isoClass_eq_iff.mp
    ((map_mul (W.poincareDiagonalClassHom P) (Multiplicative.ofAdd f)
      (Multiplicative.ofAdd g)).trans (LineBundle.isoClass_tensor P.preservation
        (diag f) (diag g)).symm)
  exact (mixed_iso L (diag (f + g)) _ e (d + 1)).trans
    (mixedEulerCoefficientTensorAdditive A.X.hom L d hdim (diag f) (diag g))

/-- Mixed degree of the diagonal Poincaré bundle, extended rationally. -/
def DualWitness.mixedDegree (hg : A.HasRelativeDimension (d + 1)) :
    Hom0 A (W.dual P) →ₗ[ℚ] ℚ :=
  let F : (A ⟶ W.dual P) →+ ℚ := AddMonoidHom.mk'
    (fun f => mixedLineBundleEulerCoefficient A.X.hom L (diag f) (d + 1))
    (degree_add P W hg L)
  F.toIntLinearMap.liftBaseChange ℚ

@[simp] theorem DualWitness.mixedDegree_homToHom0 (hg : A.HasRelativeDimension (d + 1))
    (f : A ⟶ W.dual P) :
    W.mixedDegree P L hg (homToHom0 f) =
      mixedLineBundleEulerCoefficient A.X.hom L (diag f) (d + 1) :=
  one_smul ℚ _

variable [IsAlgClosed k]

/-- The diagonal bundle attached to an actual polarization is ample. -/
theorem DualWitness.diagonal_ample (mu : A ⟶ W.dual P) (hmu : W.IsPolarization P mu) :
    (diag mu).IsAmple := by
  let s := 𝟙 (Spec (.of k))
  let L := poincareDiagonalBundle A W.hasDual (groupHom mu).hom.hom
  let i := pullback.fst A.X.hom s
  have hL : ((LineBundle.pullback i).obj L).IsAmple := by
    have h := poincareDiagonal_isAmple_of_fieldPresentation P k ((baseChange s).obj A)
      (W.pullback P s) (dualBaseChangeMap A W.hasDual P.universality s (groupHom mu).hom.hom)
      (hmu.2 k s)
    exact h.of_iso ((LineBundle.forget _).mapIso
      (poincareDiagonalBaseChangeIso P.universality s A W.hasDual (groupHom mu).hom.hom))
  have h : L.IsAmple := (hL.pullback_of_isAffineHom (inv i)).of_iso
    ((LineBundle.forget _).mapIso (LineBundle.pullbackCompEqIso (inv i) i (IsIso.inv_hom_id i) L ≪≫
      (LineBundle.pullbackId _).app L))
  exact h

/-- The mixed degree of the pullback of a rational polarization along any
nonzero rational homomorphism is positive, even for a proper image. -/
theorem DualWitness.mixedDegree_pullback_pos (hg : A.HasRelativeDimension (d + 1))
    (hL : L.IsAmple) (f : Hom0 A B) (hf : f ≠ 0) (lam : Hom0 B (V.dual P))
    (hlam : V.IsRationalPolarization P lam) :
    0 < W.mixedDegree P L hg (W.rationalPullback P V f lam) := by
  obtain ⟨n, hn, g, eg⟩ := Rationalization.exists_integral_multiple f
  have eg' : homToHom0 g = (n : ℚ) • f := by rw [Int.cast_smul_eq_zsmul]; exact eg
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hg' : g ≠ 0 := by
    intro h
    apply hf
    have hz : (n : ℚ) • f = 0 := by rw [← eg', h, map_zero]
    rw [← one_smul ℚ f, ← inv_mul_cancel₀ hn', mul_smul, hz, smul_zero]
  obtain ⟨m, mu, hm, hmu, emu⟩ := hlam
  have hp := mixedEuler_pos_of_nonzero_hom d hg L hL _ (V.diagonal_ample P mu hmu) g hg'
  let ν := g ≫ mu ≫ W.map P V g
  have e : (LineBundle.pullback (hom g)).obj
      (poincareDiagonalBundle B V.hasDual (groupHom mu).hom.hom) ≅ diag ν :=
    poincareDiagonalHomPullbackIso g W.hasDual V.hasDual (groupHom mu).hom.hom
  rw [mixed_iso L _ _ e, ← W.mixedDegree_homToHom0 P L hg ν] at hp
  have hν : homToHom0 ν = ((n : ℚ) * m * n) • W.rationalPullback P V f lam := by
    unfold ν
    rw [← comp0_homToHom0, ← comp0_homToHom0, ← DualWitness.rationalMap_ofHom P W V g,
      ← comp0_assoc, eg', emu]
    simp only [rationalPullback, map_smul, LinearMap.smul_apply, smul_smul, mul_assoc]
  rw [hν, map_smul, smul_eq_mul] at hp
  apply pos_of_mul_pos_right hp
  rw [mul_right_comm]
  exact mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)

end Langlands.AbelianScheme.PolarizedFiniteLevel
