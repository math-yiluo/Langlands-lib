import Langlands.Geometry.Perverse.LisseTensorWeightsProof
import Langlands.Geometry.Perverse.FiniteWeightDetectionProof
import Langlands.Geometry.Perverse.WeilMixedProof
import WeilConjectures.WeilSheaf.ArtinSchreierPurity
import WeilConjectures.WeilSheaf.FourierInversion
import WeilConjectures.WeilSheaf.UpperStarPointwise
import WeilConjectures.WeilSheaf.TraceFunctionOps
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.SheafWeightOperations
import WeilConjectures.DeligneLaumon.Reduction.MixedStalk

/-! # Upper bounds from Fourier transforms and closed restrictions -/

noncomputable section
universe u

open AlgebraicGeometry AlgebraicGeometry.WeilComplex CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

section
variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]

private lemma reflectPower {M N : FrobeniusModule.{u + 1, 0} (PadicAlgCl ℓ)}
    {r q : ℕ} (hr : 0 < r)
    (e : N.frobeniusEnd.charpoly = (M.frobeniusEnd ^ r).charpoly)
    (h : N.HasWeightsAtMost ι (q ^ r) w) : M.HasWeightsAtMost ι q w := by
  intro α hα
  have hβ : N.frobeniusEnd.HasEigenvalue (α ^ r) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, e,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_mem_spectrum,
      spectrum.map_pow_of_pos _ hr]
    exact ⟨α, Module.End.hasEigenvalue_iff_mem_spectrum.1 hα, rfl⟩
  have hb := h _ hβ
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rw [map_pow, norm_pow, Nat.cast_pow, ← Real.rpow_natCast_mul hq, mul_comm,
    Real.rpow_mul_natCast hq] at hb
  exact le_of_pow_le_pow_left₀ hr.ne' (Real.rpow_nonneg hq _) hb

lemma boundOfPieces {K : WeilComplex k ℓ X} (hm : WeilMixed ι K)
    (h : ∀ x : X.finitePoints, ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k)))
      (_ : LocallyOfFiniteType (Z ↘ Spec (.of k))) (_ : QuasiCompact (Z ↘ Spec (.of k)))
      (i : Z ⟶ X) (_ : i.IsOver (Spec (.of k))), x.1 ∈ Set.range i ∧
        ((upperStar i).obj K).IsMixedOfWeightsAtMost ι w) :
    K.IsMixedOfWeightsAtMost ι w := by
  obtain ⟨v, hv⟩ := hm
  intro n
  apply (hv n).of_hasWeightsAtMost
  intro x
  obtain ⟨Z, _, _, _, i, _, ⟨z, hz⟩, hi⟩ := h x
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (Z ↘ Spec (.of k))
  have hc : IsClosed (i ⁻¹' {x.1}) :=
    (X.isClosed_singleton_of_mem_finitePoints x.2).preimage i.continuous
  obtain ⟨y, hy, hcy⟩ := hc.exists_closed_singleton ⟨z, hz⟩
  let t : Z.finitePoints := ⟨y, by
    rw [Scheme.Hom.finitePoints_eq_closedPoints (Z ↘ Spec (.of k))]
    exact hcy⟩
  have htx : (⟨i.base t.1, Scheme.Hom.map_mem_finitePoints i t.2⟩ : X.finitePoints) = x :=
    Subtype.ext hy
  have ht := ((hi n).of_iso (homologySheafUpperStarIso i n K)).hasWeightsAtMost t
  obtain ⟨hr, hq⟩ := WeilSheaf.residueCard_eq_pow_of_upperStar (k₀ := k) i t
  rw [hq] at ht
  rw [← htx]
  exact reflectPower hr (WeilSheaf.charpoly_frobeniusEnd_stalk_upperStar i
    ((homologySheaf n).obj K) t) ht

lemma boundOfSurjective {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [Surjective f] {K : WeilComplex k ℓ X}
    (hm : WeilMixed ι K) (h : ((upperStar f).obj K).IsMixedOfWeightsAtMost ι w) :
    K.IsMixedOfWeightsAtMost ι w :=
  boundOfPieces hm fun x ↦ ⟨Y, inferInstance, inferInstance, inferInstance, f, inferInstance,
    f.surjective x.1, h⟩

omit [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
private lemma boundUntwist {K : WeilComplex k ℓ X}
    (h : ((tateTwist k ℓ X (-1)).obj K).IsMixedOfWeightsAtMost ι (w + 2)) :
    K.IsMixedOfWeightsAtMost ι w := by
  let L := (tateTwist k ℓ X (-1)).obj K
  have hL : ((tateTwist k ℓ X 1).obj L).IsMixedOfWeightsAtMost ι w := by
    intro n
    have a := (h n).tateTwist 1
    rw [show w + 2 + (n : ℝ) - 2 * ((1 : ℤ) : ℝ) = w + n by push_cast; ring] at a
    exact a.of_iso (homologySheafTensorLisseIso (WeilSheaf.tateTwistSheaf k ℓ X 1)
      (WeilSheaf.isLisse_tateTwistSheaf k ℓ X 1) L n).symm
  exact hL.of_iso ((tateTwistCompTateTwistIso (-1) 1 (by decide)).app K)

end

variable (ψ : AddChar k (PadicAlgCl ℓ)) {K : WeilComplex k ℓ (affineLine k)}

lemma fourierUpper (h : K.IsMixedOfWeightsAtMost ι w) :
    ((fourierTransform ψ).obj K).IsMixedOfWeightsAtMost ι (w + 1) := by
  have hp := (finiteWeightDetection k ℓ ι _ _ (affinePlane.fst k)).1 _ _ h
  have ht := mixed_tensorLisse (isLisse_fourierKernel ψ)
    (isPunctuallyPureOfWeight_fourierKernel ι ψ) hp
  have hf := (ht.derivedLowerShriek (affinePlane.snd k)).shift 1
  rw [add_zero, Int.cast_one] at hf
  exact hf

lemma reflectFourier (hψ : ψ ≠ 1)
    (h : ((fourierTransform ψ).obj K).IsMixedOfWeightsAtMost ι (w + 1)) :
    K.IsMixedOfWeightsAtMost ι w := by
  obtain ⟨e⟩ := nonempty_iso_fourierTransform_comp_inv ψ hψ
  have hi := (fourierUpper ψ⁻¹ h).of_iso (e.app K)
  apply boundUntwist
  apply IsMixedOfWeightsAtMost.of_shift (n := (-2 : ℤ))
  apply IsMixedOfWeightsAtMost.of_shift (n := (1 : ℤ))
  apply IsMixedOfWeightsAtMost.of_shift (n := (1 : ℤ))
  exact hi.mono_weight (by push_cast; linarith)

end Langlands.Geometry.Perverse.WeightAmplification
