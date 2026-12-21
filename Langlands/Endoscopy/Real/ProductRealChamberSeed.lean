import Langlands.Endoscopy.Real.ProductRealCoroot
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.RhoCoverRegularNumerator

/-! # Weyl stabilizers and discrete realizations of a signed chamber -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM
open scoped RealReductive

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {k : s.I → ℕ}

local notation "N" => Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)
local notation "W" => R.cartanWeylGroup 𝔥

private theorem transport_out (hI : R.IsInnerType) (hh : R.IsThetaStableCartan 𝔥) (n : N) :
    R.normalizerTransport hI hh (QuotientGroup.mk n : W).out =
      R.normalizerTransport hI hh n := by
  let m : N := (QuotientGroup.mk n : W).out
  have he : (QuotientGroup.mk m : W) = QuotientGroup.mk n := Quotient.out_eq' _
  have hmem : m⁻¹ * n ∈ (R.cartanSubgroup 𝔥).subgroupOf N := QuotientGroup.eq.mp he
  change ((m⁻¹ * n : N) : R.zeroGroup) ∈ R.cartanSubgroup 𝔥 at hmem
  funext α
  have hid : R.normalizerTransport hI hh (m⁻¹ * n) α = α := by
    ext Y
    exact congrArg α (Subtype.ext (R.mem_cartanSubgroup.mp
      ((R.cartanSubgroup 𝔥).inv_mem hmem) Y Y.property))
  have h := normalizerTransport_mul hI hh m (m⁻¹ * n) α
  rw [mul_inv_cancel_left, hid] at h
  exact h.symm

variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

include hc ht hP in
/-- A Weyl element fixing a cover character with regular differential has
positive imaginary signature on a compact Cartan. -/
theorem noNegative {η : R.rhoCover 𝔥 P →* ℂˣ} {lam : 𝔥 →ₗ[ℝ] ℂ}
    (hd : R.IsRhoCoverDifferential 𝔥 P η lam) (hr : R.IsRegularParameter 𝔥 lam) :
    ¬ R.HasNegativeRhoCoverWeylStabilizer 𝔥 P η := by
  rintro ⟨n,Q,hQ,hn,hfix⟩
  have hI := connectedRealPointsInnerType A G R hc
  have hh := ht.isThetaStableCartan
  have hη : η.comp (rhoCoverWeylHom hI hh hP n) = η := by
    refine MonoidHom.ext fun y => Units.ext ?_
    exact (hfix y |>.trans (rhoCoverWeylTranslate_eq hI hh hP n hQ _ y)).symm
  have hd' := isRhoCoverDifferential_comp_rhoCoverWeylHom hI hh n hP hc hd
  rw [hη] at hd'
  have hs : Function.Surjective (R.cartanZeroToCartan 𝔥) :=
    fun _ => exists_cartanZeroToCartan_eq (fun _ =>
      R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
        (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) (R.exp_mem_connectedComponent_one _))
  have he : R.sliceWeylRate hI hh lam (QuotientGroup.mk n) = lam := by
    rw [sliceWeylRate, transport_out]
    ext X
    obtain ⟨Y,rfl⟩ := hs X
    exact isRhoCoverDifferential_eq_on_cartanZeroLieAlgebra hd' hd Y
  have hp := imaginarySignature_eq_one_of_sliceWeylRate_eq hI ht hr hP _ he
  rw [transport_out] at hp
  rw [(isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh n P Q).mp hQ, hp] at hn
  norm_num at hn

namespace Frame

variable (F : Frame R 𝔥 P s) (hF : F.StandardCoroots) (C : Chamber s k)
  (flip : Orthogonal s → Bool)

/-- An elliptic seed on the compact Cartan, in any signed chamber. -/
def chamberSeed (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hF : F.StandardCoroots) : EllipticSeed R 𝔥 P :=
  F.seed k C.place flip ht.isThetaStableCartan hP (F.regular C flip ht hP hF)
    (noNegative hc ht hP (F.differential k C.place flip ht.isThetaStableCartan hP)
      (F.regular C flip ht hP hF))

include hc ht hP hF in
theorem realize (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ π : HilbertRepresentation.{v,w} G,
      DiscreteOccurrence R 𝔥 P (F.lift k C.place flip) μ 1 π :=
  (F.chamberSeed C flip hc ht hP hF).realize hc ht.isEllipticCartan hP μ

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
