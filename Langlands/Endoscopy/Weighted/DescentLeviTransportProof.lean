import Langlands.Endoscopy.Weighted.DescentLeviTransport

/-! # Proof of the transport of a stable Lie class into the Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped GeometricLie CategoryTheory.MonObj

namespace DescentLeviTransportProof

section Maps

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {H M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [IsAffineHom M.X.hom]
  (f : H ⟶ M)

/-- The transport factors through the geometric Lie algebra of `H`. -/
theorem transport_eq (Y : Additive (lieKernel H F)) :
    leviLieTransport K f Y =
      Lie.targetMapLinear f K (lieKernelMapLinear H (Algebra.ofId F K) Y) :=
  (lieKernelTargetLinear_map f (Algebra.ofId F K) Y).symm

/-- The differential commutes with the coefficient action. -/
theorem target_galois (σ : K ≃ₐ[F] K) (W : Additive (lieKernel H K)) :
    σ • Lie.targetMapLinear f K W = Lie.targetMapLinear f K (σ • W) :=
  (lieKernelTargetLinear_map f σ.toAlgHom W).symm

/-- The differential intertwines the adjoint actions of geometric points. -/
theorem target_adjoint (h : GeometricLie.Points K H) (W : Additive (lieKernel H K)) :
    Lie.targetMapLinear f K (h • W) =
      H.affinePointsTarget f (CommAlgCat.of F K) h • Lie.targetMapLinear f K W :=
  lieKernelHomLinear_adjoint f h W

omit [IsAffineHom H.X.hom] [IsAffineHom M.X.hom] in
/-- The map of points commutes with the coefficient action. -/
theorem target_conjugate (σ : K ≃ₐ[F] K) (h : H.affinePoints (CommAlgCat.of F K)) :
    H.affinePointsTarget f (CommAlgCat.of F K) (GaloisPoint.conjugate F K H σ h) =
      GaloisPoint.conjugate F K M σ (H.affinePointsTarget f (CommAlgCat.of F K) h) :=
  (DFunLike.congr_fun (H.affinePointsTarget_naturality f (CommAlgCat.ofHom σ.toAlgHom)) h).symm

omit [IsAffineHom H.X.hom] [IsAffineHom M.X.hom] in
/-- The map of points commutes with the extension of rational points. -/
theorem target_extend (r : H.affinePoints (CommAlgCat.of F F)) :
    H.affinePointsTarget f (CommAlgCat.of F K) (GaloisPoint.extend F K H r) =
      GaloisPoint.extend F K M (H.affinePointsTarget f (CommAlgCat.of F F) r) :=
  (DFunLike.congr_fun
    (H.affinePointsTarget_naturality f (CommAlgCat.ofHom (Algebra.ofId F K))) r).symm

/-- The transport intertwines the rational adjoint action of `H` with
conjugation by the image of the rational point in `M`. -/
theorem transport_adjoint (r : Lie.AffinePoints H F) (Y : Additive (lieKernel H F)) :
    leviLieTransport K f (adjoint H F r Y) =
      GaloisPoint.extend F K M (H.affinePointsTarget f (CommAlgCat.of F F) r) •
        leviLieTransport K f Y := by
  unfold leviLieTransport
  rw [lieKernelHomLinear_adjoint, adjoint_naturality]
  rfl

end Maps

end DescentLeviTransportProof

open DescentLeviTransportProof in
/-- Proof of `DescentLeviTransportStatement`. -/
theorem descentLeviTransport : DescentLeviTransportStatement := by
  intro F K _ _ _ _ _ H M _ _ _ _ _ _ f N y Z₀ W V S hf himg hV hWne hW hSV hcov huniq j C T
  have hmono : Mono f.hom.hom := hf.mono_overHom
  have hinjK : Function.Injective (Lie.targetMapLinear f K) := Lie.targetMapLinear_injective f K
  have hinjF : Function.Injective (Lie.targetMapLinear f F) := Lie.targetMapLinear_injective f F
  have hinjPt : Function.Injective (H.affinePointsTarget f (CommAlgCat.of F K)) :=
    fun a b h => (cancel_mono f.hom.hom).mp h
  have hΦinj : Function.Injective (leviLieTransport K f) := fun a b h =>
    hinjF (Lie.lieKernelMapLinear_base_injective F K M h)
  have hΦfix : ∀ (Y : Additive (lieKernel H F)) (σ : K ≃ₐ[F] K),
      σ • leviLieTransport K f Y = leviLieTransport K f Y := fun Y σ =>
    Lie.lieKernelMapLinear_base_fixed F K M _ σ
  have hmemimg : ∀ g : GeometricLie.Points K M, g ∈ N.map (MulAut.conj y).toMonoidHom ↔
      ∃ h, H.affinePointsTarget f (CommAlgCat.of F K) h = g := by
    intro g
    rw [← himg]
    rfl
  obtain ⟨w₀, hw₀⟩ := hWne
  obtain ⟨n₀, hn₀N, hn₀⟩ := hW w₀ hw₀
  -- The transport of a member of `V` is a conjugate of the image of a member of `W`
  -- by the image of a geometric point of `H`.
  have hconj : ∀ Y ∈ V, ∃ w ∈ W, ∃ h : GeometricLie.Points K H,
      leviLieTransport K f Y =
        H.affinePointsTarget f (CommAlgCat.of F K) h • Lie.targetMapLinear f K w := by
    intro Y hY
    obtain ⟨w, hw, g, hg⟩ := (hV Y).mp hY
    refine ⟨w, hw, g⁻¹, ?_⟩
    rw [transport_eq, ← target_adjoint, ← hg]
    change _ = Lie.targetMapLinear f K (g⁻¹ • g • _)
    rw [inv_smul_smul]
  have hmaps : Set.MapsTo (leviLieTransport K f) V C := by
    intro Y hY
    refine ⟨hΦfix Y, ?_⟩
    obtain ⟨w, hw, h, hh⟩ := hconj Y hY
    obtain ⟨n₁, hn₁N, hn₁⟩ := hW w hw
    obtain ⟨m, hmN, hm⟩ := (hmemimg _).mpr ⟨h, rfl⟩
    refine ⟨m * n₁, N.mul_mem hmN hn₁N, ?_⟩
    rw [hh, ← hm, mul_smul, hn₁, smul_smul, smul_smul]
    congr 1
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  have hsurj : Set.SurjOn (leviLieTransport K f) V C := by
    rintro Z ⟨hZfix, n, hnN, hn⟩
    obtain ⟨h, hh⟩ := (hmemimg (y * (n * n₀⁻¹) * y⁻¹)).mp
      ⟨n * n₀⁻¹, N.mul_mem hnN (N.inv_mem hn₀N), by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]⟩
    set X : Additive (lieKernel H K) := h • w₀ with hX
    have hXZ : Lie.targetMapLinear f K X = Z := by
      rw [hX, target_adjoint, hh, mul_smul, ← hn₀, smul_smul, mul_assoc y,
        inv_mul_cancel_right, mul_smul, hn, smul_inv_smul]
    have hXfix : X ∈ Lie.coefficientFixedLie F K H := by
      intro σ
      apply hinjK
      change Lie.targetMapLinear f K (σ • X) = _
      rw [← target_galois, hXZ, hZfix σ]
    obtain ⟨Y, hY⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K H ⟨X, hXfix⟩
    have hYX : lieKernelMapLinear H (Algebra.ofId F K) Y = X := hY
    refine ⟨Y, (hV Y).mpr ⟨w₀, hw₀, h⁻¹, ?_⟩, ?_⟩
    · rw [hYX, hX]
      exact inv_smul_smul h w₀
    · rw [transport_eq, hYX]
      exact hXZ
  have hrat : rationalConjugate j N y =
      (H.affinePointsTarget f (CommAlgCat.of F F)).range.map j := by
    ext n
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨g, hg⟩ := (hmemimg (j m)).mp hm
      have hgfix : g ∈ GaloisPoint.fixedSubgroup F K H := by
        intro σ
        apply hinjPt
        rw [target_conjugate, hg]
        exact GaloisPoint.conjugate_extend F K M σ m
      obtain ⟨r, rfl⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K H g).mpr hgfix
      refine ⟨H.affinePointsTarget f (CommAlgCat.of F F) r, ⟨r, rfl⟩, ?_⟩
      rw [← target_extend, hg]
    · rintro ⟨m, ⟨r, rfl⟩, rfl⟩
      refine ⟨H.affinePointsTarget f (CommAlgCat.of F F) r, ?_, rfl⟩
      exact (hmemimg _).mpr ⟨GaloisPoint.extend F K H r, target_extend f r⟩
  have hratmem : ∀ n ∈ rationalConjugate j N y, ∃ r : Lie.AffinePoints H F,
      n = j (H.affinePointsTarget f (CommAlgCat.of F F) r) := by
    intro n hn
    rw [hrat] at hn
    obtain ⟨m, ⟨r, rfl⟩, rfl⟩ := hn
    exact ⟨r, rfl⟩
  refine ⟨⟨hmaps, hΦinj.injOn, hsurj⟩, transport_adjoint f, hrat, ?_, ?_, ?_⟩
  · rintro Z ⟨Y, hY, rfl⟩
    exact hmaps (hSV hY)
  · intro Z hZ
    obtain ⟨Y, hY, rfl⟩ := hsurj hZ
    obtain ⟨Y', hY', r, rfl⟩ := hcov Y hY
    refine ⟨leviLieTransport K f Y', ⟨Y', hY', rfl⟩,
      j (H.affinePointsTarget f (CommAlgCat.of F F) r), ?_, (transport_adjoint f r Y').symm⟩
    rw [hrat]
    exact ⟨_, ⟨r, rfl⟩, rfl⟩
  · rintro Z ⟨Y, hY, rfl⟩ Z' ⟨Y', hY', rfl⟩ n hn hnZ
    obtain ⟨r, rfl⟩ := hratmem n hn
    rw [← transport_adjoint] at hnZ
    rw [huniq Y hY Y' hY' r (hΦinj hnZ)]

end Langlands.Endoscopy.Weighted
