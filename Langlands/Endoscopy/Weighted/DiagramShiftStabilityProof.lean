import Langlands.Endoscopy.Weighted.DiagramShiftStability
import Langlands.Endoscopy.Weighted.DiagramLeviShiftProof
import Langlands.Endoscopy.Weighted.DiagramToralTransportProof

/-! # The geometric orbit of a central shift: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped GeometricLie CategoryTheory.MonObj TensorProduct

namespace DiagramShiftStabilityProof

/-- Change of coefficients commutes with postcomposition by a homomorphism. -/
theorem affineMap_target {R : CommRingCat} {G H : GroupScheme (Spec R)} (f : G ⟶ H)
    {A B : Type} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : Lie.AffinePoints G A) :
    Lie.affineMap H φ (x ≫ f.hom.hom) = Lie.affineMap G φ x ≫ f.hom.hom := by
  rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

end DiagramShiftStabilityProof

set_option maxHeartbeats 1000000 in
open DiagramShiftStabilityProof StableToralClassProof DiagramLieCoverTorus in
/-- The orbit of the toral image in the original Lie algebra depends only on the barred
stable class and the transported central term, and it is Galois stable. -/
theorem diagramShiftStability : DiagramShiftStabilityStatement := by
  intro F K _ _ _ _ _ M _ m a h b g p n L I D i f N hT u v w X U hreg hU Zbar hZbar Z hZ Z₀ hZ₀
  have hZc : IsDiagramCentralLie n.pin (D.center.baseChange K w) Z :=
    ((diagramLeviShift D u v w hreg Zbar hZbar hU).2.2 Z hZ).1
  obtain ⟨hpoint, -, -, hUc⟩ := (diagramInnerClass I).2.2 u v w hreg
  obtain ⟨hfix, -, -, -⟩ := hUc hU
  let t₀ := L.barredPoint u v
  obtain ⟨P₀, hP₀⟩ : ∃ P, P = vec p.pin (I.point t₀) := ⟨_, rfl⟩
  obtain ⟨V₁, hV₁def⟩ : ∃ V, V = vec n.pin (D.point u v w) := ⟨_, rfl⟩
  have hV₁ : V₁ = D.geometricShift Z P₀ := by
    rw [hV₁def, hP₀]
    show vec n.pin (D.point u v w) = Lie.targetMapLinear D.f K (vec p.pin (I.point t₀)) +
      lieKernelMapLinear n.group (Algebra.ofId F K) Z
    rw [← DiagramLeviShiftProof.liePoint_eq D u v w, diagramLiePoint, map_add,
      DiagramLeviCoverProof.vec_torus D.torus, ← DiagramLieCoverClass.central_eq hZc, hpoint]
  have hP₀mem : P₀ ∈
      diagramTorusImages p (M := p.group) p.pin.toSplitPinning.inclusion (I.point t₀) := by
    rw [hP₀]
    exact ⟨tangent p.pin _, coord_tangent p.pin _, rfl⟩
  -- every toral representative is conjugate to the one of the barred point
  have hconj : ∀ t, (U ∩ stableToralClass h.pin t).Nonempty →
      ∀ X' ∈ diagramTorusImages p (M := p.group) p.pin.toSplitPinning.inclusion (I.point t),
        ∃ q : Lie.AffinePoints p.group K, adjoint p.group K q X' = P₀ := by
    rintro t ⟨Y, hYU, hYt⟩ X' ⟨s, hs, rfl⟩
    have ho := DiagramInnerClassProof.orbit_point I (orbit_eq_of_mem h.pin hYt hYU)
    rw [hP₀]
    exact conj_of_orbit_eq p.pin ho hs (coord_tangent p.pin _)
  -- the Galois conjugates of the toral representative are conjugate to it
  have hgal : ∀ σ : K ≃ₐ[F] K, ∃ q : Lie.AffinePoints p.group K,
      adjoint p.group K q (lieKernelMapLinear p.group σ.toAlgHom P₀) = P₀ := by
    intro σ
    rw [hP₀]
    exact galois_conj_of_fixed p.pin hfix (coord_tangent p.pin (I.point t₀)) σ
  -- the shift of a conjugate is the conjugate of the shift
  have hshift : ∀ (q : Lie.AffinePoints p.group K) (X' : Additive (lieKernel p.group K)),
      adjoint p.group K q X' = P₀ →
      D.geometricShift Z X' = adjoint n.group K (q⁻¹ ≫ D.f.hom.hom) V₁ := by
    intro q X' hq
    have hX' : X' = adjoint p.group K q⁻¹ P₀ := by rw [← hq, adjoint_inv_apply]
    subst hX'
    rw [hV₁]
    simp only [DiagramShiftData.geometricShift]
    rw [map_add, DiagramLieCoverClass.adjoint_target, hZc.2]
  -- the torus transport at the identity
  obtain ⟨Z₁, hZ₁, hrest⟩ := diagramToralTransport g i (diagramSecondCoordinates K L.C (u, v, w))
  have hZ₀₁ : Z₀ = Z₁ := by
    have h' : Z₀ ∈ ({Z₁} : Set (Additive (lieKernel M K))) := by
      rw [← hZ₁]
      exact hZ₀
    exact h'
  subst hZ₀₁
  obtain ⟨-, -, htr⟩ := hrest n f D.inner N 1 hT
  have hV₁mem : V₁ ∈ diagramTorusImages (M := n.group) n n.pin.toSplitPinning.inclusion
      (diagramToralPoint n.datum K
        (D.inner.toLinearMap.baseChange K (diagramSecondCoordinates K L.C (u, v, w)))) := by
    rw [hV₁def]
    exact ⟨tangent n.pin _, coord_tangent n.pin _, rfl⟩
  obtain ⟨a₀, ha₀N, ha₀⟩ := htr V₁ hV₁mem
  rw [inv_one, map_one, Module.End.one_apply] at ha₀
  obtain ⟨c, hc⟩ := MonoidHom.mem_range.mp ha₀N
  subst hc
  refine ⟨Set.ext fun V => ⟨?_, ?_⟩, fun σ => ?_⟩
  · rintro ⟨t, ht, X', hX', r, rfl⟩
    obtain ⟨q, hq⟩ := hconj t ht X' hX'
    refine ⟨n.group.affinePointsTarget f (CommAlgCat.of F K) (r * (q⁻¹ ≫ D.f.hom.hom)) *
      n.group.affinePointsTarget f (CommAlgCat.of F K) c, N.mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩, ?_⟩
    change adjoint M K _ Z₀ =
      Lie.targetMapLinear f K (adjoint n.group K r (D.geometricShift Z X'))
    rw [hshift q X' hq, ← adjoint_mul_apply, lieKernelHomLinear_adjoint, ← ha₀,
      ← adjoint_mul_apply]
    rfl
  · rintro ⟨r', ⟨b', rfl⟩, rfl⟩
    refine ⟨t₀, ?_, P₀, hP₀mem, b' * c⁻¹, ?_⟩
    · obtain ⟨Y, hY⟩ := hU
      exact ⟨Y, hY, hY⟩
    · change Lie.targetMapLinear f K (adjoint n.group K (b' * c⁻¹) (D.geometricShift Z P₀)) =
        adjoint M K (n.group.affinePointsTarget f (CommAlgCat.of F K) b') Z₀
      have hpt : (b' * c⁻¹) ≫ f.hom.hom * n.group.affinePointsTarget f (CommAlgCat.of F K) c =
          n.group.affinePointsTarget f (CommAlgCat.of F K) b' := by
        change n.group.affinePointsTarget f (CommAlgCat.of F K) (b' * c⁻¹) *
          n.group.affinePointsTarget f (CommAlgCat.of F K) c = _
        rw [← map_mul, inv_mul_cancel_right]
      rw [← hV₁, lieKernelHomLinear_adjoint, ← ha₀, ← adjoint_mul_apply, hpt]
  · obtain ⟨q, hq⟩ := hgal σ
    have hσV : lieKernelMapLinear n.group σ.toAlgHom V₁ =
        adjoint n.group K (q⁻¹ ≫ D.f.hom.hom) V₁ := by
      rw [← hshift q (lieKernelMapLinear p.group σ.toAlgHom P₀) hq, hV₁]
      simp only [DiagramShiftData.geometricShift]
      rw [map_add, lieKernelMapLinear_targetMapLinear, Lie.lieKernelMapLinear_base_fixed]
    have hZ₀' : Z₀ = adjoint M K (c⁻¹ ≫ f.hom.hom) (Lie.targetMapLinear f K V₁) := by
      have h1 : (c⁻¹ ≫ f.hom.hom) * n.group.affinePointsTarget f (CommAlgCat.of F K) c = 1 := by
        change n.group.affinePointsTarget f (CommAlgCat.of F K) c⁻¹ *
          n.group.affinePointsTarget f (CommAlgCat.of F K) c = 1
        rw [← map_mul, inv_mul_cancel, map_one]
      rw [← ha₀, ← adjoint_mul_apply, h1, map_one, Module.End.one_apply]
    refine ⟨n.group.affinePointsTarget f (CommAlgCat.of F K) (Lie.affineMap n.group σ.toAlgHom c⁻¹) *
        n.group.affinePointsTarget f (CommAlgCat.of F K) (q⁻¹ ≫ D.f.hom.hom) *
        n.group.affinePointsTarget f (CommAlgCat.of F K) c,
      N.mul_mem (N.mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩) ⟨_, rfl⟩, ?_⟩
    change lieKernelMapLinear M σ.toAlgHom Z₀ = adjoint M K _ Z₀
    have e1 : lieKernelMapLinear M σ.toAlgHom (Lie.targetMapLinear f K V₁) =
        Lie.targetMapLinear f K (lieKernelMapLinear n.group σ.toAlgHom V₁) :=
      lieKernelMapLinear_targetMapLinear f σ.toAlgHom V₁
    have e2 : Lie.affineMap M σ.toAlgHom (c⁻¹ ≫ f.hom.hom) =
        Lie.affineMap n.group σ.toAlgHom c⁻¹ ≫ f.hom.hom :=
      affineMap_target f σ.toAlgHom c⁻¹
    have e3 : Lie.targetMapLinear f K (adjoint n.group K (q⁻¹ ≫ D.f.hom.hom) V₁) =
        adjoint M K ((q⁻¹ ≫ D.f.hom.hom) ≫ f.hom.hom) (Lie.targetMapLinear f K V₁) :=
      lieKernelHomLinear_adjoint f _ V₁
    conv_lhs => rw [hZ₀', adjoint_naturality, e2, e1, hσV, e3, ← ha₀]
    rw [adjoint_mul_apply, adjoint_mul_apply]
    rfl

end Langlands.Endoscopy.Weighted
