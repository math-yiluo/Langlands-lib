import Langlands.Endoscopy.Weighted.DiagramLeviClasses
import Langlands.Endoscopy.Weighted.DiagramToralTransportProof
import Langlands.Endoscopy.Weighted.LeviLieClassesProof
import Langlands.Endoscopy.Weighted.RegularToralStabilizerProof
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # Restriction of a transported Lie class to a Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open StableToralClassProof
open scoped _root_.CategoryTheory.MonObj TensorProduct

namespace DiagramLeviClassesProof

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {M H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]

/-- Two vectors mapping to translates of the same vector by `y N` are conjugate
under the subgroup with image `y N y⁻¹`. -/
theorem conjugate_of_images {f : H ⟶ M} (hf : IsClosedSubgroup f)
    {N : Subgroup (M.affinePoints (CommAlgCat.of F K))} {y : M.affinePoints (CommAlgCat.of F K)}
    (hrange : (H.affinePointsTarget f (CommAlgCat.of F K)).range =
      N.map (MulAut.conj y).toMonoidHom)
    {Z : Additive (lieKernel M K)} {u v : Additive (lieKernel H K)}
    (hu : ∃ a ∈ N, adjoint M K a Z = adjoint M K y⁻¹ (Lie.targetMapLinear f K u))
    (hv : ∃ b ∈ N, adjoint M K b Z = adjoint M K y⁻¹ (Lie.targetMapLinear f K v)) :
    ∃ c : Lie.AffinePoints H K, adjoint H K c u = v := by
  obtain ⟨a, ha, hua⟩ := hu
  obtain ⟨b, hb, hvb⟩ := hv
  have hmem : y * (b * a⁻¹) * y⁻¹ ∈ (H.affinePointsTarget f (CommAlgCat.of F K)).range := by
    rw [hrange]
    exact Subgroup.mem_map.mpr ⟨b * a⁻¹, N.mul_mem hb (N.inv_mem ha), rfl⟩
  obtain ⟨c, hc⟩ := hmem
  rw [affinePointsTarget_apply] at hc
  have : Mono f.hom.hom := hf.mono_overHom
  refine ⟨c, Lie.targetMapLinear_injective f K ?_⟩
  rw [← adjoint_comp_targetMapLinear, hc, adjoint_mul_apply, ← hua, adjoint_mul_apply,
    adjoint_mul_apply, adjoint_inv_apply, hvb, ← adjoint_mul_apply, mul_inv_cancel,
    map_one, Module.End.one_apply]

end DiagramLeviClassesProof

open DiagramLeviClassesProof

theorem diagramLeviClasses : DiagramLeviClassesStatement := by
  intro F K _ _ _ _ _ M _ g n i₀ f hn hf e N y he hrange z
  obtain ⟨Z, _, hZ⟩ := diagramToralTransport g i₀ z
  -- This description makes no reference to the chosen cocharacter identification.
  have hclass : ∀ e', IsDiagramTorusTransport g n i₀ f e' N y →
      transportedDiagramClass g n e' z = {Y | ∃ u : Additive (lieKernel n.group K),
        (∃ a ∈ N, adjoint M K a Z = adjoint M K y⁻¹ (Lie.targetMapLinear f K u)) ∧
        ∃ r : Lie.AffinePoints n.group K,
          adjoint n.group K r (lieKernelMapLinear n.group (Algebra.ofId F K) Y) = u} := by
    intro e' he'
    obtain ⟨⟨v, hv⟩, hmem, him⟩ := hZ n f e' N y he'
    apply Set.ext
    intro Y
    rw [transportedDiagramClass, hmem]
    constructor
    · rintro ⟨u, hu, hr⟩
      exact ⟨u, him u hu, hr⟩
    · rintro ⟨u, hu, r, hr⟩
      obtain ⟨c, hc⟩ := conjugate_of_images hf hrange hu (him v hv)
      exact ⟨v, hv, c * r, by rw [adjoint_mul_apply, hr, hc]⟩
  refine ⟨fun e' he' => (hclass e' he').trans (hclass e he).symm, ?_⟩
  intro hreg A a ha r i hi d hd
  have hmap : Set.MapsTo (Lie.targetMapLinear i F) (transportedDiagramClass g r d z)
      (transportedDiagramClass g n e z) := by
    intro x hx
    obtain ⟨_, hmem, him⟩ := hZ r (i ≫ f) d N y hd
    obtain ⟨w, hw, t, ht⟩ := (hmem x).mp hx
    rw [hclass e he]
    refine ⟨Lie.targetMapLinear i K w, ?_, t ≫ i.hom.hom, ?_⟩
    · simpa only [Lie.targetMapLinear_comp, LinearMap.comp_apply] using him w hw
    · rw [lieKernelMapLinear_targetMapLinear, adjoint_comp_targetMapLinear, ht]
  refine ⟨hmap, ?_⟩
  intro x hx
  have hy := hmap hx
  have ht := (regularToralStabilizer n.pin _ hreg _ hy).1
  obtain ⟨hsub, hstab, ⟨χ, hχ, _, hbij⟩, hreps⟩ :=
    leviLieClasses (K := K) hn a ha i hi x ht
  refine ⟨hsub, hstab, ⟨χ, hχ, hbij⟩, ?_⟩
  intro J X hX
  have hV : transportedDiagramClass g r d z = {u | LieConjugateOver K x u} :=
    Set.ext (mem_iff_conjugate r.pin _ hx)
  have hW : transportedDiagramClass g n e z =
      {u | LieConjugateOver K (Lie.targetMapLinear i F x) u} :=
    Set.ext (mem_iff_conjugate n.pin _ hy)
  rw [hV] at hX
  rw [hW]
  exact hreps J X hX

end Langlands.Endoscopy.Weighted
