import Langlands.Endoscopy.Weighted.DiagramLieCoverTorus
import Langlands.Endoscopy.Weighted.DiagramLieCoverLie
import Langlands.BruhatTits.IntegralModels.UnramifiedModelFamily
import Langlands.GroupScheme.Absolute.RegularCocharacterMaximal
import Langlands.GroupScheme.Lie.ElementCentralizerTangent
import Langlands.GroupScheme.Reductive.RootKernelCenter

/-! # Rational toral classes along a simply connected derived cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Opposite
open Nonstandard CentralProjection
open scoped _root_.CategoryTheory.MonObj TensorProduct

namespace DiagramLieCoverClass

open StableToralClassProof Ngo DiagramLieCoverTorus

variable {F K : Type} [Field F] [Field K] [Algebra F K]

local instance baseChangeAffine {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom (algebraBaseMap F K))
  infer_instance

variable {G A : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom A.X.hom]

theorem adjoint_target (f : A ⟶ G) (a : Lie.AffinePoints A K)
    (W : Additive (lieKernel A K)) :
    adjoint G K (a ≫ f.hom.hom) (Lie.targetMapLinear f K W) =
      Lie.targetMapLinear f K (adjoint A K a W) :=
  Additive.toMul.injective (Lie.targetMap_conjugation f a W.toMul).symm

/-- The toral vector of the cover maps to the toral vector of the image torus point. -/
theorem vec_baseChange [LocallyOfFiniteType A.X.hom] [LocallyOfFiniteType G.X.hom]
    {a : GaloisPinningData F K A} {d : GaloisPinningData F K G} {f : A ⟶ G}
    {e : (pinningDatum a).Y →ₗ[ℤ] (pinningDatum d).Y}
    {j : (pinningDatum a).I ≃ (pinningDatum d).I}
    (hc : IsDiagramLieCover a d f e j) (x : K ⊗[ℤ] (pinningDatum a).Y) :
    vec d (diagramToralPoint (pinningDatum d) K (e.baseChange K x)) =
      Lie.targetMapLinear f K (vec a (diagramToralPoint (pinningDatum a) K x)) := by
  have h := DiagramCentersProof.tensor_ext K
    (F := vec d ∘ₗ diagramToralPoint (pinningDatum d) K ∘ₗ e.baseChange K)
    (G := Lie.targetMapLinear f K ∘ₗ vec a ∘ₗ diagramToralPoint (pinningDatum a) K) fun y => by
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
      rw [vec_cocharacter, vec_cocharacter, ← Lie.kernelBaseChangeLinearEquiv_target]
      congr 1
      apply Additive.toMul.injective
      apply Subtype.ext
      show ((Lie.gmInfinitesimal (1 : K)).val ≫ (CommGroupScheme.groupHom (e y)).hom.hom) ≫
          d.toSplitPinning.inclusion.hom.hom =
        (((Lie.gmInfinitesimal (1 : K)).val ≫ (CommGroupScheme.groupHom y).hom.hom) ≫
          a.toSplitPinning.inclusion.hom.hom) ≫
            ((GroupScheme.baseChange (algebraBaseMap F K)).map f).hom.hom
      have h2 := congrArg (fun φ => (Lie.gmInfinitesimal (1 : K)).val ≫ φ.hom.hom) (hc.torus y)
      simp only [Grp.comp_hom_hom] at h2 ⊢
      exact h2.symm
  exact LinearMap.congr_fun h x

/-- The base change of a rational central Lie element is the central toral vector. -/
theorem central_eq {d : GaloisPinningData F K G} {y : DiagramCenter K (pinningDatum d)}
    {Z : Additive (lieKernel G F)} (hZ : IsDiagramCentralLie d y Z) :
    lieKernelMapLinear G (Algebra.ofId F K) Z = vec d (diagramCentralVector d y) := by
  obtain ⟨g, hg⟩ := (mem_iff_vec d _ Z).mp hZ.1
  rw [← hg, hZ.2 g]

/-- The derived cover stays injective on geometric Lie algebras. -/
theorem targetMapLinear_injective_baseChange [CharZero F] {f : A ⟶ G}
    (hcov : ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G) (p : A ⟶ D),
      IsSimplyConnectedDerivedCover i p ∧ f = p ≫ i) :
    Function.Injective (Lie.targetMapLinear f K) := by
  obtain ⟨D, i, p, h, rfl⟩ := hcov
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hK := DiagramLieCoverLie.targetMapLinear_injective (k := K) (h.baseChange_field (K := K))
  intro V W hVW
  apply (Lie.kernelBaseChangeLinearEquiv F K A K).symm.injective
  apply hK
  apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
  rw [← Functor.map_comp, Lie.kernelBaseChangeLinearEquiv_target,
    Lie.kernelBaseChangeLinearEquiv_target, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact hVW

/-- The rational class of `e(x) + y` is the image of the class of `x` translated by the
central element. -/
theorem class_eq [CharZero F] [IsAlgClosure F K] [LocallyOfFiniteType A.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {a : GaloisPinningData F K A} {d : GaloisPinningData F K G} {f : A ⟶ G}
    {e : (pinningDatum a).Y →ₗ[ℤ] (pinningDatum d).Y}
    {j : (pinningDatum a).I ≃ (pinningDatum d).I}
    (hc : IsDiagramLieCover a d f e j)
    (hdec : ∀ g : Lie.AffinePoints G K, ∃ a' : Lie.AffinePoints A K,
      ∃ c : Lie.AffinePoints G K, c ∈ (center G).carrier
        ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of (CommRingCat.of F) K))) ∧
        g = c * (a' ≫ f.hom.hom))
    (x : K ⊗[ℤ] (pinningDatum a).Y) (y : DiagramCenter K (pinningDatum d))
    {Z : Additive (lieKernel G F)} (hZ : IsDiagramCentralLie d y Z) :
    stableToralClass d (diagramLiePoint a d e x y) =
      (fun V => Lie.targetMapLinear f F V + Z) ''
        stableToralClass a (diagramToralPoint (pinningDatum a) K x) := by
  have hU : vec d (diagramLiePoint a d e x y) =
      Lie.targetMapLinear f K (vec a (diagramToralPoint (pinningDatum a) K x)) +
        lieKernelMapLinear G (Algebra.ofId F K) Z := by
    rw [diagramLiePoint, map_add, vec_baseChange hc, central_eq hZ]
  have hbase : ∀ V, lieKernelMapLinear G (Algebra.ofId F K) (Lie.targetMapLinear f F V + Z) =
      Lie.targetMapLinear f K (lieKernelMapLinear A (Algebra.ofId F K) V) +
        lieKernelMapLinear G (Algebra.ofId F K) Z := by
    intro V
    rw [map_add, lieKernelMapLinear_targetMapLinear]
  ext Y
  constructor
  · intro hY
    obtain ⟨g, hg⟩ := (mem_iff_vec d _ Y).mp hY
    obtain ⟨a', c, hcz, rfl⟩ := hdec g
    rw [map_mul, Module.End.mul_apply, Lie.adjoint_eq_self_of_mem_scheme_center G c hcz, hU] at hg
    obtain ⟨V', hV'⟩ : ∃ V', V' = adjoint A K a'⁻¹ (vec a (diagramToralPoint (pinningDatum a) K x)) :=
      ⟨_, rfl⟩
    have h1 : adjoint G K (a' ≫ f.hom.hom) (lieKernelMapLinear G (Algebra.ofId F K) (Y - Z)) =
        Lie.targetMapLinear f K (vec a (diagramToralPoint (pinningDatum a) K x)) := by
      rw [map_sub, map_sub, hg, hZ.2, add_sub_cancel_right]
    have hW : lieKernelMapLinear G (Algebra.ofId F K) (Y - Z) = Lie.targetMapLinear f K V' := by
      rw [← adjoint_inv_apply (a' ≫ f.hom.hom) (lieKernelMapLinear G (Algebra.ofId F K) (Y - Z)),
        h1, ← GrpObj.inv_comp, adjoint_target, hV']
    have hfix : ∀ σ : K ≃ₐ[F] K, lieKernelMapLinear A σ.toAlgHom V' = V' := by
      intro σ
      apply targetMapLinear_injective_baseChange hc.cover
      rw [← lieKernelMapLinear_targetMapLinear, ← hW, Lie.lieKernelMapLinear_base_fixed]
    obtain ⟨V, hV⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K A ⟨V', hfix⟩
    have hV2 : lieKernelMapLinear A (Algebra.ofId F K) V = V' := hV
    refine ⟨V, (mem_iff_vec a _ V).mpr ⟨a', ?_⟩, ?_⟩
    · rw [hV2, hV', ← adjoint_mul_apply, mul_inv_cancel, map_one, Module.End.one_apply]
    · apply Lie.lieKernelMapLinear_base_injective F K G
      rw [hbase, hV2, ← hW, map_sub, sub_add_cancel]
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨g, hg⟩ := (mem_iff_vec a _ V).mp hV
    refine (mem_iff_vec d _ _).mpr ⟨g ≫ f.hom.hom, ?_⟩
    rw [hbase, map_add, adjoint_target, hg, hZ.2, hU]

end DiagramLieCoverClass

end Langlands.Endoscopy.Weighted
