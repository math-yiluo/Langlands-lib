import Langlands.Endoscopy.Weighted.FacetSubsystemMotion
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.LeadingOrbitLevi
import Langlands.Endoscopy.Weighted.LeviHeightProjection
import Langlands.Endoscopy.Weighted.PairedInvariantFrameProof
import Langlands.Endoscopy.Weighted.RealCoroots

/-! # Rational central directions realizing the heights of a restricted chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel Submodule
open scoped TensorProduct RealInnerProductSpace

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace RestrictedHeight

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Every rational-valued height on the rational characters of a chart is the
evaluation of a real direction on which the roots of the chart vanish. -/
theorem exists_real (M : Chart S P) (δ : rationalCharacters M.G →+ ℚ) :
    ∃ φ : RealCocharacters D, (∀ a ∈ S, φ (ratMap D.X (D.datum.root a)) = 0) ∧
      ∀ χ, φ (ratMap D.X (LeviHeight.restrict M.p M.L χ)) = (δ χ : ℝ) := by
  let σ : PUnit.{1} →* D.datum.Aut := 1
  obtain ⟨e, he⟩ := exists_invariantFrame σ (realFrame D)
  obtain ⟨y', hy'⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (LeviHeight.restrict M.p M.L) (ChartHeight.restrict_injective M)
    ((Rat.castHom ℝ).toAddMonoidHom.comp δ)
  let φ : D.XQ →ₗ[ℚ] ℝ := LinearMap.liftBaseChange ℚ y'.toIntLinearMap
  let v := e.symm φ
  let w := (fixedFlat e σ S).orthogonalProjectionOnto v
  refine ⟨e w.val, fun a ha => w.property.1 _ ⟨a, ha, rfl⟩, fun χ => ?_⟩
  have hrel : ∀ z ∈ centerRelations D σ S,
      D.datum.toLinearMap (LeviHeight.restrict M.p M.L χ) z = 0 := by
    let K := LinearMap.ker (D.datum.toLinearMap (LeviHeight.restrict M.p M.L χ))
    have h : centerRelations D σ S ≤ K.toAddSubgroup := by
      apply show _ ≤ K from sup_le (span_le.mpr ?_) (span_le.mpr ?_)
      · rintro _ ⟨g, z, rfl⟩
        change D.datum.toLinearMap (LeviHeight.restrict M.p M.L χ)
          (z - (σ g).coweightEquiv.symm z) = 0
        rw [map_sub, sub_eq_zero]
        have ht := (σ g).toLinearMap_weightEquiv (LeviHeight.restrict M.p M.L χ)
          ((σ g).coweightEquiv.symm z)
        have hfix : (σ g).weightEquiv (LeviHeight.restrict M.p M.L χ) =
            LeviHeight.restrict M.p M.L χ := rfl
        rw [hfix, LinearEquiv.apply_symm_apply] at ht
        exact ht.symm
      · rintro _ ⟨j, hj, rfl⟩
        exact LeviHeight.restrict_coroot M.p M.L χ hj
    exact fun z hz => h hz
  have horth : (fixedFlat e σ S)ᗮ ≤ LinearMap.ker (LeviHeight.characterForm M.p M.L e χ) := by
    rw [← InvariantFrame.relation_space he S, baseChange_span, map_span, Set.image_image,
      Set.image_image]
    apply span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    change e (InvariantFrame.vector e z) (ratMap D.X (LeviHeight.restrict M.p M.L χ)) = 0
    rw [InvariantFrame.eval_vector, hrel z hz, Int.cast_zero]
  have hz := horth (sub_starProjection_mem_orthogonal (K := fixedFlat e σ S) v)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
  have key : e w.val (ratMap D.X (LeviHeight.restrict M.p M.L χ)) =
      e v (ratMap D.X (LeviHeight.restrict M.p M.L χ)) := hz.symm
  have h2 := DFunLike.congr_fun hy' χ
  simp only [AddMonoidHom.comp_apply] at h2
  rw [key]
  simp only [v, LinearEquiv.apply_symm_apply, φ, ratMap, TensorProduct.mk_apply,
    LinearMap.liftBaseChange_tmul, one_smul]
  simpa using h2

/-- A `ℚ`-linear retraction of the reals onto the rationals. -/
theorem exists_retraction : ∃ π : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, π (q : ℝ) = q := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.mpr fun a b hab => by
      simpa only [Algebra.linearMap_apply, eq_ratCast, Rat.cast_inj] using hab)
  refine ⟨g, fun q => ?_⟩
  have h := LinearMap.congr_fun hg q
  simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, eq_ratCast,
    LinearMap.id_apply] using h

end RestrictedHeight

/-- Heights on the rational characters of a restricted chart are evaluations of
rational, transport-fixed directions on which the roots of the subsystem vanish. -/
theorem restrictedHeightStatement : RestrictedHeightStatement.{i,x,y,r,u} := by
  intro D R S k _ _ F _ _ _ _ A B P C M t ht h i hi δ
  obtain ⟨s, hs, hs'⟩ := subsystemTransportStatement ht hi
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  obtain ⟨φ, hφS, hφχ⟩ := RestrictedHeight.exists_real M δ
  obtain ⟨π, hπ⟩ := RestrictedHeight.exists_retraction
  have := Fintype.ofFinite H
  let ψ : D.X →ₗ[ℤ] ℚ := ((π.comp φ).restrictScalars ℤ).comp (ratMap D.X)
  have hψ : ∀ z, ψ z = π (φ (ratMap D.X z)) := fun _ => rfl
  let c : ToralPoint D ℚ :=
    ∑ g : H, (Fintype.card H : ℚ)⁻¹ • ψ.comp (g.val : D.X ≃ₗ[ℤ] D.X).toLinearMap
  have hc : ∀ z, c z = ∑ g : H, (Fintype.card H : ℚ)⁻¹ * ψ (g.val z) := fun z => by
    simp [c]
  have hmem : ∀ g : H, ∃ τ, t.weight τ = g.val := fun g => by
    have hg : (g.val : D.X ≃ₗ[ℤ] D.X) ∈ (H : Set (D.X ≃ₗ[ℤ] D.X)) := g.property
    rw [hH] at hg
    exact hg
  refine ⟨c, fun a => ?_, fun τ z => ?_, fun χ => ?_⟩
  · rw [hc]
    refine Finset.sum_eq_zero fun g _ => ?_
    obtain ⟨τ, hτ⟩ := hmem g
    have e1 : g.val (D.datum.root a) = D.datum.root (s.index τ a) := by
      rw [← hτ]
      have e2 := t.root τ (Set.inclusion h a)
      rw [← hs.index] at e2
      exact e2
    rw [e1, hψ, hφS _ (s.index τ a).property, map_zero, mul_zero]
  · have hw : t.weight τ ∈ H := by
      rw [← SetLike.mem_coe, hH]
      exact ⟨τ, rfl⟩
    rw [hc, hc]
    exact Equiv.sum_comp (Equiv.mulRight (⟨t.weight τ, hw⟩ : H))
      (fun g : H => (Fintype.card H : ℚ)⁻¹ * ψ (g.val z))
  · have hfix : ∀ g : H, g.val (LeviHeight.restrict M.p M.L χ) = LeviHeight.restrict M.p M.L χ := by
      intro g
      obtain ⟨τ, hτ⟩ := hmem g
      rw [← hτ, ← hs.weight τ]
      exact Chart.Realizes.weight_character hs' τ χ
    rw [hc]
    simp only [hfix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_inv_cancel_left₀ hcard, hψ, hφχ, hπ]

end Langlands.Endoscopy.Weighted.Facet
