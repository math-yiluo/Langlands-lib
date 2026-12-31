import Langlands.Endoscopy.Tempered.KostantOrbitSelectionStatement
import Langlands.Endoscopy.Tempered.RationalKostantRayProof
import Langlands.Endoscopy.Tempered.StableKostantChartProof
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Identification of the incident representative via the rational slice -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Filter Weighted StableOrbit
open scoped _root_.CategoryTheory.MonObj _root_.Topology RationalLie GeometricLie

universe u v w i

private theorem orbit_index {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {G : Type v} [Group G] {H : Type*} [Group H] {V : Type w} [AddCommGroup V] [Module F V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul F V] [MulAction G V]
    {W : Type*} [AddCommGroup W] [Module F W] [TopologicalSpace W] [IsModuleTopology F W]
    [MulAction H W] (φ : G ≃* H) (A : V ≃ₗ[F] W) (ha : ∀ g y, A (g • y) = φ g • A y)
    (x y : V) (s : Fˣ) (α : ℕ → H) {I : Type i} (X : I → V) (i₀ : I)
    (ht : Tendsto (fun n : ℕ => (s ^ 2) ^ n • (α n • A y)) atTop (𝓝 (A x)))
    (hc : ∃ i, ∃ g : G, g⁻¹ • X i = y)
    (hi : ∀ i, x ∈ closure (Set.range (fun q : ℕ × G => (s ^ 2) ^ q.1 • (q.2⁻¹ • X i))) ↔ i = i₀) :
    ∀ i, (∃ g : G, g • X i = y) ↔ i = i₀ := by
  have hcont : Continuous A.symm := IsModuleTopology.continuous_of_linearMap A.symm.toLinearMap
  have lim := (hcont.tendsto (A x)).comp ht
  rw [LinearEquiv.symm_apply_apply] at lim
  have forward (i : I) (g : G) (hg : g • X i = y) : i = i₀ := by
    apply (hi i).mp
    apply mem_closure_of_tendsto lim
    filter_upwards with n
    refine ⟨(n, (φ.symm (α n) * g)⁻¹), ?_⟩
    change (s ^ 2) ^ n • (((φ.symm (α n) * g)⁻¹)⁻¹ • X i) =
      A.symm ((s ^ 2) ^ n • (α n • A y))
    rw [inv_inv, mul_smul, hg]
    apply A.injective
    rw [LinearEquiv.apply_symm_apply, Units.smul_def, Units.smul_def]
    rw [map_smul, ha, MulEquiv.apply_symm_apply]
  obtain ⟨j, g, hg⟩ := hc
  have hj := forward j g⁻¹ hg
  exact fun i => ⟨fun ⟨h, hh⟩ => forward i h hh,
    fun hi => ⟨g⁻¹, by rw [hi.trans hj.symm, hg]⟩⟩

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 60000

theorem kostantOrbitSelection : KostantOrbitSelectionStatement.{u,v,w,i} := by
  intro F K _ _ _ _ _ _ _ M _ _ P _ hp hc p e B G _ V _ _ _ _ _ _ φ A ha J ρ
  refine ⟨fun g σ => GaloisPoint.conjugate_extend F K M σ _, ?_, ?_⟩
  · intro g y
    unfold J
    rw [ha, GeometricLie.extend_smul]
    rfl
  intro z x s I X i₀ hx hs horb hcover hi
  have stable (σ : K ≃ₐ[F] K) : ∃ g : B, g • e z.vector = σ • e z.vector := by
    obtain ⟨g, hg⟩ := horb i₀
    refine ⟨(σ • g) * g⁻¹, ?_⟩
    rw [← hg, mul_smul, inv_smul_smul, smul_distrib_smul, (J (X i₀)).property σ]
  obtain ⟨C, hG, hL, y₀, ⟨hY, g, hg⟩, -⟩ := stableKostantChart F K M P hp hc z stable
  obtain ⟨y, rfl⟩ := A.surjective y₀
  refine ⟨C, hG, hL, y, hY, ⟨g, hg⟩, ?_, ?_⟩
  · choose d hd using horb
    have he (i : I) : ((d i)⁻¹ * g) • (J y).val = (J (X i)).val := by
      rw [mul_smul, show g • (J y).val = e z.vector from hg, ← hd i, inv_smul_smul]
    exact ⟨fun i => ⟨(d i)⁻¹ * g, by rw [he i]; exact (J (X i)).property⟩, he⟩
  · obtain ⟨x₀, α, -, hu, hlim⟩ := rationalKostantRay.{u,0,0} F K M P hp hc
    have hxe := hu (A x) hx
    let := moduleTopology F (RationalLie.Space M)
    let := IsModuleTopology.isTopologicalAddGroup F (RationalLie.Space M)
    rw [hL] at hY
    have ht := (hlim s hs (A y) hY.1).1
    rw [← hxe] at ht
    exact orbit_index φ A ha x y s (fun n => α (s ^ n)) X i₀ ht (hcover y ⟨g, hg⟩) hi

end Langlands.Endoscopy.Tempered
