import Langlands.Representation.Archimedean.AdmissibleGKSchur
import Langlands.Representation.Archimedean.EnvelopingInduction
import Langlands.Representation.Archimedean.RealGKInfinitesimalCharacter
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersStatement

/-! # Characters of irreducible admissible representations -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean
open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G]

private theorem isAdmissibleGKModule_of_submodule
    {π : FrechetRepresentation.{v, w} G} {K : Subgroup G} {F : Submodule ℂ π.Space}
    (ρ : Representation ℂ K F)
    (hρ : ∀ (k : K) (x : F), (ρ k x : π.Space) = π.action (k : G) x)
    (hadm : IsAdmissibleLC π.action K) : IsAdmissibleGKModule ρ := by
  intro d τ hτ
  let ρ₀ := π.linearRepresentation.comp K.subtype
  let P := gkIntertwiners ρ d τ
  let Q := gkIntertwiners ρ₀ d τ
  have : FiniteDimensional ℂ Q := hadm d τ hτ
  let j : P →ₗ[ℂ] Q :=
    LinearMap.codRestrict Q ((LinearMap.llcomp ℂ _ _ _ F.subtype).comp P.subtype) fun f => by
      intro k x
      change (f.val (τ k *ᵥ x) : π.Space) = π.action (k : G) (f.val x)
      rw [f.prop k x, hρ]
  refine FiniteDimensional.of_injective j fun f g h => ?_
  exact Subtype.ext (LinearMap.ext fun x =>
    Subtype.val_injective (congrArg (fun q : Q => q.val x) h))

private theorem center_acts_scalar (π : FrechetRepresentation.{v, w} G) {K : Subgroup G}
    (hirr : IsTopologicallyIrreducibleLC π.action) (hadm : IsAdmissibleLC π.action K)
    {v : kFiniteVectors π.linearRepresentation K} (hv : v ≠ 0) (z : Subgroup.center G) :
    ∃ c : ℂ, ∀ x : π.Space, π.linearRepresentation (z : G) x = c • x := by
  let ρ₀ : Representation ℂ K π.Space := π.linearRepresentation.comp K.subtype
  let ρK := FiniteVectors.representation ρ₀
  have hfin (x : kFiniteVectors π.linearRepresentation K) : FiniteVectors.IsFiniteVector ρK x :=
    (FiniteVectors.isFiniteVector_map_iff (FiniteVectors.inclusion ρ₀)
      (FiniteVectors.inclusion_injective ρ₀) x).mp x.property
  have hcont (x : kFiniteVectors π.linearRepresentation K)
      (ℓ : kFiniteVectors π.linearRepresentation K →ₗ[ℂ] ℂ) :
      Continuous fun k : K => ℓ (ρK k x) := by
    let F := FiniteVectors.orbitSpan ρK x
    have : FiniteDimensional ℂ F := hfin x
    let orbit (k : K) : F := ⟨ρK k x, FiniteVectors.action_mem_orbitSpan ρK k x⟩
    have hambient : Continuous fun k : K => π.action (k : G) (x : π.Space) :=
      π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
    have horbit : Continuous orbit := (hambient.subtype_mk _).subtype_mk _
    exact (ℓ.comp F.subtype).continuous_of_finiteDimensional.comp horbit
  let T := Representation.IntertwiningMap.centralMul π.linearRepresentation (z : G) z.property
  let TK : ρ₀.IntertwiningMap ρ₀ :=
    ⟨T.toLinearMap, fun k => T.isIntertwining' (k : G)⟩
  let S := FiniteVectors.map TK
  have hS (k : K) : ρK k * S.toLinearMap = S.toLinearMap * ρK k :=
    LinearMap.ext fun x => (Representation.IntertwiningMap.isIntertwining _ _ S k x).symm
  obtain ⟨c, x, hx, hcx⟩ := InfinitesimalCharacter.exists_eigenvector_of_commute
    ρK hfin hcont (isAdmissibleGKModule_of_submodule ρK (fun _ _ => rfl) hadm)
    S.toLinearMap hS hv
  let D := π.action (z : G) - c • ContinuousLinearMap.id ℂ π.Space
  have hker (y : π.Space) : y ∈ D.ker ↔ π.action (z : G) y = c • y := by
    simp [D, sub_eq_zero]
  have hxker : (x : π.Space) ∈ D.ker :=
    (hker x).mpr (congrArg Subtype.val hcx)
  have hstable (g : G) (y : π.Space) (hy : y ∈ D.ker) : π.action g y ∈ D.ker := by
    apply (hker _).mpr
    change π.linearRepresentation (z : G) (π.linearRepresentation g y) =
      c • π.linearRepresentation g y
    have hT : π.linearRepresentation (z : G) (π.linearRepresentation g y) =
        π.linearRepresentation g (π.linearRepresentation (z : G) y) :=
      Representation.IntertwiningMap.isIntertwining _ _ T g y
    rw [hT, show π.linearRepresentation (z : G) y = c • y from (hker y).mp hy, map_smul]
  have htop : D.ker = ⊤ := (hirr.2 D.ker D.isClosed_ker hstable).resolve_left fun hbot => by
    apply hx
    apply Subtype.ext
    simpa [hbot] using hxker
  exact ⟨c, fun y => (hker y).mp (htop ▸ Submodule.mem_top)⟩

variable [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G)

private theorem centralCharacter_of_nonzero_kFiniteVector
    (hirr : IsTopologicallyIrreducibleLC π.action)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    {v : kFiniteVectors π.linearRepresentation R.maximalCompact} (hv : v ≠ 0) :
    ∃ χ : Subgroup.center G →* ℂˣ, Continuous χ ∧
      HasCentralCharacter R π.linearRepresentation χ := by
  classical
  choose c hc using center_acts_scalar π hirr hadm hv
  have hv₀ : (v : π.Space) ≠ 0 := fun h => hv (Subtype.ext h)
  have hc₀ (z : Subgroup.center G) : c z ≠ 0 := by
    intro hz
    apply hv₀
    calc
      (v : π.Space) = π.linearRepresentation (↑(z⁻¹ * z) : G) v := by simp
      _ = π.linearRepresentation (z⁻¹ : Subgroup.center G)
            (π.linearRepresentation (z : G) v) := by
        rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
      _ = 0 := by rw [hc z, hz, zero_smul, map_zero]
  have hemb := (isClosedEmbedding_smul_left (𝕜 := ℂ) hv₀).isEmbedding
  let χ : Subgroup.center G →* ℂˣ :=
    { toFun := fun z => Units.mk0 (c z) (hc₀ z)
      map_one' := Units.ext (hemb.injective (by simpa using (hc 1 v).symm))
      map_mul' := fun z z' => Units.ext (hemb.injective (by
        change c (z * z') • (v : π.Space) = (c z * c z') • (v : π.Space)
        rw [← hc (z * z'), Subgroup.coe_mul, map_mul, Module.End.mul_apply, hc z, hc z',
          mul_smul])) }
  refine ⟨χ, Units.isEmbedding_val₀.continuous_iff.mpr (hemb.continuous_iff.mpr ?_), hc⟩
  have h : Continuous fun z : Subgroup.center G => π.action (z : G) (v : π.Space) :=
    π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  convert h using 1
  exact funext fun z => (hc z v).symm

private theorem centralCharacter_of_kFinite_dense
    (hirr : IsTopologicallyIrreducibleLC π.action)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hdense : (kFiniteVectors π.linearRepresentation R.maximalCompact).topologicalClosure = ⊤) :
    ∃ χ : Subgroup.center G →* ℂˣ, Continuous χ ∧
      HasCentralCharacter R π.linearRepresentation χ := by
  have : Nontrivial π.Space := hirr.1
  have hne : kFiniteVectors π.linearRepresentation R.maximalCompact ≠ ⊥ := by
    intro hbot
    have hclosed : IsClosed ((⊥ : Submodule ℂ π.Space) : Set π.Space) := by
      simpa only [Submodule.bot_coe] using isClosed_singleton (X := π.Space) (x := 0)
    rw [hbot, hclosed.submodule_topologicalClosure_eq] at hdense
    exact bot_ne_top hdense
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact centralCharacter_of_nonzero_kFiniteVector R π hirr hadm (v := ⟨x, hx⟩)
    (fun h => hx₀ (congrArg Subtype.val h))

private theorem pairAdjoint_eq_complexAdjoint (k : R.maximalCompact) (x : R.complexLieAlgebra) :
    R.pairAdjoint k x = R.complexAdjoint (k : G) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a X =>
    rw [R.pairAdjoint_tmul, R.complexAdjoint_tmul]
    congr 1
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem compact_enveloping_covariance
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (h : IsHarishChandraModuleOf R π ρ dπ) (k : R.maximalCompact)
    (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :
    ρ k * envelopingAction dπ z =
      envelopingAction dπ (R.envelopingAdjoint (k : G) z) * ρ k := by
  obtain ⟨_, _, _, _, _, hcov⟩ := h
  induction z using InfinitesimalCharacter.envInduction with
  | algebraMap c =>
    simp only [AlgEquiv.commutes, AlgHom.commutes]
    exact (Algebra.commutes c (ρ k)).symm
  | ι x =>
    rw [R.envelopingAdjoint_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    refine LinearMap.ext fun y => ?_
    simpa only [Module.End.mul_apply, R.harishChandraPair_ad, pairAdjoint_eq_complexAdjoint R]
      using hcov k x y
  | mul a b ha hb =>
    simp only [map_mul]
    rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb =>
    simp only [map_add, mul_add, add_mul, ha, hb]

private theorem envelopingAction_eq_scalar
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (h : IsHarishChandraModuleOf R π ρ dπ)
    (hirr : IsIrreducibleGKModule ρ dπ) (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (hc : z ∈ R.envelopingCenter)
    (hfix : ∀ g : G, R.envelopingAdjoint g z = z) :
    ∃ c : ℂ, envelopingAction dπ z =
      algebraMap ℂ (Module.End ℂ (harishChandraSpace R π)) c := by
  have ⟨hρ, _, hfin, hcont, _, _⟩ := h
  refine hirr.exists_eq_algebraMap_of_commute (isAdmissibleGKModule_of_submodule ρ hρ hadm)
    hfin hcont (envelopingAction dπ z) (fun k => ?_) (fun X => ?_)
  · show envelopingAction dπ z * ρ k = ρ k * envelopingAction dπ z
    rw [compact_enveloping_covariance R π h k z, hfix]
  · apply Commute.symm
    change dπ X * envelopingAction dπ z = envelopingAction dπ z * dπ X
    have hX := congrArg (envelopingAction dπ)
      ((Subalgebra.mem_center_iff.mp hc) (UniversalEnvelopingAlgebra.ι ℂ X))
    simpa only [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] using hX

/-- An irreducible admissible Fréchet representation has a continuous central character.
On its Harish-Chandra module the adjoint-fixed enveloping centre acts by scalars, and in
inner type the full enveloping centre does so (Borel–Wallach 2000, 0.2.5 and 0.2.7). -/
theorem irreducibleAdmissibleCharacters :
    IrreducibleAdmissibleCharactersStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R π hirr hadm
  constructor
  · apply centralCharacter_of_kFinite_dense R π hirr hadm
    simpa only [top_inf_eq] using
      (topologicalClosure_inf_kFiniteVectors R π ⊤ isClosed_univ
        (fun _ _ _ => Submodule.mem_top))
  · intro ρ dπ hHC
    have hs := admissibleFiniteVectorsSmooth 𝔸 G R π hadm
    have hirrGK := (hs.2 ρ dπ hHC).1.mp hirr
    have hscalar := envelopingAction_eq_scalar R π hHC hirrGK hadm
    refine ⟨?_, hscalar⟩
    intro hR z hz
    exact hscalar z hz fun g => innerTypeEnvelopingCenter 𝔸 G R hR g z hz

end Langlands.RealReductive
