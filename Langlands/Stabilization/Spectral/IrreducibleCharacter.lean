import Langlands.TraceFormula.TwistedDiscrete.AdaptedFrame
import Langlands.TraceFormula.TwistedDiscrete.SelectionFixedVectors
import Langlands.Global.AdelicIrreducibleSubrepresentationFiniteVectorAutomorphyProof

/-! # Infinitesimal characters of irreducible adelic subrepresentations -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff InnerProductSpace TensorProduct
open Langlands.Analysis Langlands.Archimedean Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

/-- A scalar action on a nonzero space determines a character. -/
theorem exists_character_of_scalarAction {A E : Type*} [Semiring A] [Algebra ℂ A]
    [AddCommGroup E] [Module ℂ E] (D : A →ₐ[ℂ] Module.End ℂ E)
    {x : E} (hx : x ≠ 0) (h : ∀ a, ∃ c : ℂ, ∀ y, D a y = c • y) :
    ∃ χ : A →ₐ[ℂ] ℂ, ∀ a y, D a y = χ a • y := by
  choose c hc using h
  have hinj {a b : ℂ} (h : a • x = b • x) : a = b := smul_left_injective ℂ hx h
  refine ⟨{ toFun := c
            map_one' := hinj (by rw [← hc, map_one, Module.End.one_apply, one_smul])
            map_zero' := hinj (by rw [← hc, map_zero, LinearMap.zero_apply, zero_smul])
            map_mul' := fun a b => hinj (by
              rw [← hc, map_mul, Module.End.mul_apply, hc, hc, mul_smul])
            map_add' := fun a b => hinj (by
              rw [← hc, map_add, LinearMap.add_apply, hc, hc, add_smul])
            commutes' := fun z => hinj (by
              rw [← hc, D.commutes, Module.algebraMap_end_apply, Algebra.algebraMap_self_apply]) },
    hc⟩

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  (hs : SmoothOfRelativeDimension d G.X.hom) (hG : IsConnectedReductive G)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : Representation ℂ (AdelicGroupPoints F G) H) (hu : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hc : ∀ x, Continuous fun g => ρ (ofInfinite F G g) x)
  {V : Submodule ℂ H} (hV : IsIrreducibleSubrepresentation ρ V)

local notation "Ad" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "I" => 𝓘(ℝ, smoothModel F d)

include hG hc hV in
/-- On a closed irreducible summand all smooth vectors have the same infinitesimal character. -/
theorem existsUnique_infinitesimalCharacter :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    letI : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
    ∃! ν : CanonicalInfinitesimalCharacter F G hs,
      HasInfinitesimalCharacter I ρ hu ιi ν V := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let R := boundedAction ρ hu
  have hir : IsIrreducibleSubrepresentation
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp R) V := hV
  let : CompleteSpace V := hV.1.completeSpace_coe
  let π := invariantSubmoduleRepresentation R V (fun g v => hir.2.2.1 g v v.property)
  have hi : IsTopologicallyIrreducible π := irreducible_invariantSubmodule R V hir
  have hp (g : Ad) (x y : V) : ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    (show V →ₗᵢ[ℂ] V from ⟨(π g).toLinearMap, fun u => hu g u⟩).inner_map_map _ _
  let σ := archimedeanAction ρ hu ιi
  let τ := π.comp ιi
  have smooth {w : H} (hw : w ∈ V) (hsw : Langlands.Archimedean.IsSmoothVector I σ w) :
      Langlands.Archimedean.IsSmoothVector I τ (⟨w, hw⟩ : V) :=
    isSmoothVector_invariantSubmodule σ V (fun g v => hV.2.2.1 _ v v.property) ⟨w, hw⟩ hsw
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff V).mp hV.2.1
  obtain ⟨x, hx, hx0, -, hxs⟩ := exists_fixed_smoothVector (A := smoothModel F d)
    ρ hu ιi hc (K := ⊥) (by simp) hV.1 hV.2.2.1 hv hv0 (by simp)
  let x' : Langlands.Archimedean.smoothVectors I τ := ⟨⟨x, hx⟩, smooth hx hxs⟩
  have hn : x' ≠ 0 := fun e =>
    hx0 (congrArg (fun w : Langlands.Archimedean.smoothVectors I τ => (w.val : H)) e)
  let Z := Subalgebra.center ℂ (AdelicEnvelopingAlgebra F G hs)
  let D := (SmoothVectorManifold.envelopingAction I τ).comp Z.val
  have hscalar (z : Z) : ∃ c : ℂ, ∀ w, D z w = c • w := by
    obtain ⟨c, h⟩ := smoothDomain_center_scalar (hs := hs) hG π hp hi z.val z.property
    exact ⟨c, fun w => Subtype.ext (h w)⟩
  obtain ⟨ν, hν⟩ := exists_character_of_scalarAction D hn hscalar
  have hchar : HasInfinitesimalCharacter I ρ hu ιi ν V := by
    have hid : ContMDiff I I ∞ (MulEquiv.refl M).symm := contMDiff_id
    have hT : ∀ g u, V.subtypeL (τ g u) = σ (MulEquiv.refl M g) (V.subtypeL u) := fun _ _ => rfl
    intro z w hw
    let y : Langlands.Archimedean.smoothVectors I τ := ⟨⟨w, hw⟩, smooth hw w.property⟩
    have hy : twistedSmoothMap I τ σ _ hid V.subtypeL hT y = w := Subtype.ext rfl
    have he := envelopingAction_twistedSmoothMap I τ σ _ hid V.subtypeL hT
      (AlgHom.id ℂ _) (by intro c X; rw [inverseDifferential_refl, AlgHom.id_apply]) z.val y
    rw [hy, AlgHom.id_apply] at he
    change SmoothVectorManifold.envelopingAction I σ z.val w =
      twistedSmoothMap I τ σ _ hid V.subtypeL hT (D z y) at he
    rw [hν, map_smul, hy] at he
    exact congrArg Subtype.val he
  refine ⟨ν, hchar, ?_⟩
  intro ν' hν'
  apply AlgHom.ext
  intro z
  exact smul_left_injective ℂ hx0 ((hν' z ⟨x, hxs⟩ hx).symm.trans (hchar z ⟨x, hxs⟩ hx))

/-- The infinitesimal character attached to a summand independently of any finite level. -/
def irreducibleInfinitesimalCharacter : CanonicalInfinitesimalCharacter F G hs :=
  (existsUnique_infinitesimalCharacter hs hG ρ hu hc hV).exists.choose

theorem has_irreducibleInfinitesimalCharacter :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    letI : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
    HasInfinitesimalCharacter I ρ hu ιi
      (irreducibleInfinitesimalCharacter hs hG ρ hu hc hV) V :=
  (existsUnique_infinitesimalCharacter hs hG ρ hu hc hV).exists.choose_spec

end Langlands.Stabilization.Spectral
