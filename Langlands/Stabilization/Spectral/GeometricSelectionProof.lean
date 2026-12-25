import Langlands.Stabilization.Spectral.GeometricSelection
import Langlands.TraceFormula.TwistedDiscrete.InfiniteHomSmooth
import Langlands.Geometry.Manifold.SmoothGroupHomLie
import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Global.AdelicGroupProductNaturality

/-! # Selection is preserved and reflected by the twist -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula

namespace Langlands.Stabilization.Spectral

universe v

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Geometry.Manifold Langlands.Algebra.LieEnvelopingEquiv
open Langlands.Analysis Langlands.Archimedean

section Differential

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [CompleteSpace P] {N : Type} [Group N] [TopologicalSpace N] [T2Space N] [ChartedSpace P N]
  [LieGroup 𝓘(ℝ,P) ∞ N] [LieGroup 𝓘(ℝ,P) (minSmoothness ℝ 3) N]

local notation "I" => 𝓘(ℝ,P)
local notation "A" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I N)

/-- Differentiate the inverse and extend its complexification. -/
private theorem exists_enveloping (σ : N ≃* N) (h : ContMDiff I I ∞ σ)
    (h' : ContMDiff I I ∞ σ.symm) : ∃ φ : A ≃ₐ[ℂ] A,
      ∀ (a : ℂ) (X : GroupLieAlgebra I N),
        φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
          UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I σ X) := by
  let f : N ≃ₘ⟮I, I⟯ N := ⟨σ.symm.toEquiv, h', h⟩
  have hb : Function.Bijective (groupHomTangent I I σ.symm.toMonoidHom) :=
    (f.mfderivToContinuousLinearEquiv (by simp) 1).bijective
  let D : GroupLieAlgebra I N ≃ₗ⁅ℝ⁆ GroupLieAlgebra I N :=
    { LinearEquiv.ofBijective (groupHomTangent I I σ.symm.toMonoidHom).toLinearMap hb with
      map_lie' := fun {X Y} => groupHomTangent_lie_of_separating I I σ.symm.toMonoidHom h'
        (eq_zero_of_forall_mvfderiv_eq_zero I 1) X Y }
  refine ⟨enveloping (complex D), fun a X => ?_⟩
  rw [enveloping_generator, complex_tmul]
  rfl

omit [FiniteDimensional ℝ P] [T2Space N] [LieGroup I ∞ N] in
private theorem unique_extension {σ : N ≃* N} (φ ψ : A →ₐ[ℂ] A)
    (hφ : ∀ (a : ℂ) (X : GroupLieAlgebra I N),
        φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
          UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I σ X))
    (hψ : ∀ (a : ℂ) (X : GroupLieAlgebra I N),
        ψ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
          UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I σ X)) : φ = ψ := by
  apply UniversalEnvelopingAlgebra.hom_ext ℂ
  ext1 z
  change φ (UniversalEnvelopingAlgebra.ι ℂ z) = ψ (UniversalEnvelopingAlgebra.ι ℂ z)
  induction z using TensorProduct.inductionOn with
  | tmul a X => rw [hφ, hψ]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

end Differential

section Adelic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
private theorem away_iff (t : G ≅ G) (V : Finset (Langlands.Global.FinitePlace F))
    (g : AdelicGroupPoints F G) :
    AdelicGroupPoints.map F G G t.hom g ∈ awayPoints F G V ↔ g ∈ awayPoints F G V := by
  have hm (f : G ⟶ G) (x : AdelicGroupPoints F G) (hx : x ∈ awayPoints F G V) :
      AdelicGroupPoints.map F G G f x ∈ awayPoints F G V := by
    rw [mem_awayPoints] at hx ⊢
    exact ⟨by rw [infinite_map', hx.1, map_one], fun p hp => by
      rw [atPlace_map, hx.2 p hp, map_one]⟩
  refine ⟨fun hx => ?_, hm t.hom g⟩
  have hy := hm t.inv _ hx
  rw [← map_comp_apply_of_hom, t.hom_inv_id] at hy
  have e : AdelicGroupPoints.map F G G (𝟙 G) g = g := by
    change g ≫ 𝟙 G.X = g
    exact Category.comp_id _
  rwa [e] at hy

private theorem smooth_lift {d : ℕ} (hG : IsConnectedReductive G)
    (hs : SmoothOfRelativeDimension d G.X.hom) (t : G ≅ G) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    ∃ σ : InfiniteAdelicGroupPoints F G ≃* InfiniteAdelicGroupPoints F G,
      ContMDiff 𝓘(ℝ,smoothModel F d) 𝓘(ℝ,smoothModel F d) ∞ σ ∧
      ContMDiff 𝓘(ℝ,smoothModel F d) 𝓘(ℝ,smoothModel F d) ∞ σ.symm ∧
      ∀ g, ofInfinite F G (σ g) = AdelicGroupPoints.map F G G t.hom (ofInfinite F G g) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let e := affinePointsIsoHomeomorph t (CommAlgCat.of F (NumberField.InfiniteAdeleRing F))
  let σ : InfiniteAdelicGroupPoints F G ≃* InfiniteAdelicGroupPoints F G :=
    { e.toEquiv with map_mul' := affinePointsIsoHomeomorph_map_mul t _ }
  exact ⟨σ, MatrixRealization.contMDiff_toInfinite hG hs σ.toMonoidHom e.continuous,
    MatrixRealization.contMDiff_toInfinite hG hs σ.symm.toMonoidHom e.symm.continuous,
    fun g => (map_ofInfinite t.hom g).symm⟩

end Adelic

section Selection

variable {M : Type} [Group M] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [CompleteSpace P] {N : Type} [Group N] [TopologicalSpace N] [ChartedSpace P N]
  [LieGroup 𝓘(ℝ,P) ∞ N] [LieGroup 𝓘(ℝ,P) (minSmoothness ℝ 3) N]
  {inc : N →* M} {θ : M ≃* M} {χ : M →* Circle}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Representation ℂ M H} {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖}
  {U : H ≃ₗᵢ[ℂ] H} {K GV : Subgroup M} {c : M → ℂ}

local notation "I" => 𝓘(ℝ,P)
local notation "A" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I N)

/-- Pull the eigenvalue tests back through the unitary. Surjectivity on the
center allows the infinitesimal equation to be tested on shifted elements. -/
private theorem selected_of_image {nu : Subalgebra.center ℂ A →ₐ[ℂ] ℂ}
    (hθK : ∀ k, θ k ∈ K ↔ k ∈ K) (hθGV : ∀ g, θ g ∈ GV ↔ g ∈ GV)
    (hχK : ∀ k ∈ K, χ k = 1) (hc : ∀ g ∈ GV, c (θ g) = (χ g : ℂ) * c g)
    (σ : N ≃* N) (hs : ContMDiff I I ∞ σ) (hs' : ContMDiff I I ∞ σ.symm)
    (hinc : ∀ g, inc (σ g) = θ (inc g))
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (inc y) : ℂ))) (φ : A ≃ₐ[ℂ] A)
    (hφ : ∀ (a : ℂ) (X : GroupLieAlgebra I N),
      φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I σ X))
    (hφc : ∀ z ∈ Subalgebra.center ℂ A, φ z ∈ Subalgebra.center ℂ A)
    (hν : ∀ z : Subalgebra.center ℂ A, nu (shiftedCentral I hχ φ.toAlgHom hφc z) = nu z)
    (hU : TwistCovariant ρ θ χ U) {W : Submodule ℂ H}
    (h : IsSelectedIrreducible I ρ hρ inc nu K GV c (twistImage U W)) :
    IsSelectedIrreducible I ρ hρ inc nu K GV c W := by
  let T : H →L[ℂ] H := U.toContinuousLinearEquiv.toContinuousLinearMap
  let S : H →L[ℂ] H := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hT : ∀ g x, T (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) inc g x) =
      archimedeanAction ρ hρ inc (σ g) (T x) := fun g x => by
    change U ((χ (inc g) : ℂ) • ρ (inc g) x) = ρ (inc (σ g)) (U x)
    rw [hinc, hU, LinearIsometryEquiv.map_smul]
  have hS : ∀ g x, S (archimedeanAction ρ hρ inc g x) =
      archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) inc (σ.symm g) (S x) := by
    intro g x
    change U.symm (ρ (inc g) x) = (χ (inc (σ.symm g)) : ℂ) • ρ (inc (σ.symm g)) (U.symm x)
    have he : inc (σ.symm g) = θ.symm (inc g) := by
      apply θ.injective
      rw [← hinc, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rw [he, hU.symm_apply_eq]
  have hi := hU.symm.irreducible_twistImage h.1
  rw [twistImage_symm_twistImage] at hi
  refine ⟨hi, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, hy0, hyK, hys⟩ := h.2.1
    refine ⟨U.symm y, ?_, fun e => hy0 (by simpa using congrArg U e), ?_, ?_⟩
    · rw [← twistImage_symm_twistImage U W]
      exact Submodule.mem_map_of_mem hy
    · intro k hk
      apply U.injective
      have he := hU k (U.symm y)
      rw [U.apply_symm_apply, hyK _ ((hθK k).2 hk), hχK k hk, Circle.coe_one, one_smul] at he
      rw [U.apply_symm_apply, ← he]
    · apply (isSmoothVector_characterTwist_iff I hρ hχ _).1
      exact isSmoothVector_of_twistedIntertwining I _ _ σ.symm (by simpa) S hS hys
  · have hsurj : Function.Surjective (shiftedCentral I hχ φ.toAlgHom hφc) := by
      intro z
      let ℓ := twistDifferential I χ inc
      have hℓ := twistDifferential_lie I (χ := χ) («ι» := inc) hχ
      obtain ⟨w, hw⟩ := (Langlands.Algebra.LieEnvelopingEquiv.center φ).surjective
        (centerShift (-ℓ) (neg_lie_eq_zero hℓ) z)
      refine ⟨w, ?_⟩
      change centerShift ℓ hℓ (Langlands.Algebra.LieEnvelopingEquiv.center φ w) = z
      rw [hw, centerShift_neg]
    intro z v hv
    obtain ⟨w, rfl⟩ := hsurj z
    have hvs' := (isSmoothVector_characterTwist_iff I hρ hχ _).2 v.2
    have he := h.2.2.1 w (twistedSmoothMap I _ _ σ hs' T hT ⟨v, hvs'⟩)
      (show U v ∈ twistImage U W from Submodule.mem_map_of_mem hv)
    rw [envelopingAction_twistedSmoothMap I _ _ σ hs' T hT φ.toAlgHom hφ, coe_twistedSmoothMap,
      envelopingAction_characterTwist I hρ hχ _ _ v.2 hvs'] at he
    apply U.injective
    rw [map_smul, hν w]
    exact he
  · intro g hg s htr v hv hvK
    have hfix : ∀ k ∈ K, ρ k (U v) = U v := by
      intro k hk
      have hk' : θ.symm k ∈ K := (hθK _).1 (by simpa)
      rw [hU.apply_eq, hvK _ hk', hχK _ hk', Circle.coe_one, one_smul]
    have he := h.2.2.2 (θ g) ((hθGV g).2 hg) _ (htr.map θ hθK) (U v)
      (Submodule.mem_map_of_mem hv) hfix
    rw [Finset.sum_map, hc g hg, mul_smul] at he
    apply U.injective
    apply smul_right_injective H (Circle.coe_ne_zero (χ g))
    change (χ g : ℂ) • U (∑ y ∈ s, ρ y v) = (χ g : ℂ) • U (c g • v)
    rw [map_smul, ← he, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    change (χ g : ℂ) • U (ρ y v) = ρ (θ y) (U v)
    obtain ⟨k, hk, l, hl, rfl⟩ := htr.1 y hy
    rw [hU, map_mul χ, map_mul χ, hχK _ hk, hχK _ hl, one_mul, mul_one]

variable [CompleteSpace H]

/-- Pass from irreducibles to isotypic parts and their closed span. -/
private theorem on_parts {nu : Subalgebra.center ℂ A →ₐ[ℂ] ℂ} {a : M} (hU : TwistCovariant ρ (adjoint θ a) χ U)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hf : ∀ W, IsSelectedIrreducible I ρ hρ inc nu K GV c W →
      IsSelectedIrreducible I ρ hρ inc nu K GV c (twistImage U W))
    (hb : ∀ W, IsSelectedIrreducible I ρ hρ inc nu K GV c W →
      IsSelectedIrreducible I ρ hρ inc nu K GV c (twistImage U.symm W)) :
    let S := selectedParts I ρ hρ inc nu K GV c
    (∀ E : isotypicParts ρ hρ,
      (⟨twistImage U E.1, (hU.mem_isotypicParts_iff hρ E.1).1 E.2⟩ : isotypicParts ρ hρ) ∈ S ↔
        E ∈ S) ∧ twistImage U (selectedSpan S) = selectedSpan S := by
  intro S
  constructor
  · intro E
    constructor
    · rintro ⟨W, hW, he⟩
      refine ⟨twistImage U.symm W, hb W hW, ?_⟩
      change isotypicPart ρ hρ W = twistImage U E.1 at he
      rw [← hU.symm.twistImage_isotypicPart hρ, he, twistImage_symm_twistImage]
    · rintro ⟨W, hW, he⟩
      refine ⟨twistImage U W, hf W hW, ?_⟩
      rw [← hU.twistImage_isotypicPart hρ, he]
  · change twistImage U (selectedSubspace I ρ hρ inc nu K GV c) =
      selectedSubspace I ρ hρ inc nu K GV c
    rw [selectedSubspace_eq]
    exact twistImage_topologicalClosure_sSup U hf hb

private theorem stable_parts {nu : Subalgebra.center ℂ A →ₐ[ℂ] ℂ} {a : M} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hU : TwistCovariant ρ (adjoint θ a) χ U)
    (hθK : ∀ k, θ k ∈ K ↔ k ∈ K) (hθGV : ∀ g, θ g ∈ GV ↔ g ∈ GV)
    (hχK : ∀ k ∈ K, χ k = 1) (hc : ∀ g ∈ GV, c (θ g) = (χ g : ℂ) * c g)
    (σ : N ≃* N) (hs : ContMDiff I I ∞ σ) (hs' : ContMDiff I I ∞ σ.symm)
    (hinc : ∀ g, inc (σ g) = θ (inc g))
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (inc y) : ℂ))) (φ : A ≃ₐ[ℂ] A)
    (hφ : ∀ (a : ℂ) (X : GroupLieAlgebra I N),
      φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I σ X))
    (hφc : ∀ z ∈ Subalgebra.center ℂ A, φ z ∈ Subalgebra.center ℂ A)
    (hν : ∀ z : Subalgebra.center ℂ A, nu (shiftedCentral I hχ φ.toAlgHom hφc z) = nu z) :
    let S := selectedParts I ρ hρ inc nu K GV c
    (∀ E : isotypicParts ρ hρ,
      (⟨twistImage U E.1, (hU.mem_isotypicParts_iff hρ E.1).1 E.2⟩ : isotypicParts ρ hρ) ∈ S ↔
        E ∈ S) ∧ twistImage U (selectedSpan S) = selectedSpan S := by
  let U₀ := U.trans (representationIsometry ρ hρ a⁻¹)
  have hU₀ : TwistCovariant ρ θ χ U₀ := by
    intro g x
    change ρ (θ g) (ρ a⁻¹ (U x)) = (χ g : ℂ) • ρ a⁻¹ (U (ρ g x))
    rw [← map_smul, ← hU, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
      ← map_mul, adjoint_apply, ← mul_assoc, inv_mul_cancel_left]
  have he (W : Submodule ℂ H) (hw : ∀ g, ∀ x ∈ twistImage U W, ρ g x ∈ twistImage U W) :
      twistImage U₀ W = twistImage U W := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hw a⁻¹ (U x) ⟨x, hx, rfl⟩
    · intro y hy
      obtain ⟨x, hx, hx'⟩ := hw a y hy
      refine ⟨x, hx, ?_⟩
      change U x = ρ a y at hx'
      change ρ a⁻¹ (U x) = y
      rw [hx', ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  apply on_parts hU hρ
  · intro W hW
    rw [← he W (hU.invariant_twistImage hW.1.2.2.1)]
    exact hW.map_twist_of_contMDiff I hU₀ hθK hθGV hχK hc σ hs hs' hinc hχ φ.toAlgHom hφ hφc hν
  · intro W hW
    apply selected_of_image hθK hθGV hχK hc σ hs hs' hinc hχ φ hφ hφc hν hU₀
    have hi := hU.symm.irreducible_twistImage hW.1
    rw [he _ (hU.invariant_twistImage hi.2.2.1), twistImage_twistImage_symm]
    exact hW

end Selection

/-- The actual infinite lift realizes the equations, and the unitary of the
twisted point acts bijectively on the selection. -/
theorem geometricSelection : GeometricSelectionStatement.{v} := by
  intro F _ _ G _ _ d hG hs θ ht χ hcont V
  obtain ⟨t, ht⟩ := ht
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ,smoothModel F d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  let I := 𝓘(ℝ,smoothModel F d)
  let inc := (ofInfinite F G).toMonoidHom
  let A := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I (InfiniteAdelicGroupPoints F G))
  have haway (g : AdelicGroupPoints F G) : θ g ∈ awayPoints F G V ↔ g ∈ awayPoints F G V := by
    rw [ht, away_iff]
  obtain ⟨σ, hσ, hσ', he⟩ := smooth_lift hG hs t
  have hinc : ∀ g, inc (σ g) = θ (inc g) := fun g => by rw [ht]; exact he g
  have hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (χ (inc x) : ℂ)) := by
    let ψ := Circle.toUnits.comp (χ.comp inc)
    have hψ : Continuous ψ := by
      apply Units.isEmbedding_val₀.continuous_iff.mpr
      exact continuous_subtype_val.comp (hcont.comp (ofInfinite F G).continuous)
    exact Units.contMDiff_val.comp (LinearLieGroup.finiteDimensionalUnitHomSmooth
      (smoothModel F d) (InfiniteAdelicGroupPoints F G) ℂ Measure.haar ψ hψ)
  obtain ⟨φ, hφ⟩ := exists_enveloping σ hσ hσ'
  have hφc : ∀ z ∈ Subalgebra.center ℂ A, φ z ∈ Subalgebra.center ℂ A :=
    fun z hz => (Langlands.Algebra.LieEnvelopingEquiv.center φ ⟨z, hz⟩).property
  refine ⟨haway, ⟨σ, hχ, φ, hφc, hσ, hσ', hinc, hφ, ?_⟩, ?_⟩
  · intro s
    constructor
    · exact fun h => ⟨h.1, h.2 σ hσ' hinc hχ φ.toAlgHom hφ hφc⟩
    · rintro ⟨hc, hν⟩
      refine ⟨hc, ?_⟩
      intro τ _ hτ hχ' ψ hψ hψc z
      have heq : τ = σ := by
        ext1 g
        have e : ofInfinite F G (τ g) = ofInfinite F G (σ g) := (hτ g).trans (hinc g).symm
        simpa using congrArg (infinite F G) e
      subst τ
      have e := unique_extension ψ φ.toAlgHom hψ hφ
      subst ψ
      exact hν z
  · intro L K hK hχK s hi H _ _ _ ρ hρ a U hU
    exact stable_parts hρ hU hK haway hχK hi.1 σ hσ hσ' hinc hχ φ hφ hφc
      (hi.2 σ hσ' hinc hχ φ.toAlgHom hφ hφc)

end Langlands.Stabilization.Spectral
