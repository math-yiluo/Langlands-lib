import Langlands.Representation.RealReductive.GlobalizationGroupLaw
import Langlands.Analysis.CompactAverageRange
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.UnitaryGlobalizationStatement

/-!
# Existence of the unitary globalization

Let `(ρ, π)` be an admissible `(𝔤_ℂ, K)`-module on `V` for a linear real reductive group
`R : RealReductiveGroup 𝔸 G`, and `b` a positive definite `K`-invariant Hermitian form on `V`
for which every `π(1 ⊗ Y)`, `Y ∈ 𝔤`, is skew. On the completion `H` of `V` for `b`, the module
`GlobalizationGroupLaw` provides the strongly continuous homomorphism `globalHom : G →* (H →L[ℂ] H)`
of isometries with `globalRep (exp X) = Ug X` and `globalRep k = kRep b k`.

This module shows that `(H, globalHom)` with the embedding `V → H` is a unitary globalization of
`(ρ, π, b)` (`exists_isUnitaryGlobalization`):

* the action is unitary (`globalHilbert_isUnitary`);
* the image of `v ∈ V` has Lie derivative the image of `π(1 ⊗ X) v` along every `X ∈ 𝔤`
  (`hasLieDerivativeFrechet_ι`, from `globalRep (exp (t X)) = Ug (t X)` and the derivative of
  `t ↦ Ug (t X) v`), so the image of `V` consists of smooth vectors
  (`le_smoothVectorsFrechet`); it consists of `K`-finite vectors;
* conversely every `K`-finite vector of `H` lies in the image of `V`
  (`Langlands.Analysis.mem_range_of_isOrbitFinite`: the image is dense and the `K`-module `V` is
  admissible). So the embedding is a linear isomorphism of `V` onto the smooth `K`-finite vectors
  `harishChandraSpace R H`.

The last two points hold for any unitary Hilbert representation with such an embedding; they are
proved in that generality as `exists_isUnitaryGlobalization_of_denseRange`.
-/

noncomputable section

open scoped Topology InnerProductSpace TensorProduct
open Filter MeasureTheory Set

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive

open Langlands.Analysis

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FrechetRepresentation.isScalarTower_real
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

section Criterion

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {V : Type w} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- **A criterion for a unitary globalization.** Let `H` be a unitary Hilbert representation of
`G` and `j : V → H` an injective linear map with dense range that carries `ρ(k)` to `H(k)`,
`π(1 ⊗ X) u` to a Lie derivative of `j u` along `X`, and `b` to the inner product. If the
`(𝔤, K)`-module `V` is admissible, `j` is a linear isomorphism onto the smooth `K`-finite vectors
of `H`, and `(H, j)` is a unitary globalization. -/
theorem exists_isUnitaryGlobalization_of_denseRange (b : Langlands.InvariantPositiveForm ρ)
    (H : HilbertRepresentation.{v, w} G) (j : V →ₗ[ℂ] H.toFrechet.Space)
    (hj : Function.Injective j) (hdense : DenseRange j) (hunit : H.IsUnitary)
    (hK : ∀ (k : R.maximalCompact) (u : V), H.toFrechet.action (k : G) (j u) = j (ρ k u))
    (hlie : ∀ (X : R.lieAlgebra) (u : V),
      HasLieDerivativeFrechet R H.toFrechet X (j u) (j (π ((1 : ℂ) ⊗ₜ[ℝ] X) u)))
    (hinner : ∀ x y : V,
      @inner ℂ H.Space _ (j x : H.toFrechet.Space) (j y : H.toFrechet.Space) = b.inner x y)
    (hGK : R.IsGKModule ρ π) (hadm : Langlands.Archimedean.IsAdmissibleGKModule ρ) :
    ∃ e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet, IsUnitaryGlobalization R ρ π b H e := by
  have := t2Space_group R
  have hfin : ∀ u : V,
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact => ρ k u)) :=
    fun u => hGK.1 u
  have hkf : ∀ u : V, j u ∈ Langlands.Archimedean.kFiniteVectors
      H.toFrechet.linearRepresentation R.maximalCompact := by
    intro u
    rw [Langlands.Archimedean.mem_kFiniteVectors_iff]
    have := hfin u
    refine Submodule.finiteDimensional_of_le (S₂ :=
      (Submodule.span ℂ (Set.range fun k : R.maximalCompact => ρ k u)).map j) ?_
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨ρ k u, Submodule.subset_span ⟨k, rfl⟩, (hK k u).symm⟩
  have hsm : ∀ u : V, j u ∈ smoothVectorsFrechet R H.toFrechet := by
    intro u
    refine le_smoothVectorsFrechet (LinearMap.range j) ?_ ⟨u, rfl⟩
    rintro _ ⟨w, rfl⟩ X
    exact ⟨_, ⟨_, rfl⟩, hlie X w⟩
  have hsurj : ∀ x ∈ Langlands.Archimedean.kFiniteVectors
      H.toFrechet.linearRepresentation R.maximalCompact, ∃ u, j u = x := by
    intro x hx
    have hxo : IsOrbitFinite (H.toFrechet.action.comp R.maximalCompact.subtype) x := hx
    exact mem_range_of_isOrbitFinite (μ := R.maximalCompactHaar)
      (continuous_action_maximalCompact R H.toFrechet) hadm hfin j hj hdense hK hxo
  let e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet :=
    LinearEquiv.ofBijective
      (LinearMap.codRestrict (harishChandraSpace R H.toFrechet) j fun u => ⟨hkf u, hsm u⟩)
      ⟨fun u u' h => hj (congrArg Subtype.val h), fun y => by
        obtain ⟨u, hu⟩ := hsurj y.1 y.2.1
        exact ⟨u, Subtype.ext hu⟩⟩
  exact ⟨e, hunit, fun k x => (hK k x).symm, fun Y x => ((hlie Y x).lieDerivativeFrechet_eq).symm,
    hinner⟩

end Criterion


namespace UnitaryCompletion

open RealReductiveGroup Langlands.Analysis Langlands.Analysis.OperatorExp GlobalizationGroupLaw

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FrechetRepresentation.isScalarTower_real
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {V : Type w} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  (b : Langlands.InvariantPositiveForm ρ)
  (S : SkewSeries R.lieAlgebra V (FormCompletion.Completion b.toInnerProductCore))

/-- **The globalization** as a Hilbert representation of `G`: the completion of `V` for `b` with
the operators `globalRep g`. -/
def globalHilbert (hGK : R.IsGKModule ρ π)
    (hι : S.ι = FormCompletion.embed b.toInnerProductCore) (hop : S.op = lieOp R π)
    (hbr : ∀ X Y : R.lieAlgebra, ((S.br X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X) :
    HilbertRepresentation.{v, w} G where
  Space := FormCompletion.Completion b.toInnerProductCore
  action := globalHom b S hGK hι hop hbr
  continuous_action := continuous_globalRep b S hGK

variable (hGK : R.IsGKModule ρ π)
  (hι : S.ι = FormCompletion.embed b.toInnerProductCore) (hop : S.op = lieOp R π)
  (hbr : ∀ X Y : R.lieAlgebra, ((S.br X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X)

theorem globalHilbert_action_apply (g : G)
    (x : FormCompletion.Completion b.toInnerProductCore) :
    (globalHilbert b S hGK hι hop hbr).action g x = globalRep b S g x :=
  rfl

theorem inner_globalRep (g : G) (x y : FormCompletion.Completion b.toInnerProductCore) :
    ⟪globalRep b S g x, globalRep b S g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [globalRep_apply, globalRep_apply]
  exact (S.inner_Ug _ _ _).trans (FormCompletion.inner_extendRep b _ x y)

/-- The globalization is unitary. -/
theorem globalHilbert_isUnitary : (globalHilbert b S hGK hι hop hbr).IsUnitary :=
  fun g x y => inner_globalRep b S g x y

/-- **The Lie derivative of the image of `V`**: along `X ∈ 𝔤`, the image of `u ∈ V` has
derivative the image of `π(1 ⊗ X) u`. -/
theorem hasLieDerivativeFrechet_ι (X : R.lieAlgebra) (u : V) :
    HasLieDerivativeFrechet R (globalHilbert b S hGK hι hop hbr).toFrechet X (S.ι u)
      (S.ι (S.op X u)) := by
  have h := S.hasDerivAt_Ug_smul X u 0
  rw [zero_smul, S.Ug_zero, one_apply_eq_self, hasDerivAt_iff_tendsto_slope] at h
  unfold HasLieDerivativeFrechet
  refine h.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
  show slope (fun s : ℝ => S.Ug (s • X) (S.ι u)) 0 t =
    t⁻¹ • (globalRep b S (R.exp (t • X)) (S.ι u) - S.ι u)
  rw [slope_def_module, globalRep_exp b S hGK hι hop hbr, zero_smul, S.Ug_zero,
    one_apply_eq_self, sub_zero]

include hι in
theorem globalRep_compact_ι (k : R.maximalCompact) (w : V) :
    globalRep b S (k : G) (S.ι w) = S.ι (ρ k w) := by
  rw [globalRep_compact, hι, kRep, FormCompletion.extendRep_embed]


/-- `(H, ι)` **is a unitary globalization** of `(ρ, π, b)`. -/
theorem exists_isUnitaryGlobalization_globalHilbert
    (hadm : Langlands.Archimedean.IsAdmissibleGKModule ρ) :
    ∃ e : V ≃ₗ[ℂ] harishChandraSpace R (globalHilbert b S hGK hι hop hbr).toFrechet,
      IsUnitaryGlobalization R ρ π b (globalHilbert b S hGK hι hop hbr) e := by
  have hinj : Function.Injective S.ι := by
    rw [hι]
    exact FormCompletion.embed_injective _
  refine exists_isUnitaryGlobalization_of_denseRange b (globalHilbert b S hGK hι hop hbr)
    (S.ι : V →ₗ[ℂ] (globalHilbert b S hGK hι hop hbr).toFrechet.Space) hinj S.denseRange
    (globalHilbert_isUnitary b S hGK hι hop hbr) (fun k u => ?_) (fun X u => ?_)
    (fun x y => ?_) hGK hadm
  · exact (globalHilbert_action_apply b S hGK hι hop hbr (k : G) (S.ι u)).trans
      (globalRep_compact_ι b S hι k u)
  · have h := hasLieDerivativeFrechet_ι b S hGK hι hop hbr X u
    rw [hop] at h
    exact h
  · have h := FormCompletion.inner_embed b.toInnerProductCore x y
    rw [← hι] at h
    exact h

theorem coe_lieBr (X Y : R.lieAlgebra) :
    ((lieBr R X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X := by
  rw [lieBr_apply, LieSubalgebra.coe_bracket, Ring.lie_def]

/-- **Existence of the unitary globalization** of an admissible infinitesimally unitary
`(𝔤_ℂ, K)`-module. -/
theorem exists_isUnitaryGlobalization (hGK : R.IsGKModule ρ π)
    (hadm : Langlands.Archimedean.IsAdmissibleGKModule ρ)
    (hb : ∀ (Y : R.lieAlgebra) (x y : V),
      b.inner (π ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y + b.inner x (π ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0) :
    ∃ (H : HilbertRepresentation.{v, w} G) (e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet),
      IsUnitaryGlobalization R ρ π b H e :=
  ⟨_, exists_isUnitaryGlobalization_globalHilbert b (skewSeries b hGK hadm hb) hGK rfl rfl
    coe_lieBr hadm⟩

end UnitaryCompletion

end Langlands.RealReductive
