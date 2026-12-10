import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningStatement
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeCoefficientLimitStatement
import Langlands.Representation.RealReductive.LanglandsClassification.QuotientByLargestProperSubmodule
import Langlands.Representation.RealReductive.HarishChandraClosure
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.InductionBasicStatement
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The largest proper kernel from open-chamber intertwining and the coefficient limit

The cyclicity argument of Borel–Wallach IV.4.5–4.6 in the Hilbert model of
normalized induction.
-/

noncomputable section

namespace Langlands.RealReductive

open Filter Langlands.Analysis Langlands.Archimedean MeasureTheory _root_.Topology
open scoped InnerProductSpace TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem harishChandraActions_eq (π : FrechetRepresentation.{v, w} G)
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (h : IsHarishChandraModuleOf R π ρ dπ) :
    ρ = harishChandraKAction R π ∧ dπ = harishChandraLieAction R π := by
  have hc := isHarishChandraModuleOf_harishChandra R π
  constructor
  · exact MonoidHom.ext fun k => LinearMap.ext fun x => Subtype.ext ((h.1 k x).trans (hc.1 k x).symm)
  · apply LieHom.ext
    intro Z
    induction Z using TensorProduct.inductionOn with
    | tmul z X =>
      have hX : dπ ((1 : ℂ) ⊗ₜ[ℝ] X) = harishChandraLieAction R π ((1 : ℂ) ⊗ₜ[ℝ] X) :=
        LinearMap.ext fun x => Subtype.ext ((h.2.1 X x).trans (hc.2.1 X x).symm)
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, hX]
    | add A B hA hB => rw [map_add, map_add, hA, hB]

private theorem isUnitary_of_temperedInducing (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (hσ : IsIrreducibleTemperedInducingRepresentation P σ) :
    σ.IsUnitary := by
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  have : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  obtain ⟨μ, _, hu, _⟩ := hσ.2
  intro m x y
  have hm : m ∈ P.zeroLevi.zeroGroup := by rw [P.zeroLevi_zeroGroup_eq_top]; exact Subgroup.mem_top m
  exact hu ⟨m, hm⟩ x y

private theorem normalizedInduction_inner_compact (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (k : R.maximalCompact) (x y : (P.normalizedInduction σ ν).Space) :
    ⟪(P.normalizedInduction σ ν).action (k : G) x, (P.normalizedInduction σ ν).action (k : G) y⟫_ℂ =
      ⟪x, y⟫_ℂ := by
  let π := P.normalizedInduction σ ν
  apply (LinearMap.norm_map_iff_inner_map_map (π.action (k : G))).mp _ x y
  have hnorm : (fun z : π.Space => ‖π.action (k : G) z‖) = fun z => ‖z‖ := by
    apply (P.denseRange_normalizedInductionEmbed σ ν).equalizer
      ((π.action (k : G)).continuous.norm) continuous_norm
    funext F
    change ‖(P.normalizedInduction σ ν).action (k : G)
      (P.normalizedInductionEmbed σ ν F)‖ = ‖P.normalizedInductionEmbed σ ν F‖
    rw [P.normalizedInduction_action_embed]
    let c : R.maximalCompact → R.maximalCompact := fun j => k⁻¹ * j
    have hc : MeasurePreserving c R.maximalCompactHaar R.maximalCompactHaar :=
      measurePreserving_mul_left R.maximalCompactHaar k⁻¹
    have he :
        P.normalizedInductionRestrict σ ν (P.normalizedInductionTranslation σ ν (k : G) F) =
          Lp.compMeasurePreserving c hc (P.normalizedInductionRestrict σ ν F) := by
      apply Lp.ext
      refine Filter.EventuallyEq.trans (P.coeFn_normalizedInductionRestrict σ ν _) ?_
      refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ hc).symm
      exact (hc.quasiMeasurePreserving.ae_eq_comp (P.coeFn_normalizedInductionRestrict σ ν F)).symm
    change ‖P.normalizedInductionRestrict σ ν
      (P.normalizedInductionTranslation σ ν (k : G) F)‖ = ‖P.normalizedInductionRestrict σ ν F‖
    rw [he, Lp.norm_compMeasurePreserving]
  exact congr_fun hnorm

private theorem eq_zero_of_irreducible_orbit_inner {M : Type v} [Group M] [TopologicalSpace M]
    (σ : HilbertRepresentation.{v, w} M) (hσ : σ.IsIrreducible) {b z : σ.Space}
    (hb : b ≠ 0) (hz : ∀ m : M, ⟪z, σ.action m b⟫_ℂ = 0) : z = 0 := by
  let S := Submodule.span ℂ (Set.range fun m : M => σ.action m b)
  have hS (m : M) : S ≤ S.comap (σ.action m).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change (σ.action m * σ.action n) b ∈ S
    rw [← map_mul]
    exact Submodule.subset_span ⟨m * n, rfl⟩
  have hSclosed (m : M) : S.topologicalClosure ≤ S.topologicalClosure.comap (σ.action m).toLinearMap :=
    S.topologicalClosure_minimal ((hS m).trans (Submodule.comap_mono S.le_topologicalClosure))
      (S.isClosed_topologicalClosure.preimage (σ.action m).continuous)
  have hbS : b ∈ S := by
    have h : σ.action 1 b ∈ S := Submodule.subset_span ⟨1, rfl⟩
    rw [map_one, one_apply_eq_self] at h
    exact h
  have hStop : S.topologicalClosure = ⊤ :=
    (hσ.2 S.topologicalClosure S.isClosed_topologicalClosure
      (fun m _ h => hSclosed m h)).resolve_left fun heq => by
        have h : b ∈ (⊥ : Submodule ℂ σ.Space) := heq ▸ S.le_topologicalClosure hbS
        exact hb (by simpa using h)
  have hzS : S ≤ LinearMap.ker (innerSL ℂ z).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    exact LinearMap.mem_ker.mpr (hz m)
  have hzCl := S.topologicalClosure_minimal hzS (innerSL ℂ z).isClosed_ker
  have hz' : z ∈ S.topologicalClosure := hStop ▸ Submodule.mem_top
  exact inner_self_eq_zero.mp (LinearMap.mem_ker.mp (hzCl hz'))

private theorem eq_zero_of_compact_values_eq_zero (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (F : P.normalizedInductionSmooth σ ν) (hF : ∀ k : R.maximalCompact, F.val k = 0) :
    F = 0 := by
  apply Subtype.ext
  funext g
  change F.val g = 0
  obtain ⟨k, s, rfl⟩ := P.exists_compact_mul_inducing g
  rw [P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.property (k : G) s, hF k,
    map_zero]

private theorem normalizedInductionEmbed_injective (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual) :
    Function.Injective (P.normalizedInductionEmbed σ ν) := by
  intro F F' h
  have hL : P.normalizedInductionRestrict σ ν F = P.normalizedInductionRestrict σ ν F' :=
    congrArg Subtype.val h
  have hC : P.normalizedInductionCompactRestriction σ ν F =
      P.normalizedInductionCompactRestriction σ ν F' :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) R.maximalCompactHaar hL
  apply sub_eq_zero.mp
  apply eq_zero_of_compact_values_eq_zero P σ ν
  intro k
  exact sub_eq_zero.mpr (congrArg (fun f : C(R.maximalCompact, σ.Space) => f k) hC)

private theorem isOrbitFinite_eval_one (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (F : P.normalizedInductionSmooth σ ν) (hF : P.normalizedInductionEmbed σ ν F ∈
      harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    IsOrbitFinite (σ.action.comp P.zeroLevi.maximalCompact.subtype) (F.val 1) := by
  let π := P.normalizedInduction σ ν
  let E := P.normalizedInductionEmbed σ ν
  let T := P.normalizedInductionTranslation σ ν
  let S := Submodule.span ℂ (Set.range fun k : R.maximalCompact => T (k : G) F)
  let W := Submodule.span ℂ (Set.range fun k : R.maximalCompact => π.action (k : G) (E F))
  let : FiniteDimensional ℂ W := hF.1
  have hSW : ∀ f ∈ S, E f ∈ W := by
    change S ≤ W.comap E
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨k, P.normalizedInduction_action_embed σ ν (k : G) F⟩
  let e : S →ₗ[ℂ] W := E.restrict hSW
  have he : Function.Injective e := by
    intro x y heq
    have hE : E x.val = E y.val := congrArg (fun z : W => z.val) heq
    exact Subtype.ext (normalizedInductionEmbed_injective P σ ν hE)
  have : FiniteDimensional ℂ S := FiniteDimensional.of_injective e he
  let ev : P.normalizedInductionSmooth σ ν →ₗ[ℂ] σ.Space := (LinearMap.proj 1).comp
    (P.normalizedInductionSmooth σ ν).subtype
  apply Submodule.finiteDimensional_of_le (S₂ := S.map ev)
  apply Submodule.span_le.mpr
  rintro _ ⟨m, rfl⟩
  let m₀ : P.zeroLeviSubgroup := m
  have hm : (m₀ : G) ∈ R.maximalCompact := by
    have h : m₀ ∈ P.zeroLevi.maximalCompact := m.property
    rwa [P.zeroLevi_maximalCompact] at h
  let k : R.maximalCompact := ⟨m₀, hm⟩
  refine Submodule.mem_map.mpr ⟨T (k : G) F, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
  change F.val ((m₀ : G)⁻¹ * 1) = σ.action m₀ (F.val 1)
  have h := ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property 1
    (m₀⁻¹ : P.zeroLeviSubgroup) (m₀⁻¹).property
  change F.val (1 * (m₀ : G)⁻¹) = σ.action (m₀⁻¹)⁻¹ (F.val 1) at h
  simpa only [one_mul, mul_one, inv_inv] using h

private theorem exists_ne_zero_harishChandra_mem (π : FrechetRepresentation G)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (W : Submodule ℂ π.Space)
    (hW : IsClosed (W : Set π.Space)) (hne : W ≠ ⊥)
    (hWK : ∀ (k : R.maximalCompact), ∀ z ∈ W, π.action (k : G) z ∈ W) :
    ∃ y : harishChandraSpace R π, y.val ∈ W ∧ y.val ≠ 0 := by
  have := t2Space_group R
  let S := W ⊓ harishChandraSpace R π
  have hDense : S.topologicalClosure = W := by
    apply le_antisymm
    · exact S.topologicalClosure_minimal inf_le_left hW
    · intro z hz
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      refine closure_mono ?_ (mem_closure_isOrbitFinite R.maximalCompactHaar
        (continuous_action_maximalCompact R π) (exists_isLeftFinite_ne_maximalCompact R)
        W hW hWK hz)
      rintro x ⟨hxK, hxW⟩
      refine ⟨hxW, ?_⟩
      rwa [harishChandraSpace_eq_kFiniteVectors R π hadm]
  have hS : S ≠ ⊥ := by
    intro he
    apply hne
    rw [he] at hDense
    rw [← hDense]
    exact le_bot_iff.mp (Submodule.topologicalClosure_minimal _ le_rfl (by
      rw [Submodule.bot_coe]
      exact isClosed_singleton))
  obtain ⟨y, hy, hy0⟩ := S.ne_bot_iff.mp hS
  exact ⟨⟨y, hy.2⟩, hy.1, hy0⟩

/-- The weak opposite integral, the normalized coefficient limit and
admissibility imply the largest-kernel and unique-quotient assertions. -/
def LanglandsQuotientUniqueFromInputsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  InductionBasicStatement.{u, v, w} →
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsLanglandsData P σ ν →
    let V := (P.normalizedInduction σ ν).toFrechet
    let V' := (P.opposite.normalizedInduction σ ν).toFrechet
    let X := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V)
      (isHarishChandraModuleOf_harishChandra R V)
    let X' := GKModule.ofRepresentation V' (harishChandraKAction R V') (harishChandraLieAction R V')
      (isHarishChandraModuleOf_harishChandra R V')
    ∃ j : X.Space →ₗ[ℂ] X'.Space, X.IsIntertwiner X' j ∧
      (let N := P.coverNbar (MonoidHom.id G)
       letI : MeasurableSpace N := borel N
       ∃ μ : Measure N, μ.IsHaarMeasure ∧
         ∀ x : X.Space,
           ∃ (F : P.normalizedInductionSmooth σ ν) (F' : P.opposite.normalizedInductionSmooth σ ν),
             P.normalizedInductionEmbed σ ν F = x.val ∧
             P.opposite.normalizedInductionEmbed σ ν F' = (j x).val ∧
             ∀ (g : G) (z : σ.Space),
               IsOrbitFinite (σ.action.comp P.zeroLevi.maximalCompact.subtype) z →
               Integrable (fun n : N => ⟪z, F.val (g * (n : G))⟫_ℂ) μ ∧
               ⟪z, F'.val g⟫_ℂ = ∫ n : N, ⟪z, F.val (g * (n : G))⟫_ℂ ∂μ) ∧
      (∃ W : GKStableSubspaces X.compactAction X.lieAction,
        W.val = LinearMap.ker j ∧ W < ⊤ ∧
        ∀ U : GKStableSubspaces X.compactAction X.lieAction, U < ⊤ → U ≤ W) ∧
      ∃ (Y : GKModule.{u, v, max v w} R) (q : X.Space →ₗ[ℂ] Y.Space),
        X.IsIntertwiner Y q ∧ Function.Surjective q ∧ LinearMap.ker q = LinearMap.ker j ∧
        IsLanglandsQuotient P σ ν Y ∧
        ∀ Z : GKModule.{u, v, max v w} R, IsLanglandsQuotient P σ ν Z → Z.IsEquivalent Y

theorem langlandsQuotientUniqueFromInputs :
    LanglandsQuotientUniqueFromInputsStatement.{u, v, w} R := by
  classical
  intro hBasic hIntertwining hLimit hR P σ ν hData
  let π := P.normalizedInduction σ ν
  let V := π.toFrechet
  let V' := (P.opposite.normalizedInduction σ ν).toFrechet
  let hHC := isHarishChandraModuleOf_harishChandra R V
  let X := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V) hHC
  let X' := GKModule.ofRepresentation V' (harishChandraKAction R V') (harishChandraLieAction R V')
    (isHarishChandraModuleOf_harishChandra R V')
  let E : P.normalizedInductionSmooth σ ν →ₗ[ℂ] V.Space := P.normalizedInductionEmbed σ ν
  let T := P.normalizedInductionTranslation σ ν
  let N := P.coverNbar (MonoidHom.id G)
  let : MeasurableSpace N := borel N
  obtain ⟨_, hA⟩ := (hBasic 𝔸 G R P hR).2.2 σ (isUnitary_of_temperedInducing P σ hData.1)
    hData.1.1
  have hadm : IsAdmissibleLC V.action R.maximalCompact := (hA ν).1
  obtain ⟨μ, hμ, _, hRay⟩ := hLimit hR P σ ν hData
  obtain ⟨j, hj, hjne, hIntegral⟩ := hIntertwining hR P σ ν hData μ hμ
  let W : GKStableSubspaces X.compactAction X.lieAction := hj.stableKernel
  have hW : W < ⊤ := hj.stableKernel_lt_top hjne
  have hTranslate (F : P.normalizedInductionSmooth σ ν) (x : X.Space)
      (hF : E F = x.val) (k : R.maximalCompact) :
      E (T (k : G) F) = (X.compactAction k x).val := by
    have h : V.action (k : G) (E F) = E (T (k : G) F) :=
      P.normalizedInduction_action_embed σ ν (k : G) F
    rw [← h, hF]
    exact (hHC.1 k x).symm
  have hLargest (U : GKStableSubspaces X.compactAction X.lieAction) (hU : U < ⊤) : U ≤ W := by
    let L := (U.val.map (harishChandraSpace R V).subtype).topologicalClosure
    have hL : IsClosed (L : Set V.Space) := Submodule.isClosed_topologicalClosure _
    have hLG : ∀ (g : G), ∀ z ∈ L, V.action g z ∈ L :=
      topologicalClosure_map_invariant hadm hHC U.val U.prop.1 U.prop.2
    have hLne : L ≠ ⊤ := by
      intro he
      have hComap : L.comap (harishChandraSpace R V).subtype = U.val :=
        topologicalClosure_map_comap_eq hadm hHC U.val U.prop.1
      rw [he, Submodule.comap_top] at hComap
      exact hU.ne (Subtype.ext hComap.symm)
    let : NormedAddCommGroup V.Space := π.normedAddCommGroup
    let : InnerProductSpace ℂ V.Space := π.innerProductSpace
    have hOrthNe : Lᗮ ≠ ⊥ := by
      intro he
      apply hLne
      have h : Lᗮᗮ = L.topologicalClosure :=
        @Submodule.orthogonal_orthogonal_eq_closure ℂ V.Space _ _ _ L π.completeSpace
      rw [he, Submodule.bot_orthogonal_eq_top] at h
      have hClosed : L.topologicalClosure = L :=
        le_antisymm (L.topologicalClosure_minimal le_rfl hL) L.le_topologicalClosure
      exact hClosed.symm.trans h.symm
    have hOrthK (k : R.maximalCompact) (y : V.Space) (hy : y ∈ Lᗮ) :
        V.action (k : G) y ∈ Lᗮ := by
      apply (L.mem_orthogonal' _).mpr
      intro z hz
      have hz' := hLG ((k : G)⁻¹) z hz
      have h : ⟪V.action (k : G) y, V.action (k : G) (V.action ((k : G)⁻¹) z)⟫_ℂ =
          ⟪y, V.action ((k : G)⁻¹) z⟫_ℂ := normalizedInduction_inner_compact P σ ν k _ _
      have hInv : V.action (k : G) (V.action ((k : G)⁻¹) z) = z := by
        change (V.action (k : G) * V.action ((k : G)⁻¹)) z = z
        rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      rw [hInv] at h
      exact h.trans (L.inner_left_of_mem_orthogonal hz' hy)
    obtain ⟨y, hyOrth, hyNe⟩ :=
      exists_ne_zero_harishChandra_mem V hadm Lᗮ L.isClosed_orthogonal hOrthNe hOrthK
    obtain ⟨F₂, _, hF₂, _, _⟩ := hIntegral y
    intro x hx
    change j x = 0
    by_contra hxNe
    obtain ⟨F₁, F', hF₁, hF', hWeak⟩ := hIntegral x
    have hF'Ne : ∃ k : R.maximalCompact, F'.val k ≠ 0 := by
      by_contra! h
      have hzero := eq_zero_of_compact_values_eq_zero P.opposite σ ν F' h
      apply hxNe
      apply Subtype.ext
      simpa only [hzero, map_zero] using! hF'.symm
    obtain ⟨k, hk⟩ := hF'Ne
    let T₁ := T ((k : G)⁻¹) F₁
    have hT₁Eq : E T₁ = (X.compactAction k⁻¹ x).val := hTranslate F₁ x hF₁ k⁻¹
    have hT₁ : E T₁ ∈ harishChandraSpace R V := by
      rw [hT₁Eq]
      exact (X.compactAction k⁻¹ x).property
    have hT₁L : E T₁ ∈ L := by
      rw [hT₁Eq]
      exact Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem (U.prop.1 k⁻¹ x hx))
    have hTest (l : R.maximalCompact) : (T (l : G) F₂).val 1 = 0 := by
      let T₂ := T (l : G) F₂
      have hT₂Eq : E T₂ = (X.compactAction l y).val := hTranslate F₂ y hF₂ l
      have hT₂ : E T₂ ∈ harishChandraSpace R V := by
        rw [hT₂Eq]
        exact (X.compactAction l y).property
      have hT₂Orth : E T₂ ∈ Lᗮ := by
        have hAction : (X.compactAction l y).val = V.action (l : G) y.val := hHC.1 l y
        rw [hT₂Eq, hAction]
        exact hOrthK l _ hyOrth
      have hFinite := isOrbitFinite_eval_one P σ ν T₂ hT₂
      apply eq_zero_of_irreducible_orbit_inner σ hData.1.1 hk
      intro m
      have hTend := (hRay T₁ T₂ hT₁ hT₂ m P.regularElement (fun _ ha => ha.2)).2
      have hCoeff :
          (fun t : ℝ => Complex.exp ((P.rho (t • P.regularElement) : ℂ) - ν (t • P.regularElement)) *
            ⟪E T₂, V.action ((P.splitPartExp (t • P.regularElement) : G) * (m : G)) (E T₁)⟫_ℂ) =
            fun _ => 0 := by
        funext t
        rw [L.inner_left_of_mem_orthogonal
          (hLG ((P.splitPartExp (t • P.regularElement) : G) * (m : G)) _ hT₁L) hT₂Orth,
          mul_zero]
      change Tendsto _ atTop (𝓝 (∫ n : N, ⟪T₂.val 1, T₁.val ((m : G)⁻¹ * (n : G))⟫_ℂ ∂μ))
        at hTend
      have hZero : (∫ n : N, ⟪T₂.val 1, T₁.val ((m : G)⁻¹ * (n : G))⟫_ℂ ∂μ) = 0 := by
        exact tendsto_nhds_unique (hTend.congr (congr_fun hCoeff)) tendsto_const_nhds
      have hCov : F'.val ((k : G) * (m : G)⁻¹) = σ.action m (F'.val (k : G)) := by
        have h := ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F'.property (k : G)
          (m⁻¹ : P.zeroLeviSubgroup) (m⁻¹).property
        change F'.val ((k : G) * (m : G)⁻¹) = σ.action (m⁻¹)⁻¹ (F'.val (k : G)) at h
        rw [inv_inv] at h
        exact h
      change ⟪T₂.val 1, σ.action m (F'.val (k : G))⟫_ℂ = 0
      rw [← hCov, (hWeak ((k : G) * (m : G)⁻¹) (T₂.val 1) hFinite).2]
      simpa only [T₁, T, P.normalizedInductionTranslation_apply, inv_inv, mul_assoc] using hZero
    have hF₂zero : F₂ = 0 := by
      apply eq_zero_of_compact_values_eq_zero P σ ν
      intro l
      simpa only [T, P.normalizedInductionTranslation_apply, Subgroup.coe_inv, inv_inv, mul_one]
        using hTest l⁻¹
    exact hyNe (by simpa only [hF₂zero, map_zero] using! hF₂.symm)
  let Y := X.quotient W
  let q : X.Space →ₗ[ℂ] Y.Space := W.val.mkQ
  have hq := X.isIntertwiner_mkQ W
  have hSurj := W.val.mkQ_surjective
  have hKer : LinearMap.ker q = W.val := Submodule.ker_mkQ W.val
  have hY := X.isIrreducible_quotient_of_largest W hW hLargest
  refine ⟨j, hj, ⟨μ, hμ, hIntegral⟩, ⟨W, rfl, hW, hLargest⟩, Y, q, hq, hSurj, hKer, ?_, ?_⟩
  · exact ⟨hY, _, _, hHC, q, hq, hSurj⟩
  · rintro Z ⟨hZ, ρ, dπ, h, p, hp, hpSurj⟩
    obtain ⟨rfl, rfl⟩ := harishChandraActions_eq V h
    have hKerZ : LinearMap.ker p = W.val :=
      X.ker_eq_largest_of_surjective W hW hLargest hp hpSurj hZ
    exact X.isEquivalent_quotient_of_ker_eq W hp hpSurj hKerZ

end Langlands.RealReductive
