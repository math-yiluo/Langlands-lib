import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs
import Langlands.Representation.RealReductive.LanglandsClassification.NormalizedInductionCompactUnitary

/-!
# The largest proper kernel from the scalar formulas

Admissibility of normalized induction and the scalar integral and ray limit
identify the largest proper submodule with the kernel of the opposite intertwiner.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Filter Langlands.Analysis Langlands.Archimedean MeasureTheory _root_.Topology
open scoped InnerProductSpace

open private harishChandraActions_eq isUnitary_of_temperedInducing
  eq_zero_of_irreducible_orbit_inner eq_zero_of_compact_values_eq_zero
  isOrbitFinite_eval_one exists_ne_zero_harishChandra_mem from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The opposite integral and normalized coefficient limit give the
published largest-kernel and unique-quotient assertions. -/
def LanglandsQuotientUniqueFromScalarFormulasStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  LanglandsQuotientUniqueStatement.{u, v, w} R

theorem langlandsQuotientUniqueFromScalarFormulas :
    LanglandsQuotientUniqueFromScalarFormulasStatement.{u, v, w} R := by
  classical
  intro hIntertwining hLimit hR P σ ν hData
  let π := P.normalizedInduction σ ν
  let V := π.toFrechet
  let V' := (P.opposite.normalizedInduction σ ν).toFrechet
  let hHC := isHarishChandraModuleOf_harishChandra R V
  let hHC' := isHarishChandraModuleOf_harishChandra R V'
  let X := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V) hHC
  let X' := GKModule.ofRepresentation V' (harishChandraKAction R V') (harishChandraLieAction R V') hHC'
  let E : P.normalizedInductionSmooth σ ν →ₗ[ℂ] V.Space := P.normalizedInductionEmbed σ ν
  let T := P.normalizedInductionTranslation σ ν
  let N := P.coverNbar (MonoidHom.id G)
  let : MeasurableSpace N := borel N
  have hadm : IsAdmissibleLC V.action R.maximalCompact :=
    P.isAdmissible_normalizedInduction_of_isIrreducible σ ν
      (isUnitary_of_temperedInducing P σ hData.1) hData.1.1
  obtain ⟨μ, hμ, _, hRay⟩ := hLimit hR P σ ν hData
  obtain ⟨j, hj, hjNe, hIntegral⟩ := hIntertwining hR P σ ν hData μ hμ
  change X.Space →ₗ[ℂ] X'.Space at j
  change X.IsIntertwiner X' j at hj
  let W := hj.stableKernel
  have hW : W < ⊤ := hj.stableKernel_lt_top hjNe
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
      have h : Lᗮᗮ = L.topologicalClosure :=
        @Submodule.orthogonal_orthogonal_eq_closure ℂ V.Space _ _ _ L π.completeSpace
      rw [he, Submodule.bot_orthogonal_eq_top] at h
      have hClosed : L.topologicalClosure = L :=
        le_antisymm (L.topologicalClosure_minimal le_rfl hL) L.le_topologicalClosure
      exact hLne (hClosed.symm.trans h.symm)
    have hOrthK (k : R.maximalCompact) (y : V.Space) (hy : y ∈ Lᗮ) :
        V.action (k : G) y ∈ Lᗮ := by
      apply (L.mem_orthogonal' _).mpr
      intro z hz
      have h := normalizedInductionCompactUnitary (R := R) P σ ν k y (V.action ((k : G)⁻¹) z)
      have hInv : V.action (k : G) (V.action ((k : G)⁻¹) z) = z := by
        change (V.action (k : G) * V.action ((k : G)⁻¹)) z = z
        rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      change ⟪V.action (k : G) y, V.action (k : G) (V.action ((k : G)⁻¹) z)⟫_ℂ =
        ⟪y, V.action ((k : G)⁻¹) z⟫_ℂ at h
      rw [hInv] at h
      exact h.trans (L.inner_left_of_mem_orthogonal (hLG _ _ hz) hy)
    obtain ⟨y, hyOrth, hyNe⟩ :=
      exists_ne_zero_harishChandra_mem V hadm Lᗮ L.isClosed_orthogonal hOrthNe hOrthK
    obtain ⟨F₂, _, hF₂, _, _⟩ := hIntegral y
    intro x hx
    change j x = 0
    by_contra hxNe
    obtain ⟨F₁, F', hF₁, hF', hWeak⟩ := hIntegral x
    obtain ⟨k, hk⟩ : ∃ k : R.maximalCompact, F'.val k ≠ 0 := by
      by_contra! h
      have hzero := eq_zero_of_compact_values_eq_zero P.opposite σ ν F' h
      apply hxNe
      apply Subtype.ext
      simpa only [hzero, map_zero] using! hF'.symm
    let T₁ := T ((k : G)⁻¹) F₁
    have hT₁Eq : E T₁ = (X.compactAction k⁻¹ x).val := hTranslate F₁ x hF₁ k⁻¹
    have hT₁ : E T₁ ∈ harishChandraSpace R V := hT₁Eq.symm ▸ (X.compactAction k⁻¹ x).property
    have hT₁L : E T₁ ∈ L := by
      rw [hT₁Eq]
      exact Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem (U.prop.1 k⁻¹ x hx))
    have hTest (l : R.maximalCompact) : (T (l : G) F₂).val 1 = 0 := by
      let T₂ := T (l : G) F₂
      have hT₂Eq : E T₂ = (X.compactAction l y).val := hTranslate F₂ y hF₂ l
      have hT₂ : E T₂ ∈ harishChandraSpace R V := hT₂Eq.symm ▸ (X.compactAction l y).property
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
          (hLG ((P.splitPartExp (t • P.regularElement) : G) * (m : G)) _ hT₁L) hT₂Orth, mul_zero]
      change Tendsto _ atTop (𝓝 (∫ n : N, ⟪T₂.val 1, T₁.val ((m : G)⁻¹ * (n : G))⟫_ℂ ∂μ))
        at hTend
      have hZero : (∫ n : N, ⟪T₂.val 1, T₁.val ((m : G)⁻¹ * (n : G))⟫_ℂ ∂μ) = 0 :=
        tendsto_nhds_unique (hTend.congr (congr_fun hCoeff)) tendsto_const_nhds
      have hCov : F'.val ((k : G) * (m : G)⁻¹) = σ.action m (F'.val (k : G)) := by
        have h := ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F'.property (k : G)
          (m⁻¹ : P.zeroLeviSubgroup) (m⁻¹).property
        change F'.val ((k : G) * (m : G)⁻¹) = σ.action (m⁻¹)⁻¹ (F'.val (k : G)) at h
        rw [inv_inv] at h
        exact h
      change ⟪T₂.val 1, σ.action m (F'.val (k : G))⟫_ℂ = 0
      rw [← hCov, (hWeak ((k : G) * (m : G)⁻¹) (T₂.val 1) hFinite).2]
      simpa only [T₁, T, P.normalizedInductionTranslation_apply, inv_inv, mul_assoc] using hZero
    have hF₂zero := eq_zero_of_compact_values_eq_zero P σ ν F₂ (fun l => by
      simpa only [T, P.normalizedInductionTranslation_apply, Subgroup.coe_inv, inv_inv, mul_one]
        using hTest l⁻¹)
    exact hyNe (by simpa only [hF₂zero, map_zero] using! hF₂.symm)
  let Y := X.quotient W
  let q : X.Space →ₗ[ℂ] Y.Space := W.val.mkQ
  have hq := X.isIntertwiner_mkQ W
  have hSurj := W.val.mkQ_surjective
  have hKer : LinearMap.ker q = W.val := Submodule.ker_mkQ W.val
  have hY := X.isIrreducible_quotient_of_largest W hW hLargest
  refine ⟨_, _, hHC, _, _, hHC', j, hj, ⟨μ, hμ, hIntegral⟩, ⟨W, rfl, hW, hLargest⟩,
    Y, q, hq, hSurj, hKer, ?_, ?_⟩
  · exact ⟨hY, _, _, hHC, q, hq, hSurj⟩
  · rintro Z ⟨hZ, ρ, dπ, h, p, hp, hpSurj⟩
    obtain ⟨rfl, rfl⟩ := harishChandraActions_eq V h
    have hKerZ : LinearMap.ker p = W.val :=
      X.ker_eq_largest_of_surjective W hW hLargest hp hpSurj hZ
    exact X.isEquivalent_quotient_of_ker_eq W hp hpSurj hKerZ

end Langlands.RealReductive
