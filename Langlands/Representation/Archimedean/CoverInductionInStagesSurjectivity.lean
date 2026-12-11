import Langlands.Representation.Archimedean.CoverFullLeviSections
import Langlands.Representation.Archimedean.CoverInducedSectionFiniteBound
import Langlands.Representation.Archimedean.CoverInductionInStagesCompact
import Langlands.Representation.Archimedean.CoverMinimalCompactSmoothExtension

/-! # Surjectivity in stages from a compact-equivariant Levi section -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Function Multiplicative Langlands.Archimedean
open scoped _root_.Topology

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (σ : P.coverM p →* (V →L[ℂ] V))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

local notation "M" => P.coverM p
local notation "q" => subgroupCover p P.zeroLeviSubgroup
local notation "D" => P.zeroLeviFullParabolic
local notation "σD" => P.zeroLeviFullParabolicRep p σ
local notation "K" => P.zeroLevi.coverMaximalCompact q

variable [CompactSpace ↥(P.zeroLevi.coverMaximalCompact (subgroupCover p P.zeroLeviSubgroup))]

set_option maxHeartbeats 1000000 in
/-- A continuous linear map applied to each translated full-Levi restriction
gives a smooth function of the ambient translate. -/
theorem isSmoothAlong_comp_restrictSectionToFullLevi
    (A : (D).inducedSmooth q σD 0 →ₗ[ℂ] W)
    (hA : Continuous[coverInducedSectionTopology q D σD 0, inferInstance] A)
    {ν : P.ComplexDual} (F : P.inducedSmooth p σ ν) :
    IsSmoothAlong (R.coverOneParameter p)
      (fun g => A (P.restrictSectionToFullLevi p σ hp ν g F)) := by
  obtain ⟨I, C, _, hb⟩ := exists_coverInducedSectionFiniteBound q D σD A hA
  let e : (D).inducedSmooth q σD 0 →ₗ[ℝ] (I → C(K, V)) :=
    (LinearMap.pi fun i : I => coverInducedSectionRightWord q D σD 0 i.val).restrictScalars ℝ
  let f (g : E) := P.restrictSectionToFullLevi p σ hp ν g F
  let d := fun w => iteratedRightDerivative (R.coverOneParameter p) w F.val
  obtain ⟨hc, hd⟩ := sectionRightWord_spec p P σ F
  let j (k : K) : E := k.val.val
  have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  let U (w : List ↥R.lieAlgebra) (g : E) (i : I) : C(K, V) :=
    coverTranslatedRightWord R p hp d hc hd hj w (i.val.map P.zeroLeviLieInclusion) g
  have hLevi (g : E) (w : List ↥P.zeroLevi.lieAlgebra) :
      iteratedRightDerivative (P.zeroLevi.coverOneParameter q) w (f g).val =
        fun l => d (w.map P.zeroLeviLieInclusion) (g * l.val) := by
    refine iteratedRightDerivative_eq_witness (P.zeroLevi.coverOneParameter q)
      (fun w l => d (w.map P.zeroLeviLieInclusion) (g * l.val)) rfl ?_ w
    intro X v l
    simpa only [List.map_cons, Subgroup.coe_mul, ← mul_assoc, P.coe_zeroLevi_coverOneParameter p hp]
      using hd (P.zeroLeviLieInclusion X) (v.map P.zeroLeviLieInclusion) (g * l.val)
  have h₀ : U [] = e ∘ f := by
    funext g i
    ext k
    exact (congrFun (hLevi g i.val) k.val).symm
  have hUc (w : List ↥R.lieAlgebra) : Continuous (U w) :=
    continuous_pi fun i =>
      (coverTranslatedRightWord R p hp d hc hd hj w (i.val.map P.zeroLeviLieInclusion)).continuous
  have hUd (X : R.lieAlgebra) (w : List ↥R.lieAlgebra) (g : E) :
      HasDerivAt (fun t : ℝ => U w (g * R.coverOneParameter p X (ofAdd t))) (U (X :: w) g) 0 :=
    hasDerivAt_pi.2 fun i =>
      hasDerivAt_coverTranslatedRightWord R p hp d hc hd hj X w
        (i.val.map P.zeroLeviLieInclusion) g
  obtain ⟨u, hu₀, huc, hud, _⟩ :=
    exists_derivatives_of_bounded_composition (R.coverOneParameter p) e (A.restrictScalars ℝ)
      hb f U h₀ hUc hUd
  exact ⟨u, hu₀, huc, hud⟩

variable (h : P.IsMinimalRefinement S) (τ : S.coverM p →* (W →L[ℂ] W))

local notation "T" => zeroLeviRefinement h
local notation "τT" => τ.comp (coverMRefinementInclusion p h)

variable {η : (zeroLeviRefinement h).ComplexDual}
  (L : P.zeroLeviFullParabolic.inducedSmooth (subgroupCover p P.zeroLeviSubgroup)
      (P.zeroLeviFullParabolicRep p σ) 0 →ₗ[ℂ]
    (zeroLeviRefinement h).inducedSmooth (subgroupCover p P.zeroLeviSubgroup)
      (τ.comp (coverMRefinementInclusion p h)) η)
  (hL : Continuous[
    coverInducedSectionTopology (subgroupCover p P.zeroLeviSubgroup)
      P.zeroLeviFullParabolic (P.zeroLeviFullParabolicRep p σ) 0,
    coverInducedSectionTopology (subgroupCover p P.zeroLeviSubgroup)
      (zeroLeviRefinement h) (τ.comp (coverMRefinementInclusion p h)) η] L)

/-- On each ambient translate, lift the restriction to the Levi and evaluate
the lift at the identity. -/
def fullLeviSectionLift (ν : P.ComplexDual) : P.inducedSmooth p σ ν →ₗ[ℂ] (E → W) where
  toFun F g := (L (P.restrictSectionToFullLevi p σ hp ν g F)).val 1
  map_add' F F' := funext fun g => by rw [map_add, map_add]; rfl
  map_smul' z F := funext fun g => by rw [map_smul, map_smul]; rfl

include hL in
/-- Evaluation at the identity after a continuous map of Levi sections is
smooth on the translated restrictions. -/
private theorem isSmoothAlong_eval_leviSection {ν : P.ComplexDual} (F : P.inducedSmooth p σ ν) :
    IsSmoothAlong (R.coverOneParameter p) (fullLeviSectionLift p hp σ h τ L ν F) := by
  let A : (D).inducedSmooth q σD 0 →ₗ[ℂ] W :=
    (LinearMap.proj (1 : M)).comp (((T).inducedSmooth q τT η).subtype.comp L)
  let : TopologicalSpace ↥((D).inducedSmooth q σD 0) := coverInducedSectionTopology q D σD 0
  let : TopologicalSpace ↥((T).inducedSmooth q τT η) := coverInducedSectionTopology q T τT η
  have hword := (continuous_coverInducedSectionRightWord q T τT η []).comp hL
  have hA : Continuous A := hword.eval (continuous_const (y := (1 : K)))
  exact isSmoothAlong_comp_restrictSectionToFullLevi p hp σ A hA F

variable [CompleteSpace V]
  (J : (zeroLeviRefinement h).inducedSmooth (subgroupCover p P.zeroLeviSubgroup)
    (τ.comp (coverMRefinementInclusion p h)) η →ₗ[ℂ] V)
  (I : Finset (List ↥P.zeroLevi.lieAlgebra)) {C : ℝ}
  (hB : ∀ F, ‖J F‖ ≤ C * ‖fun i : I =>
    coverInducedSectionRightWord (subgroupCover p P.zeroLeviSubgroup)
      (zeroLeviRefinement h) (τ.comp (coverMRefinementInclusion p h)) η i.val F‖)
  (hJ : ∀ (l : P.zeroLeviSubgroup.comap p) F,
    J ((zeroLeviRefinement h).inducedSectionLeftTranslate (subgroupCover p P.zeroLeviSubgroup)
      (τ.comp (coverMRefinementInclusion p h)) η l F) = σ (show P.coverM p from l) (J F))
  (hLK : ∀ (l : P.zeroLevi.coverMaximalCompact (subgroupCover p P.zeroLeviSubgroup)) s,
    L (P.zeroLeviFullParabolic.inducedSectionLeftTranslate (subgroupCover p P.zeroLeviSubgroup)
      (P.zeroLeviFullParabolicRep p σ) 0 l.val s) =
    (zeroLeviRefinement h).inducedSectionLeftTranslate (subgroupCover p P.zeroLeviSubgroup)
      (τ.comp (coverMRefinementInclusion p h)) η l.val (L s))
  (hJL : ∀ s, J (L s) = s.val 1)

include hL hLK hJL in
set_option maxHeartbeats 1500000 in
/-- A continuous compact-equivariant lift of full-Levi sections through an
intertwiner gives surjectivity of the induced map on compact pictures. -/
theorem refinedLeviCompactMap_surjective_of_leviSection :
    Surjective (refinedLeviCompactMap p h τ hp σ J I hB hJ) := by
  intro v
  obtain ⟨F, hF⟩ := (show LinearMap.range (inducedCompactRestriction p P σ 0) from v).property
  let s (g : E) := P.restrictSectionToFullLevi p σ hp 0 g F
  let u := fullLeviSectionLift p hp σ h τ L 0 F
  have hu : IsSmoothAlong (R.coverOneParameter p) u :=
    isSmoothAlong_eval_leviSection p hp σ h τ L hL F
  have hu_mul (g : E) (l : K) : u (g * l.val.val) = (L (s g)).val l.val := by
    have hs : s (g * l.val.val) = (D).inducedSectionLeftTranslate q σD 0 (l⁻¹).val (s g) := by
      apply Subtype.ext
      funext m
      change F.val ((g * l.val.val) * m.val) = F.val (g * (((l⁻¹).val)⁻¹ * m : M).val)
      simp only [Subgroup.coe_inv, inv_inv, Subgroup.coe_mul, mul_assoc]
    change (L (s (g * l.val.val))).val 1 = _
    rw [hs, hLK l⁻¹]
    change (L (s g)).val (((l⁻¹).val)⁻¹ * 1) = _
    simp only [Subgroup.coe_inv, inv_inv, mul_one]
  have hS : IsMinimalParabolicPair S := (isMinimal_iff_isMinimalParabolicPair S).mp h.1
  have hT : IsMinimalParabolicPair T :=
    (isMinimal_iff_isMinimalParabolicPair T).mp (isMinimal_zeroLeviRefinement h)
  have hq := hp.subgroupCover P.zeroLeviSubgroup
  let c : S.compactSmooth p τ := ⟨fun k => u k, by
    constructor
    · obtain ⟨d, h₀, hc, hd⟩ := hu
      let j : R.realKAlgebra → R.lieAlgebra := Subtype.val
      refine ⟨fun w k => d (w.map j) k.val, ?_, ?_, ?_⟩
      · funext k
        exact congrFun h₀ k.val
      · exact fun _ => (hc _).comp continuous_subtype_val
      · intro X w k
        simpa only [List.map_cons, Subgroup.coe_mul, R.coe_compactOneParameter p hp]
          using hd (j X) (w.map j) k.val
    · intro k m hk hm
      have hm' : m ∈ ((T).coverM q).map (M).subtype := by
        rwa [map_zeroLeviRefinement_coverM p h]
      obtain ⟨l, hl, hlm⟩ := hm'
      subst m
      let lK : K := ⟨l, (T).coverM_le_coverMaximalCompact_of_minimal q hT hl⟩
      change u (k.val * l.val) = τ ⟨l.val, hm⟩⁻¹ (u k)
      rw [hu_mul k lK]
      have hcov := (L (s k)).property.2 1 ⟨l, hl⟩ 0 1
      simp only [Subgroup.coe_one, (T).coverA_zero q hq, mul_one, map_zero,
        Complex.ofReal_zero, add_zero, neg_zero, Complex.exp_zero, one_smul,
        MonoidHom.comp_apply, map_inv] at hcov
      change (L (s k)).val ((1 : M) * l) = τ ⟨l.val, hm⟩⁻¹ (u k) at hcov
      rwa [one_mul] at hcov⟩
  let F' := extendMinimalCompactSmooth p S hp hS τ (refinementParameter h η 0) c
  let v' : InducedFamilyCompactPicture p S τ :=
    (inducedCompactRestriction p S τ 0).rangeRestrict (extendMinimalCompactSmooth p S hp hS τ 0 c)
  have hF' : RealizesInducedFamilyVector p S τ F' v' :=
    (inducedCompactRestriction_extendMinimalCompactSmooth p S hp hS τ _ c).trans
      (inducedCompactRestriction_extendMinimalCompactSmooth p S hp hS τ 0 c).symm
  have hres (k : R.coverMaximalCompact p) :
      restrictRefinedSectionToLevi p h τ hp η 0 k F' = L (s k) := by
    apply (T).inducedCompactRestriction_injective_of_minimal q hq hT τT η
    funext l
    have hl := l.property
    change q l.val ∈ P.zeroLevi.maximalCompact at hl
    rw [P.zeroLevi_maximalCompact] at hl
    let l' : R.coverMaximalCompact p := ⟨l.val.val, hl⟩
    exact (congrFun (inducedCompactRestriction_extendMinimalCompactSmooth p S hp hS τ _ c)
      (k * l')).trans (hu_mul k l)
  refine ⟨v', ?_⟩
  apply Subtype.ext
  funext k
  have he := congrFun (refinedLeviCompactMap_realizes p h τ hp σ J I hB hJ 0 hF') k
  change J (restrictRefinedSectionToLevi p h τ hp η 0 k F') =
    refinedLeviCompactMap p h τ hp σ J I hB hJ v' k at he
  change refinedLeviCompactMap p h τ hp σ J I hB hJ v' k = v k
  rw [← he, hres, hJL]
  change F.val (k.val * (1 : M).val) = v k
  rw [Subgroup.coe_one, mul_one]
  exact congrFun hF k

end Langlands.RealReductive.ParabolicPair
