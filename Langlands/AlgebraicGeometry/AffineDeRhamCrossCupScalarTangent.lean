import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarTangent
import Langlands.AlgebraicGeometry.AffineDeRhamProductCupTerms

/-! # Tangent evaluation of cross cup cochains through a dual-number point -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Picard.DualNumberThickening
open RelativeForms

section PointValue

variable {R : Type u} [CommRing R] {k : Type u} [Field k] [Algebra R k] {Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of R)} (V : Scheme.AffineOpenCover.{u} Y)
  (c : Spec (CommRingCat.of (DualNumber k)) ⟶ Y)
  (hcg : c ≫ g = dualNumberProjection k ≫ scalarBaseMap (R := R) k)

/-- The value of a degree-zero one-form cochain at a dual-number point lying in
the chart of a one-tuple. -/
def pointFormValue (τ : Fin 1 → V.I₀) (hτ : ⊤ ≤ c ⁻¹ᵁ inter (coverOpens V) τ)
    (ω : Cochains V (oneForms g) 0) : k :=
  epsilonEvaluation (pointSectionMap c hcg hτ) (ω τ)

private lemma pointSectionMap_restrict {W W' : Y.Opens} (hle : W' ≤ W) (hW : ⊤ ≤ c ⁻¹ᵁ W)
    (hW' : ⊤ ≤ c ⁻¹ᵁ W') (x : (sectionAlgebras g).obj (op W)) :
    pointSectionMap c hcg hW' (((sectionAlgebras g).map (homOfLE hle).op).hom x) =
      pointSectionMap c hcg hW x := by
  change ((Y.presheaf.map (homOfLE hle).op ≫ c.appLE W' ⊤ hW') ≫
    (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom).hom x =
    ((c.appLE W ⊤ hW) ≫ (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom).hom x
  rw [Scheme.Hom.map_appLE]

private lemma pointFormValue_restrict {W W' : Y.Opens} (hle : W' ≤ W) (hW : ⊤ ≤ c ⁻¹ᵁ W)
    (hW' : ⊤ ≤ c ⁻¹ᵁ W') (ω : (oneForms g).obj (op W)) :
    epsilonEvaluation (pointSectionMap c hcg hW') ((oneForms g).map (homOfLE hle).op ω) =
      epsilonEvaluation (pointSectionMap c hcg hW) ω := by
  have h := epsilonEvaluation_natural (pointSectionMap c hcg hW)
    ((sectionAlgebras g).map (homOfLE hle).op).hom (AlgHom.id R k)
    (pointSectionMap c hcg hW') (fun x => by
      rw [pointSectionMap_restrict c hcg hle hW hW']
      ext <;> rfl) ω
  exact h.symm

private lemma pointFormValue_congr (ω : Cochains V (oneForms g) 0) {τ τ' : Fin 1 → V.I₀}
    (e : τ = τ') (hτ : ⊤ ≤ c ⁻¹ᵁ inter (coverOpens V) τ)
    (hτ' : ⊤ ≤ c ⁻¹ᵁ inter (coverOpens V) τ') :
    pointFormValue V c hcg τ hτ ω = pointFormValue V c hcg τ' hτ' ω := by
  subst e
  rfl

/-- On a Čech-closed degree-zero one-form cochain, the value at the point does
not depend on the chart containing it. -/
theorem pointFormValue_eq (ω : Cochains V (oneForms g) 0)
    (hω : cechD V (oneForms g) 0 ω = 0) (τ τ' : Fin 1 → V.I₀)
    (hτ : ⊤ ≤ c ⁻¹ᵁ inter (coverOpens V) τ) (hτ' : ⊤ ≤ c ⁻¹ᵁ inter (coverOpens V) τ') :
    pointFormValue V c hcg τ hτ ω = pointFormValue V c hcg τ' hτ' ω := by
  let s : Fin 2 → V.I₀ := ![τ 0, τ' 0]
  have hs0 : s ∘ vertex 0 = τ := funext fun i => by fin_cases i; rfl
  have hs1 : s ∘ vertex 1 = τ' := funext fun i => by fin_cases i; rfl
  have hsW : ⊤ ≤ c ⁻¹ᵁ inter (coverOpens V) s := by
    intro x hx
    have h₀ := hτ hx
    have h₁ := hτ' hx
    rw [Scheme.Hom.mem_preimage, Langlands.Cohomology.Cech.mem_inter] at h₀ h₁ ⊢
    intro j
    fin_cases j
    · exact h₀ 0
    · exact h₁ 0
  have h := congrFun hω s
  rw [cechD_zero_apply, Pi.zero_apply, sub_eq_zero] at h
  have e₁ := pointFormValue_restrict c hcg (inter_le_comp s (vertex 1)) (hs1 ▸ hτ') hsW
    (ω (s ∘ vertex 1))
  have e₀ := pointFormValue_restrict c hcg (inter_le_comp s (vertex 0)) (hs0 ▸ hτ) hsW
    (ω (s ∘ vertex 0))
  have h' := congrArg (epsilonEvaluation (pointSectionMap c hcg hsW)) h
  change epsilonEvaluation (pointSectionMap c hcg hsW)
      ((oneForms g).map (homOfLE (inter_le_comp s (vertex 1))).op (ω (s ∘ vertex 1))) =
    epsilonEvaluation (pointSectionMap c hcg hsW)
      ((oneForms g).map (homOfLE (inter_le_comp s (vertex 0))).op (ω (s ∘ vertex 0))) at h'
  rw [e₁, e₀] at h'
  refine (pointFormValue_congr V c hcg ω hs0.symm hτ (hs0 ▸ hτ)).trans (Eq.trans ?_
    (pointFormValue_congr V c hcg ω hs1 (hs1 ▸ hτ') hτ'))
  exact h'.symm

end PointValue

section CrossCup

variable {R : Type u} [CommRing R] {k : Type u} [Field k] [Algebra R k] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (a : thickening (scalarStructure πX k) ⟶ P)
  (ha : a ≫ πP = projection (scalarStructure πX k) ≫ scalarStructure πX k ≫ scalarBaseMap k)
  (U' : Scheme.AffineOpenCover.{u} (scalarScheme πX k))
  (α : U'.I₀ → (productAffineCover hP U V).I₀)
  (hα : ∀ i, projection (scalarStructure πX k) ⁻¹ᵁ coverOpens U' i ≤
    a ⁻¹ᵁ coverOpens (productAffineCover hP U V) (α i))

local notation "W" => productAffineCover hP U V
local notation "Z" => scalarStructure πX k

/-- The pullback of a degree-one function cochain to the cover of the special
fibre through the scalar pullback and the chart assignment. -/
def reducedFunctionPullback (γ : U'.I₀ → U.I₀)
    (hγ : ∀ i, coverOpens U' i ≤ (𝟙 (scalarScheme πX k)) ⁻¹ᵁ
      coverOpens (scalarAffineCover πX k U) (γ i)) {p : ℕ}
    (x : Cochains U (functions πX) p) : Cochains U' (functions (scalarStructure πX k)) p :=
  pullFunctions (U := U') (V := scalarAffineCover πX k U) (𝟙 (scalarScheme πX k))
    (Category.id_comp (scalarStructure πX k)) γ hγ p (scalarPullFunctions πX k U p x)

variable (hb : a ≫ p₁ = projection (scalarStructure πX k) ≫ scalarProjection πX k)
  (c : Spec (CommRingCat.of (DualNumber k)) ⟶ Y)
  (hcg : c ≫ πY = dualNumberProjection k ≫ scalarBaseMap (R := R) k)
  (hc : a ≫ p₂ = structureMap (scalarStructure πX k) ≫ c)

private lemma appLE_cochain_congr {S : Scheme.{u}} (q : S ⟶ X) {ρ ρ' : Fin 2 → U.I₀}
    (hρ : ρ = ρ') (O : S.Opens) (h : O ≤ q ⁻¹ᵁ inter (coverOpens U) ρ)
    (h' : O ≤ q ⁻¹ᵁ inter (coverOpens U) ρ') (c : Cochains U (functions πX) 1) :
    (q.appLE _ O h).hom (c ρ) = (q.appLE _ O h').hom (c ρ') := by
  subst hρ
  rfl

include hb hc in
/-- The tangent evaluation of the cross cup cochain of a cocycle on the first
factor and a closed form on the second is the reduced function cochain of the
cocycle times the value of the form at the point. -/
theorem scalarTangentCochainEvaluation_cupOne_closedForm (x : cocycles πX U)
    (ω : closedForms πY V)
    (hpt : ∀ σ : Fin 2 → U'.I₀,
      ⊤ ≤ c ⁻¹ᵁ inter (coverOpens V) ((Prod.snd ∘ (α ∘ σ)) ∘ vertex 1))
    (τ₀ : Fin 1 → V.I₀) (hτ₀ : ⊤ ≤ c ⁻¹ᵁ inter (coverOpens V) τ₀)
    (γ : U'.I₀ → U.I₀) (hγα : ∀ i, (α i).1 = γ i)
    (hγ : ∀ i, coverOpens U' i ≤ (𝟙 (scalarScheme πX k)) ⁻¹ᵁ
      coverOpens (scalarAffineCover πX k U) (γ i)) :
    scalarTangentCochainEvaluation a ha U' (W) α hα 1
        (cupOneCochain πP (W) (productFstC1 hπ hP U V x.val)
          (productSndC1 hπ hP U V (0, ω.val))).2.1 =
      pointFormValue V c hcg τ₀ hτ₀ ω.val •
        reducedFunctionPullback U U' γ hγ x.val.1 := by
  funext σ
  let w : Fin 2 → (W).I₀ := α ∘ σ
  let hfst := productAffineCover_le_fstPreimage hP U V
  let hsnd := productAffineCover_le_sndPreimage hP U V
  let τ : Fin 1 → V.I₀ := (Prod.snd ∘ w) ∘ vertex 1
  let O := inter (coverOpens (W)) w
  let O' := inter (coverOpens (scalarAffineCover πP k (W))) w
  let e : O' ≤ scalarProjection πP k ⁻¹ᵁ O := (inter_scalarAffineCover πP k (W) w).le
  let h' := tangentTuple_le (scalarThickeningMap a ha) U' (scalarAffineCover πP k (W)) α
    (scalarThickening_le a ha U' (W) α hα) σ
  let φ := scalarSectionMap πP k O O' e
  let hφ := scalarSectionMap_commutes πP k O O' e
  let G := tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
  let le₁ : O ≤ p₁ ⁻¹ᵁ inter (coverOpens U) (Prod.fst ∘ w) :=
    Langlands.Cohomology.Cech.inter_le_preimage p₁ hfst w
  let le₂ : O ≤ p₂ ⁻¹ᵁ inter (coverOpens V) τ :=
    (inter_le_comp w (vertex 1)).trans
      (Langlands.Cohomology.Cech.inter_le_preimage p₂ hsnd (w ∘ vertex 1))
  let s₁ := sectionAlgHomOver p₁ hπ le₁ (x.val.1 (Prod.fst ∘ w))
  let η := mapOne (sectionAlgHomOver p₂ (hP.w.symm.trans hπ) le₂) (ω.val τ)
  have hcup : (cupOneCochain πP (W) (productFstC1 hπ hP U V x.val)
      (productSndC1 hπ hP U V (0, ω.val))).2.1 w = s₁ • η := by
    simp only [cupOneCochain, productSndC1, productFstC1, map_zero, Pi.zero_apply, zero_smul,
      sub_zero]
    exact congrArg (fun η' => s₁ • η') (restrictCochain_pullOneForms (U := W) (V := V) p₂
      (hP.w.symm.trans hπ) Prod.snd hsnd ω.val w (vertex 1))
  let toSec : (functions (scalarStructure πX k)).obj (op (inter (coverOpens U') σ)) →
      (sectionAlgebras (scalarStructure πX k)).obj (op (inter (coverOpens U') σ)) := id
  have hstep : scalarTangentCochainEvaluation a ha U' (W) α hα 1
      (cupOneCochain πP (W) (productFstC1 hπ hP U V x.val)
        (productSndC1 hπ hP U V (0, ω.val))).2.1 σ =
      (G (φ s₁)).fst * toSec (tangentSectionEvaluation (scalarThickeningMap a ha)
        (scalarThickeningMap_over a ha) h' (mapOneAcross φ hφ η)) := by
    change tangentSectionEvaluation (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
      (mapOneAcross φ hφ ((cupOneCochain πP (W) (productFstC1 hπ hP U V x.val)
        (productSndC1 hπ hP U V (0, ω.val))).2.1 w)) = _
    rw [hcup, (mapOneAcross φ hφ).map_smulₛₗ]
    exact epsilonEvaluation_smul G (φ s₁) (mapOneAcross φ hφ η)
  have hc₁ : inter (coverOpens U') σ ≤ (closedPoint (scalarStructure πX k) ≫ a ≫ p₁) ⁻¹ᵁ
      inter (coverOpens U) (Prod.fst ∘ w) := by
    intro y hy
    have h1 : closedPoint (scalarStructure πX k) y ∈
        projection (scalarStructure πX k) ⁻¹ᵁ inter (coverOpens U') σ := by
      rw [Scheme.Hom.mem_preimage, projection_closedPoint_apply]
      exact hy
    have h2 := e (h' h1)
    have h3 : closedPoint (scalarStructure πX k) y ∈ a ⁻¹ᵁ O := by
      rw [← scalarThickeningMap_fst a ha]
      exact h2
    exact le₁ h3
  have hfst' := tangentSectionMap_scalar_pulled_fst a ha e h' p₁ hπ le₁ hc₁ (x.val.1 (Prod.fst ∘ w))
  have hω₀ : cechD V (oneForms πY) 0 ω.val = 0 := ω.property.1
  have hsnd' := scalarTangentEvaluation_pulled_of_structureMap a ha e h' p₂
    (hP.w.symm.trans hπ) le₂ c hcg (hpt σ) hc (ω.val τ)
  have hval : epsilonEvaluation (pointSectionMap c hcg (hpt σ)) (ω.val τ) =
      pointFormValue V c hcg τ₀ hτ₀ ω.val :=
    pointFormValue_eq V c hcg ω.val hω₀ τ τ₀ (hpt σ) hτ₀
  have hfw : Prod.fst ∘ w = γ ∘ σ := funext fun i => hγα (σ i)
  have hA : ((closedPoint (scalarStructure πX k) ≫ a ≫ p₁).appLE
      (inter (coverOpens U) (Prod.fst ∘ w)) (inter (coverOpens U') σ) hc₁).hom
        (x.val.1 (Prod.fst ∘ w)) = reducedFunctionPullback U U' γ hγ x.val.1 σ := by
    have hq : closedPoint (scalarStructure πX k) ≫ a ≫ p₁ =
        𝟙 (scalarScheme πX k) ≫ scalarProjection πX k := by
      rw [hb, ← Category.assoc, closedPoint_projection]
    change _ = ((scalarProjection πX k).appLE (inter (coverOpens U) (γ ∘ σ))
      (inter (coverOpens (scalarAffineCover πX k U)) (γ ∘ σ))
        (inter_scalarAffineCover πX k U (γ ∘ σ)).le ≫
      Scheme.Hom.appLE (𝟙 (scalarScheme πX k))
        (inter (coverOpens (scalarAffineCover πX k U)) (γ ∘ σ))
        (inter (coverOpens U') σ)
        (Langlands.Cohomology.Cech.inter_le_preimage (𝟙 (scalarScheme πX k)) hγ σ)).hom
      (x.val.1 (γ ∘ σ))
    rw [Scheme.Hom.appLE_comp_appLE]
    have hc₂ : inter (coverOpens U') σ ≤ (𝟙 (scalarScheme πX k) ≫ scalarProjection πX k) ⁻¹ᵁ
        inter (coverOpens U) (Prod.fst ∘ w) := by
      rw [← hq]
      exact hc₁
    rw [appLE_eq_of_eq hq _ _ hc₁ hc₂]
    exact appLE_cochain_congr U _ hfw _ _ _ x.val.1
  let T := (sectionAlgebras (scalarStructure πX k)).obj (op (inter (coverOpens U') σ))
  refine (hstep.trans (congrArg₂ (fun (u v : T) => u * v) hfst' (congrArg toSec hsnd'))).trans ?_
  refine (congrArg₂ (fun (u v : T) => u * v) hA (congrArg (fun z =>
    toSec ((baseSectionMap (scalarStructure πX k) (inter (coverOpens U') σ)).hom z)) hval)).trans ?_
  exact mul_comm _ _

include hb in
/-- The tangent evaluation of the cross cup cochain of a closed form on the
first factor and a cocycle on the second vanishes. -/
theorem scalarTangentCochainEvaluation_cupOne_closedForm_fst (f : closedForms πX U)
    (y : cocycles πY V) :
    scalarTangentCochainEvaluation a ha U' (W) α hα 1
        (cupOneCochain πP (W) (productFstC1 hπ hP U V (0, f.val))
          (productSndC1 hπ hP U V y.val)).2.1 = 0 := by
  funext σ
  let w : Fin 2 → (W).I₀ := α ∘ σ
  let hfst := productAffineCover_le_fstPreimage hP U V
  let hsnd := productAffineCover_le_sndPreimage hP U V
  let τ : Fin 1 → U.I₀ := (Prod.fst ∘ w) ∘ vertex 0
  let O := inter (coverOpens (W)) w
  let O' := inter (coverOpens (scalarAffineCover πP k (W))) w
  let e : O' ≤ scalarProjection πP k ⁻¹ᵁ O := (inter_scalarAffineCover πP k (W) w).le
  let h' := tangentTuple_le (scalarThickeningMap a ha) U' (scalarAffineCover πP k (W)) α
    (scalarThickening_le a ha U' (W) α hα) σ
  let φ := scalarSectionMap πP k O O' e
  let hφ := scalarSectionMap_commutes πP k O O' e
  let G := tangentSectionMap (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
  let le₁ : O ≤ p₁ ⁻¹ᵁ inter (coverOpens U) τ :=
    (inter_le_comp w (vertex 0)).trans
      (Langlands.Cohomology.Cech.inter_le_preimage p₁ hfst (w ∘ vertex 0))
  let le₂ : O ≤ p₂ ⁻¹ᵁ inter (coverOpens V) (Prod.snd ∘ w) :=
    Langlands.Cohomology.Cech.inter_le_preimage p₂ hsnd w
  let s₂ := sectionAlgHomOver p₂ (hP.w.symm.trans hπ) le₂ (y.val.1 (Prod.snd ∘ w))
  let η := mapOne (sectionAlgHomOver p₁ hπ le₁) (f.val τ)
  have hcup : (cupOneCochain πP (W) (productFstC1 hπ hP U V (0, f.val))
      (productSndC1 hπ hP U V y.val)).2.1 w = -(s₂ • η) := by
    simp only [cupOneCochain, productSndC1, productFstC1, map_zero, Pi.zero_apply, zero_smul,
      zero_sub]
    exact congrArg (fun η' => -(s₂ • η')) (restrictCochain_pullOneForms (U := W) (V := U) p₁
      hπ Prod.fst hfst f.val w (vertex 0))
  have hV : inter (coverOpens U') σ ≤ scalarProjection πX k ⁻¹ᵁ inter (coverOpens U) τ := by
    intro z hz
    have h1 : closedPoint (scalarStructure πX k) z ∈
        projection (scalarStructure πX k) ⁻¹ᵁ inter (coverOpens U') σ := by
      rw [Scheme.Hom.mem_preimage, projection_closedPoint_apply]
      exact hz
    have h2 := e (h' h1)
    have h3 : closedPoint (scalarStructure πX k) z ∈ a ⁻¹ᵁ O := by
      rw [← scalarThickeningMap_fst a ha]
      exact h2
    have h4 : closedPoint (scalarStructure πX k) z ∈ (a ≫ p₁) ⁻¹ᵁ inter (coverOpens U) τ :=
      le₁ h3
    rw [hb] at h4
    change (scalarProjection πX k).base ((projection (scalarStructure πX k)).base
      ((closedPoint (scalarStructure πX k)).base z)) ∈ inter (coverOpens U) τ at h4
    rwa [projection_closedPoint_apply] at h4
  have hzero := scalarTangentEvaluation_pulled_of_projection a ha e h' p₁ hπ le₁
    (scalarProjection πX k) hb hV (f.val τ)
  change tangentSectionEvaluation (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h'
    (mapOneAcross φ hφ ((cupOneCochain πP (W) (productFstC1 hπ hP U V (0, f.val))
      (productSndC1 hπ hP U V y.val)).2.1 w)) = 0
  rw [hcup, (mapOneAcross φ hφ).map_neg, (mapOneAcross φ hφ).map_smulₛₗ,
    (tangentSectionEvaluation (scalarThickeningMap a ha) (scalarThickeningMap_over a ha) h').map_neg]
  change -(epsilonEvaluation G (φ s₂ • mapOneAcross φ hφ η)) = 0
  have hzero' : epsilonEvaluation G (mapOneAcross φ hφ η) = 0 := hzero
  rw [epsilonEvaluation_smul, hzero', mul_zero, neg_zero]

end CrossCup

end Langlands.AlgebraicGeometry.AffineCechDeRham
