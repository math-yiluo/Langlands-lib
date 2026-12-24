import Langlands.Endoscopy.LocalDuality.InnerFormTwistStatement
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.Rational.FiniteGaloisProjectiveTwist
import Langlands.GroupScheme.GaloisCocycleRefinement
import Langlands.GroupScheme.Rational.TorusTransporterWeylCocycle
import Langlands.GroupScheme.LocalGroupIsoBorelRefinement
import Langlands.GroupScheme.Rational.UnipotentRadicalProperties
import Langlands.Cohomology.Profinite.OpenNormal
import Langlands.Endoscopy.TwistedConjugacy
import Mathlib.FieldTheory.Galois.Profinite

/-! # Projective twisting over an algebraic Galois extension -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Endoscopy.LocalDuality.BorelSerre
open GroupScheme GaloisPointComparison GaloisCocycle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation:max "P" G:max => affinePoints G (CommAlgCat.of F K)
local notation "Γ" => (K ≃ₐ[F] K)

/-- Change of the local chart under every automorphism and on every test. -/
def Twists (c : Γ → P G) (e : LocalGroupIso G H (cover F K)) : Prop :=
  ∀ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ cover F K) (σ : Γ) (x : T ⟶ G.X),
    e.toFun (a ≫ arrow F K σ) x = e.toFun a ((a ≫ c σ) * x * (a ≫ c σ)⁻¹)

theorem Twists.point {c : Γ → P G} {e : LocalGroupIso G H (cover F K)} (h : Twists c e)
    (σ : Γ) (x : P G) : σ • e.toFun (𝟙 _) x = e.toFun (𝟙 _) (c σ * σ • x * (c σ)⁻¹) := by
  change arrow F K σ ≫ e.toFun (𝟙 _) x = _
  rw [← e.naturality, Category.comp_id]
  have hh := h (𝟙 _) σ (arrow F K σ ≫ x)
  simp only [Category.id_comp] at hh
  exact hh

/-- Test centrality over a faithfully flat field extension. -/
private theorem center_of_extend (E : IntermediateField F K)
    (x : G.affinePoints (CommAlgCat.of F E))
    (h : GaloisPoint.relativeExtend F E K G x ∈ (center G).carrier (cover F K)) :
    x ∈ (center G).carrier (cover F E) := by
  intro T a g
  let r := coverMap F E K
  obtain ⟨hs,hf,_⟩ := fieldExtension_fpqc E K
  let : Surjective r.left := hs
  let : Flat r.left := hf
  let Y := Over.mk (pullback.fst a.left r.left ≫ T.hom)
  let p : Y ⟶ T := Over.homMk (pullback.fst a.left r.left) rfl
  let b : Y ⟶ cover F K := Over.homMk (pullback.snd a.left r.left) (by
    change _ = pullback.fst a.left r.left ≫ T.hom
    rw [← Over.w a, pullback.condition_assoc, Over.w r])
  have hpb : p ≫ a = b ≫ r := Over.OverMorphism.ext pullback.condition
  have : Epi p.left := Flat.epi_of_flat_of_surjective (pullback.fst a.left r.left)
  have : Epi p := Over.epi_of_epi_left p
  have hx := (h Y b (p ≫ g)).eq
  change (b ≫ r ≫ x) * (p ≫ g) = (p ≫ g) * (b ≫ r ≫ x) at hx
  apply (cancel_epi p).mp
  rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, hpb, Category.assoc]
  exact hx

variable [IsGalois F K] [IsAffineHom G.X.hom]

private theorem fixing [LocallyOfFiniteType G.X.hom] {J : Type u} [Finite J] (g : J → P G) :
    {σ : Γ | ∀ j, σ • g j = g j} ∈ 𝓝 1 := by
  obtain ⟨E,hE,h⟩ := exists_finite_fixing_rationalPoints F K (G := G)
    (fun j => (baseChangeCoeffEquiv F K G).symm (g j))
  refine (krullTopology_mem_nhds_one_iff F K _).mpr ⟨E,hE,fun σ hσ j => ?_⟩
  have hj := congrArg (baseChangeCoeffEquiv F K G) (h σ hσ j)
  rw [baseChangeCoeffEquiv_rationalConjugate, MulEquiv.apply_symm_apply] at hj
  exact hj

private theorem finite_cochain [LocallyOfFiniteType G.X.hom]
    (c : Γ → P G) (hc : IsLocallyConstant c) :
    ∃ (E : FiniteGaloisIntermediateField F K)
      (d : (E ≃ₐ[F] E) → G.affinePoints (CommAlgCat.of F E)),
      ∀ σ : Γ, GaloisPoint.relativeExtend F E K G (d (σ.restrictNormal E)) = c σ := by
  have h : IsLocallyConstant (fun x : Fin 1 → Γ => c (x 0)) :=
    hc.comp_continuous (continuous_apply 0)
  obtain ⟨U,hU⟩ := ProfiniteCohomology.exists_openNormalSubgroup_pi_of_isLocallyConstant h
  let : Finite (Set.range c) := hc.range_finite
  have hf := fixing (G := G) (K := K) (fun j : Set.range c => j.val)
  have ho : (U : Set Γ) ∈ 𝓝 1 := U.isOpen.mem_nhds U.one_mem
  obtain ⟨E,hE⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp
    (Filter.inter_mem ho hf)
  have heq (σ τ : Γ) (hστ : σ.restrictNormal E = τ.restrictNormal E) : c σ = c τ := by
    have hfix : σ⁻¹ * τ ∈ E.fixingSubgroup := by
      rw [← E.1.restrictNormalHom_ker]
      change (AlgEquiv.restrictNormalHom E) (σ⁻¹ * τ) = 1
      rw [map_mul, map_inv]
      change (σ.restrictNormal E)⁻¹ * τ.restrictNormal E = 1
      rw [hστ, inv_mul_cancel]
    exact hU (fun _ => σ) (fun _ => τ) (fun _ => (hE hfix).1)
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let y (σ : Γ) : GaloisPoint.relativeFixedSubgroup F E K G :=
    ⟨c σ, fun τ => (hE ((E.1.fixingSubgroupEquiv).symm τ).property).2 ⟨c σ, σ, rfl⟩⟩
  refine ⟨E, fun σ => GaloisPoint.relativeAlgebraicDescend F E K G (y (σ.liftNormal K)),
    fun σ => ?_⟩
  rw [GaloisPoint.relativeExtend_relativeAlgebraicDescend]
  exact heq _ _ (AlgEquiv.restrict_liftNormal _ _)

omit [IsGalois F K] [IsAffineHom G.X.hom] in
private theorem finiteType_twist [LocallyOfFiniteType G.X.hom] (e : LocalGroupIso G H (cover F K)) :
    LocallyOfFiniteType H.X.hom := by
  obtain ⟨hs,hf,hq⟩ := fieldExtension_fpqc F K
  apply MorphismProperty.of_pullback_snd_of_descendsAlong («P» := @LocallyOfFiniteType)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := H.X.hom) (g := baseMap F K) ⟨⟨hs,hf⟩,hq⟩
  have sq : IsPullback e.toBaseChangeIso.inv.hom.hom.left (baseChanged F K H).X.hom
      (baseChanged F K G).X.hom (𝟙 _) :=
    set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact e.toBaseChangeIso.inv.hom.hom.w⟩
  exact MorphismProperty.of_isPullback sq
    (inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom (baseMap F K))))

/-- Descend the action of a locally constant cochain with central defect. -/
theorem twist [LocallyOfFiniteType G.X.hom] (c : Γ → P G) (hc : IsLocallyConstant c)
    (hd : ∀ σ τ : Γ, (c (σ * τ))⁻¹ * (c σ * σ • c τ) ∈ (center G).carrier (cover F K)) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (e : LocalGroupIso G H (cover F K)),
      IsAffineHom H.X.hom ∧ LocallyOfFiniteType H.X.hom ∧ Twists c e := by
  obtain ⟨E,d,hdc⟩ := finite_cochain c hc
  have hdef (σ τ : E ≃ₐ[F] E) :
      (d (σ * τ))⁻¹ * (d σ * GaloisPoint.conjugate F E G σ (d τ)) ∈
        (center G).carrier (cover F E) := by
    apply center_of_extend (K := K)
    obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) K σ
    obtain ⟨t, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) K τ
    rw [← map_mul (AlgEquiv.restrictNormalHom E), map_mul (GaloisPoint.relativeExtend F E K G),
      map_inv (GaloisPoint.relativeExtend F E K G), map_mul (GaloisPoint.relativeExtend F E K G)]
    change (GaloisPoint.relativeExtend F E K G (d ((s*t).restrictNormal E)))⁻¹ *
      (GaloisPoint.relativeExtend F E K G (d (s.restrictNormal E)) *
       GaloisPoint.relativeExtend F E K G (GaloisPoint.conjugate F E G (s.restrictNormal E)
         (d (t.restrictNormal E)))) ∈ (center G).carrier (cover F K)
    have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    rw [GaloisPoint.relativeExtend_conjugate, hdc, hdc, hdc]
    exact hd s t
  obtain ⟨H,e,ha,he⟩ := exists_projectiveTwist d (fun σ τ T => hdef σ τ T) inferInstance
  let r := coverMap F E K
  refine ⟨H, e.refine r, ha, finiteType_twist (e.refine r), ?_⟩
  intro T a σ x
  have hc' : r ≫ d (σ.restrictNormal E) = c σ := hdc σ
  rw [LocalGroupIso.refine_toFun, LocalGroupIso.refine_toFun, Category.assoc,
    arrow_coverMap, ← Category.assoc, he, Category.assoc, hc']

omit [IsGalois F K] [IsAffineHom G.X.hom] in
private theorem chart_inv (e : LocalGroupIso G H (cover F K)) (x : P H) :
    baseChangeCoeffEquiv F K G (rationalPoints.map e.toBaseChangeIso.inv
      ((baseChangeCoeffEquiv F K H).symm x)) = (e.toFun (𝟙 _)).symm x := by
  exact congrArg (fun f : LocalGroupIso G H (cover F K) => (f.toFun (𝟙 _)).symm x)
    (LocalGroupIso.ofBaseChangeIso_toBaseChangeIso e)

end Langlands.Endoscopy.LocalDuality.BorelSerre

namespace Langlands.Endoscopy.LocalDuality
open GroupScheme GaloisPointComparison GaloisCocycle BorelSerre

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem innerFormTwist : InnerFormTwistStatement.{u} := by
  intro F K _ _ _ _ G Z _ _ z hz c hc hd
  have hdef (σ τ : K ≃ₐ[F] K) :
      (c (σ * τ))⁻¹ * (c σ * σ • c τ) ∈ (center G).carrier (cover F K) := by
    obtain ⟨x, hx⟩ := hd σ τ
    rw [← hx, affinePointsTarget_apply]
    exact hz _ x
  obtain ⟨H,e,ha,hf,he⟩ := BorelSerre.twist c hc hdef
  refine ⟨H,ha,hf,e.toBaseChangeIso.symm,fun σ h => ?_⟩
  refine (chart_inv e (σ • h)).trans (Eq.trans ?_ (congrArg
    (fun x : G.affinePoints (CommAlgCat.of F K) => c σ * σ • x * (c σ)⁻¹)
    (chart_inv e h).symm))
  apply (e.toFun (𝟙 _)).injective
  rw [MulEquiv.apply_symm_apply, ← he.point, MulEquiv.apply_symm_apply]

end Langlands.Endoscopy.LocalDuality
