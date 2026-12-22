import Langlands.Endoscopy.TransferFactor.GlobalSL2Statement
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof

/-! # Evaluating the adelic factor for the elliptic torus of SL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj Classical TensorProduct
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Elliptic
open Langlands.Stabilization.Elliptic.SL2 Langlands.Endoscopy.EllipticSL2
open Langlands.Endoscopy.Data Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.TransferFactor.Global.Quadratic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

universe w

variable {F : Type} [Field F] [NumberField F] {d : F} [Fact (¬ IsSquare d)]

local notation "K" => AlgebraicClosure F
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

private theorem sign_of_two_points {M : Type} [AddCommGroup M] {Γ : Type} [Group Γ]
    {ρ : Representation ℤ Γ M} (κ : fixedDual ρ)
    (h : ∀ ξ : fixedDual ρ, ξ = 1 ∨ ξ = κ) (χ : Components ρ →* ℂˣ) :
    χ (component ρ κ) = if χ = 1 then 1 else -1 := by
  split
  · subst χ; rfl
  next hn =>
    have n : χ (component ρ κ) ≠ 1 := by
      intro he
      apply hn
      refine MonoidHom.ext fun c => ?_
      obtain ⟨ξ, rfl⟩ := QuotientGroup.mk'_surjective _ c
      change χ (component ρ ξ) = 1
      rcases h ξ with rfl | rfl
      · rw [map_one, map_one]
      · exact he
    have hs : κ ^ 2 = 1 := by
      rcases h κ⁻¹ with hi | hi
      · rw [inv_eq_one.mp hi, one_pow]
      · exact (sq κ).trans ((congrArg (· * κ) hi.symm).trans (inv_mul_cancel κ))
    have hc : (χ (component ρ κ) : ℂ) ^ 2 = (1 : ℂ) ^ 2 := by
      have hu : χ (component ρ κ) ^ 2 = 1 := by
        rw [← map_pow, ← map_pow, hs, map_one, map_one]
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
    exact Units.ext ((sq_eq_sq_iff_eq_or_eq_neg.mp hc).resolve_left fun h' => n (Units.ext h'))

section Dual

variable (m : TorusModel d) (τ : Extension d →ₐ[F] AlgebraicClosure F)
    {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* Gal(AlgebraicClosure F/F)) (hq : DenseRange q)

omit [NumberField F] in
private theorem degree (d : F) : Module.finrank F (Extension d) = 2 := by
  apply QuadraticAlgebra.finrank_eq_two
local notation "κ₁" => quadraticScRestriction F (Extension d) K (degree d) τ q hq m.choice (Iso.refl _)

include τ in
private theorem elliptic : IsEllipticTorus m.choice := by
  obtain ⟨σ, hσ⟩ := quadraticCoordinate_exists_negation F (Extension d) K (degree d) τ
  intro f hf
  ext x
  have he : scAction m.choice σ x = -x := by
    apply m.choice.corootMap_injective K
    rw [map_neg]
    exact (m.choice.corootMap_galois K σ x).symm.trans (hσ _)
  have hx := hf σ x
  rw [he, map_neg] at hx
  change f x = 0
  omega

private theorem sc_cases [IsIso m.choice.scToTorus]
    (ξ : fixedDual (geometricAction F m.choice.scTorus)) : ξ = 1 ∨ ξ = κ₁ := by
  let f := m.choice.scToTorus
  let g := inv m.choice.scToTorus
  let xi0 : fixedDual (geometricAction F m.choice.torus) :=
    ⟨torusDualMap F K g ξ.val, by
      intro σ x
      have hi : ξ.val.comp ((geometricAction F m.choice.scTorus) σ).toAddMonoidHom.toMultiplicative =
          ξ.val := MonoidHom.ext fun y => ξ.property σ y.toAdd
      exact DFunLike.congr_fun ((torusDualMap_action F K g σ ξ.val).symm.trans
        (congrArg (torusDualMap F K g) hi)) (ofAdd x)⟩
  have hxi0 : torusDualMap F K f xi0.val = ξ.val := by
    change torusDualMap F K f (torusDualMap F K g ξ.val) = _
    rw [torusDualMap_comp, show f ≫ g = 𝟙 _ from IsIso.hom_inv_id _, torusDualMap_id]
  rcases quadraticKappa_cases F (Extension d) K (degree d) τ xi0 with h | h
  · left
    apply Subtype.ext
    rw [← hxi0, h]
    exact map_one (torusDualMap F K f)
  · right
    apply Subtype.ext
    rw [← hxi0, h, quadraticScRestriction_val, quadraticMatchedTorus_sT]
    exact congrArg (scRestriction F K m.choice)
      (torusDualMap_id F K (T := m.choice.torus)
        (quadraticKappa F (Extension d) K (degree d) τ).val).symm

end Dual

section Geometry

variable (m : TorusModel d) (z : Torus d)

omit [NumberField F] in
private theorem exists_point (hz : z.val.val.im ≠ 0) :
    ∃ t, (maximal m).point t = extendSection F (group F) F (m.point z) := by
  have h := ((group F).mem_pointCentralizer (m.point z)
    (extendSection F (group F) F (m.point z))).2 rfl
  rw [← (m.centralizer z hz).2, SubgroupFunctor.mem_range] at h
  exact h

private theorem extend_rational (x : SectionPoints F (group F)) :
    diagonal F (group F) (extendSection F (group F) F x) =
      extendSection F (group F) (Adeles F) x := by
  change _ ≫ toUnit _ ≫ x = toUnit _ ≫ x
  rw [comp_toUnit_assoc]

omit [NumberField F] in
private theorem rational_sections :
    Function.Surjective (extendSection F (group F) F) := by
  let X := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F F))
  let e : X ≅ 𝟙_ (Over (Spec (CommRingCat.of F))) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ 𝟙 _ = Spec.map (𝟙 (CommRingCat.of F))
      simp)
  intro x
  refine ⟨e.inv ≫ x, ?_⟩
  change toUnit X ≫ e.inv ≫ x = x
  rw [show toUnit X = e.hom from Subsingleton.elim _ _, e.hom_inv_id_assoc]

private theorem meets_iff (δ : AdelicGroupPoints F (group F)) :
    (m.datum z).MeetsByDerived δ ↔ MeetsRational δ := by
  change (∃ (h : AdelicGroupPoints F (group F)) (x : SectionPoints F (group F)),
    (h ≫ 𝟙 _) * δ * (h ≫ 𝟙 _)⁻¹ = extendSection F (group F) (Adeles F) x) ↔ _
  simp only [Category.comp_id]
  constructor
  · rintro ⟨h, x, he⟩
    exact ⟨h, extendSection F (group F) F x, he.trans (extend_rational x).symm⟩
  · rintro ⟨h, x, he⟩
    obtain ⟨y, rfl⟩ := rational_sections x
    exact ⟨h, y, he.trans (extend_rational y)⟩

omit [NumberField F] in
private theorem one_discrepancy (σ : Gal(AlgebraicClosure F/F)) :
    (m.datum z).IsDiscrepancy σ 1 := by
  intro x
  dsimp only
  rw [map_one, one_mul, inv_one, mul_one]
  rfl

private theorem regular (r : RealizationStatement) (τ : Extension d →ₐ[F] AlgebraicClosure F)
    (hz : z.val.val.im ≠ 0) : (m.datum z).IsRegularElliptic :=
  ⟨(r F).1, (r F).1.isConnectedReductive, (r F).2.1, m.cover.isDerivedSubgroup,
    (r F).2.1, m.centralizer z hz, elliptic m τ, fun σ => ⟨1, one_discrepancy m z σ⟩⟩

omit [NumberField F] in
private theorem sc_inclusion :
    m.choice.scInclusion = CommGroupScheme.groupHom m.choice.scToTorus ≫ m.inclusion := by
  have h := subgroupIntersection_condition (𝟙 (group F) ≫ 𝟙 (group F)) m.inclusion
  exact (show m.choice.scInclusion = m.choice.scInclusion ≫ (𝟙 _ ≫ 𝟙 _) by
    rw [Category.id_comp, Category.comp_id]).trans h

omit [NumberField F] in
private theorem discrepancy_lift (hz : z.val.val.im ≠ 0)
    (σ : Gal(AlgebraicClosure F/F)) (h : Lie.AffinePoints (group F) K)
    (hh : (m.datum z).IsDiscrepancy σ h) :
    ∃ x : Lie.AffinePoints m.choice.scTorus.toGrp K,
      x ≫ m.choice.scInclusion.hom.hom = h := by
  let y := extendSection F (group F) K (m.point z)
  have hy := hh y
  change Lie.affineMap (group F) σ.toAlgHom y =
    (h ≫ 𝟙 _) * Lie.affineMap (group F) σ.toAlgHom y * (h ≫ 𝟙 _)⁻¹ at hy
  have ey : Lie.affineMap (group F) σ.toAlgHom y = y := by
    unfold y
    change _ ≫ toUnit _ ≫ m.point z = toUnit _ ≫ m.point z
    rw [comp_toUnit_assoc]
  rw [ey, Category.comp_id] at hy
  have hc := ((group F).mem_pointCentralizer (m.point z) h).2
    (mul_inv_eq_iff_eq_mul.mp hy.symm)
  rw [← (m.centralizer z hz).2] at hc
  apply (SubgroupFunctor.mem_range (f := m.choice.scInclusion)).mp
  rw [AlgebraicFundamentalGroup.Choice.scInclusion, range_subgroupIntersectionFst_eq_comap]
  change h ≫ (𝟙 _ ≫ 𝟙 _) ∈ (SubgroupFunctor.range m.inclusion).carrier _
  rwa [Category.id_comp, Category.comp_id]

private theorem derived_eq (g : OverAdeles F (group F)) :
    (m.datum z).derivedImage g = g := by
  change g ≫ 𝟙 _ = g
  rw [Category.comp_id]

private theorem transport_eq (x : OverAdeles F m.choice.scTorus.toGrp) :
    (m.datum z).transport x =
      GroupScheme.affinePointsTarget m.choice.scTorus.toGrp m.choice.scInclusion
        (CommAlgCat.of F B) x := by
  rw [sc_inclusion]
  rfl

private theorem transport_lift (x : Lie.AffinePoints m.choice.scTorus.toGrp K) :
    (m.datum z).transport (geometricDiagonal F m.choice.scTorus.toGrp x) =
      geometricDiagonal F (group F) (x ≫ m.choice.scInclusion.hom.hom) := by
  rw [transport_eq]
  simp only [geometricDiagonal, GroupScheme.affinePointsTarget_apply, Lie.affineMap_apply,
    Category.assoc]

variable (hG : IsQuasiSplit (group F))
  (t : Lie.AffinePoints (maximal m).T.toGrp F)
  (ht : (maximal m).point t = extendSection F (group F) F (m.point z))
  (δ : AdelicGroupPoints F (group F))

private theorem cover_eq (g : OverAdeles F (group F)) :
    (twist hG m).coverMap g = g := by
  change g ≫ (𝟙 (group F) ≫ 𝟙 _).hom.hom = g
  rw [Category.id_comp]
  exact Category.comp_id _

include ht in
private theorem conjugates_iff (g : OverAdeles F (group F)) :
    ConjugatesTo (twist hG m) (maximal m) t δ g ↔
      (m.datum z).derivedImage g * TensorGaloisPoint.extend F K (Adeles F) (group F) δ *
        ((m.datum z).derivedImage g)⁻¹ = geometricDiagonal F (group F) (m.datum z).geometricPoint := by
  have ext : GaloisPoint.extend F K (group F) ((maximal m).point t) =
      (m.datum z).geometricPoint := by
    rw [ht]
    change _ ≫ toUnit _ ≫ m.point z = toUnit _ ≫ m.point z
    rw [comp_toUnit_assoc]
  rw [ConjugatesTo, cover_eq, derived_eq, ext]
  rfl

include ht in
private theorem reference_image :
    IsAdelicImageAt (twist hG m) (maximal m) t
      (extendSection F (group F) (Adeles F) (m.point z)) := by
  refine ⟨1, (conjugates_iff m z hG t ht _ 1).2 ?_⟩
  rw [map_one, one_mul, inv_one, mul_one]
  change _ ≫ toUnit _ ≫ m.point z = _ ≫ toUnit _ ≫ m.point z
  simp only [comp_toUnit_assoc]

include ht in
private theorem same_class (hi : IsAdelicImageAt (twist hG m) (maximal m) t δ) :
    fromAdeles F (group F) (ConjClasses.mk δ) = fromClosure F (group F) (m.datum z).geometricClass := by
  obtain ⟨g, hg⟩ := hi
  let f := (Algebra.TensorProduct.comm F K (Adeles F)).toAlgHom
  have he := congrArg (Lie.affineMap (group F) f) ((conjugates_iff m z hG t ht δ g).mp hg)
  have h₁ : f.comp (Algebra.TensorProduct.includeRight : Adeles F →ₐ[F] B) =
      (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F) := by
    ext x; rfl
  have h₂ : f.comp (Algebra.TensorProduct.includeLeft : K →ₐ[F] B) =
      (Algebra.TensorProduct.includeRight : K →ₐ[F] GeometricAdeles F) := by
    ext x; rfl
  rw [map_mul, map_mul, map_inv, TensorGaloisPoint.extend, geometricDiagonal,
    ← Lie.affineMap_comp, ← Lie.affineMap_comp, h₁, h₂] at he
  change ConjClasses.mk (Lie.affineMap (group F)
    (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F) δ) =
    ConjClasses.mk (Lie.affineMap (group F)
      (Algebra.TensorProduct.includeRight : K →ₐ[F] GeometricAdeles F) (m.datum z).geometricPoint)
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨_, he⟩)

include ht in
private theorem mu_iff_first (hz : z.val.val.im ≠ 0)
    (y : TorusAdeleH1 F m.choice.scTorus) :
    HasMuT (twist hG m) (maximal m) t δ y ↔ (m.datum z).HasFirstClass δ y := by
  constructor
  · rintro ⟨g, c, hc, hg, hy, hv⟩
    refine ⟨g, c, hc, (conjugates_iff m z hG t ht δ g).1 hg, hy, fun σ => ?_⟩
    obtain ⟨x, hx, hq⟩ := hv σ
    refine ⟨1, x, one_discrepancy m z σ, ?_, hq⟩
    rw [transport_eq, derived_eq, map_one, mul_one]
    rw [LiftedTwist.cochain, show (twist hG m).u σ = 1 from rfl, map_one, mul_one] at hx
    exact hx
  · rintro ⟨g, c, hc, hg, hy, hv⟩
    refine ⟨g, c, hc, (conjugates_iff m z hG t ht δ g).2 hg, hy, fun σ => ?_⟩
    obtain ⟨h, x, hh, hx, hq⟩ := hv σ
    obtain ⟨u, hu⟩ := discrepancy_lift m z hz σ h hh
    change OverAdeles F m.choice.scTorus.toGrp at x
    let D := geometricDiagonal F m.choice.scTorus.toGrp
    refine ⟨x * (D u)⁻¹, ?_, ?_⟩
    · refine (transport_eq m z (x * (D u)⁻¹)).symm.trans ?_
      rw [map_mul, map_inv, hx, derived_eq]
      have hd : (m.datum z).transport (D u) = geometricDiagonal F (group F) h := by
        exact (transport_lift m z u).trans (congrArg (geometricDiagonal F (group F)) hu)
      rw [hd, LiftedTwist.cochain, show (twist hG m).u σ = 1 from rfl, map_one, mul_one]
      exact mul_inv_cancel_right _ _
    · have hD : QuotientGroup.mk' D.range (D u) = 1 := QuotientGroup.eq_one_iff _ |>.2 ⟨u, rfl⟩
      change QuotientGroup.mk' D.range (x * (D u)⁻¹) = _
      rw [map_mul, map_inv, hD, inv_one, mul_one]
      exact hq

end Geometry

section Evaluation

variable (r : RealizationStatement) (ho : FirstObstructionStatement)
    (hTN : GlobalTorusTateNakayamaStatement)
    (τ : Extension d →ₐ[F] AlgebraicClosure F)
    {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* Gal(AlgebraicClosure F/F)) (hq : DenseRange q)
    (m : TorusModel d) (z : Torus d) (hz : z.val.val.im ≠ 0)
    (t : Lie.AffinePoints (maximal m).T.toGrp F)
    (ht : (maximal m).point t = extendSection F (group F) F (m.point z))
    (δ : AdelicGroupPoints F (group F))

local notation "p₁" => twist (And.left (r F)) m
local notation "s₁" => endoscopicPoint m τ q hq

include ho τ hz ht in
private theorem invariant (hi : IsAdelicImageAt p₁ (maximal m) t δ) :
    (∃! y, HasMuT p₁ (maximal m) t δ y) ∧
      (HasMuT p₁ (maximal m) t δ 1 ↔ MeetsRational δ) := by
  have e := mu_iff_first m z (r F).1 t ht δ hz
  obtain ⟨⟨y, hy, hu⟩, h⟩ := ho (m.datum z) (regular m z r τ hz) δ
    (same_class m z (r F).1 t ht δ hi)
  exact ⟨⟨y, (e y).2 hy, fun a ha => hu a ((e a).1 ha)⟩,
    (e 1).trans (h.trans (meets_iff m z δ))⟩

include hTN in
private theorem pairing (hu : ∃! y, HasMuT p₁ (maximal m) t δ y)
    (h1 : HasMuT p₁ (maximal m) t δ 1 ↔ MeetsRational δ) (v : ℂˣ) :
    HasDValueAt p₁ (maximal m) t δ s₁ v ↔ v = if MeetsRational δ then 1 else -1 := by
  let _ := ((r F).2.2 d).2 m
  let κ := quadraticScRestriction F (Extension d) K (degree d) τ q hq m.choice (Iso.refl _)
  have hκ : κ.val = scRestriction F K m.choice s₁ := rfl
  obtain ⟨y, hy, uniq⟩ := hu
  obtain ⟨e, he, -⟩ := (hTN F m.choice.scTorus m.choice.scPreimage_isTorus).2
  have htriv : e y = 1 ↔ MeetsRational δ := by
    rw [map_eq_one_iff e e.injective, ← h1]
    exact ⟨fun h => h ▸ hy, fun h => (uniq 1 h).symm⟩
  have hsign := sign_of_two_points κ (sc_cases m τ q hq) (e y)
  rw [if_congr htriv rfl rfl] at hsign
  constructor
  · rintro ⟨y', κ', hy', hk', hv⟩
    obtain rfl := uniq y' hy'
    obtain rfl : κ' = κ := Subtype.ext (hk'.trans hκ.symm)
    exact ((he _ _ _).2 hv).symm.trans hsign
  · intro hv
    exact ⟨y, κ, hy, hκ, (he _ _ _).1 (hsign.trans hv.symm)⟩

private theorem dAt_sign (h : ∀ v, HasDValueAt p₁ (maximal m) t δ s₁ v ↔
    v = if MeetsRational δ then 1 else -1) :
    dAt p₁ (maximal m) t δ s₁ = if MeetsRational δ then 1 else -1 := by
  have hu : ∃! v, HasDValueAt p₁ (maximal m) t δ s₁ v :=
    ⟨_, (h _).2 rfl, fun v hv => (h v).1 hv⟩
  rw [dAt_eq _ _ _ _ _ hu ((h _).2 rfl)]
  split <;> rfl

include ho hTN hz ht in
private theorem reference_value :
    dAt p₁ (maximal m) t (diagonal F (group F) (extendSection F (group F) F (m.point z))) s₁ = 1 := by
  let x := extendSection F (group F) F (m.point z)
  have hm : MeetsRational (diagonal F (group F) x) :=
    ⟨1, x, by rw [one_mul, inv_one, mul_one]⟩
  have hi : IsAdelicImageAt p₁ (maximal m) t (diagonal F (group F) x) := by
    unfold x
    rw [extend_rational]
    exact reference_image m z (r F).1 t ht
  obtain ⟨hu, h1⟩ := invariant r ho τ m z hz t ht _ hi
  exact (dAt_sign r τ q hq m t _ (pairing r hTN τ q hq m t _ hu h1)).trans (ite_eq_left hm)

end Evaluation

/-- The quadratic endoscopic point detects exactly the failure of rational conjugacy. -/
theorem sign : SignStatement.{w} := by
  intro r ho hTN F _ _ d _ τ W _ _ _ q hq
  refine ⟨((r F).2.2 d).1, fun m z hz => ?_⟩
  refine ⟨exists_point m z hz, fun t ht => ⟨reference_image m z (r F).1 t ht, ?_⟩⟩
  intro δ hi
  obtain ⟨hu, h1⟩ := invariant r ho τ m z hz t ht δ hi
  have hs := pairing r hTN τ q hq m t δ hu h1
  refine ⟨hu, h1, hs, fun m₀ z₀ hz₀ t₀ ht₀ => ?_⟩
  have href := reference_value r ho hTN τ q hq m₀ z₀ hz₀ t₀ ht₀
  refine (congrArg₂ (fun a b : ℂ => a / b) href (dAt_sign r τ q hq m t δ hs)).trans ?_
  split <;> simp

end Langlands.Endoscopy.TransferFactor.Global.Quadratic
