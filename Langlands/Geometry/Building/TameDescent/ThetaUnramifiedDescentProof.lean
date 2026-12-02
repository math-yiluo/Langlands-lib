import Langlands.Geometry.Building.TameDescent.FiniteGroupBuilding
import Langlands.Geometry.Building.TameDescent.EquivariantRigidityProof
import Langlands.Geometry.Building.AffineFacetFiniteVertices
import Langlands.Geometry.Building.ApartmentQuotientSegment
import Langlands.Geometry.Building.IntegerValuationVertexFixedLocus
import Langlands.Geometry.Building.IntegerValuationBuildingComparison
import Langlands.Geometry.Building.KPApartmentGaloisTransport
import Langlands.Geometry.Building.MaximalUnramifiedUniformizer
import Langlands.Geometry.Building.FullValidity.DatumTransport.Base
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.ConjugacyComposition
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Compatibility of building automorphisms with unramified descent -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open DatumTransport

section UpperBuilding

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)

private theorem chartIso_map_smul {φ : rationalPoints G →* rationalPoints G}
    {c : rationalPoints G} {a : B.Apartment ≃ᵃ[ℝ] B.Apartment}
    {Φ : Equiv.Perm B.ReducedBuilding}
    (hΦ : B.apartment.IsChartIso B.apartment φ c a Φ)
    (g : rationalPoints G) (y : B.ReducedBuilding) : Φ (g • y) = φ g • Φ y := by
  obtain ⟨h, x, rfl⟩ := B.exists_smul_apartmentMap y
  rw [← mul_smul, hΦ.map_smul_apartmentMap, hΦ.map_smul_apartmentMap,
    map_mul, mul_assoc, mul_smul]

/-- The fixer of a vertex determines it. Affine interpolation in the quotient then
extends agreement of two chart isomorphisms from vertices to every closed facet. -/
private theorem chartIso_eq_of_surjective
    (hunit : ∃ t : kˣ, IntegerValuation.order v t = 1)
    {φ : rationalPoints G →* rationalPoints G} (hφ : Function.Surjective φ)
    {c d : rationalPoints G} {a b : B.Apartment ≃ᵃ[ℝ] B.Apartment}
    {Φ Ψ : Equiv.Perm B.ReducedBuilding}
    (hΦ : B.apartment.IsChartIso B.apartment φ c a Φ)
    (hΨ : B.apartment.IsChartIso B.apartment φ d b Ψ) : Φ = Ψ := by
  have hbaseΦ (x : B.Apartment) : Φ (B.apartmentMap x) = c • B.apartmentMap (a x) := by
    simpa only [one_smul, map_one, one_mul] using hΦ.map_smul_apartmentMap 1 x
  have hbaseΨ (x : B.Apartment) : Ψ (B.apartmentMap x) = d • B.apartmentMap (b x) := by
    simpa only [one_smul, map_one, one_mul] using hΨ.map_smul_apartmentMap 1 x
  have hvertex (x : B.Apartment) (hx : AffineRootSystem.IsVertex B.affineRoots x) :
      Φ (B.apartmentMap x) = Ψ (B.apartmentMap x) := by
    have hb : AffineRootSystem.IsVertex B.affineRoots (b x) := by
      change AffineRootSystem.IsVertex B.apartment.affineRoots (b x)
      rw [← hΨ.transportedRoots_eq]
      exact (AffineRootSystem.isVertex_transportedRoots_iff b B.affineRoots x).2 hx
    have hy : B.IsVertex (Ψ (B.apartmentMap x)) := ⟨d, b x, (hbaseΨ x).symm, hb⟩
    apply B.eq_of_vertex_of_fixed_by_oneStabilizer_of_commonApartments
      (B.hasCommonApartments hunit) hy
    intro g hg
    obtain ⟨h, rfl⟩ := hφ g
    have hh := (B.mem_oneStabilizer.mp hg).2
    rw [← chartIso_map_smul B hΨ] at hh
    rw [← chartIso_map_smul B hΦ, Ψ.injective hh]
  have hsegment {x y : B.Apartment}
      (hx : Φ (B.apartmentMap x) = Ψ (B.apartmentMap x))
      (hy : Φ (B.apartmentMap y) = Ψ (B.apartmentMap y))
      {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
      Φ (B.apartmentMap (AffineMap.lineMap x y t)) =
        Ψ (B.apartmentMap (AffineMap.lineMap x y t)) := by
    have hrelative (z : B.Apartment)
        (hz : Φ (B.apartmentMap z) = Ψ (B.apartmentMap z)) :
        (d⁻¹ * c) • B.apartmentMap (a z) = B.apartmentMap (b z) := by
      rw [mul_smul, ← hbaseΦ, hz, hbaseΨ, inv_smul_smul]
    rw [hbaseΦ, hbaseΨ, a.apply_lineMap, b.apply_lineMap]
    have heq := B.apartment.smul_apartmentMap_lineMap_of_two_eq
      B.isConnectedReductive B.isMaximalSplitTorus (d⁻¹ * c)
      (a x) (a y) (b x) (b y) (hrelative x hx) (hrelative y hy) ht₀ ht₁
    simpa only [mul_smul, smul_inv_smul] using
      congrArg (fun y : B.ReducedBuilding => d • y) heq
  apply Equiv.ext
  intro y
  obtain ⟨g, x, rfl⟩ := B.exists_smul_apartmentMap y
  rw [chartIso_map_smul B hΦ, chartIso_map_smul B hΨ]
  congr 1
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : Fintype (relativeRoots B.i) :=
    (B.isMaximalSplitTorus.isSplitSubtorus.1.finite_relativeRoots B.i).fintype
  let : NormedAddCommGroup (TranslationSpace B.i) := RootTranslationMetric.normedAddCommGroup B.i
  let : NormedSpace ℝ (TranslationSpace B.i) := RootTranslationMetric.normedSpace B.i
  have : FiniteDimensional ℝ (TranslationSpace B.i) := RootTranslationMetric.finiteDimensional B.i
  let coords : TranslationSpace B.i ≃ᵃ[ℝ] B.Apartment := AffineEquiv.vaddConst ℝ x
  let fixed : Set (TranslationSpace B.i) :=
    {z | Φ (B.apartmentMap (coords z)) = Ψ (B.apartmentMap (coords z))}
  have hconvex : Convex ℝ fixed := by
    rw [convex_iff_segment_subset]
    intro p hp q hq z hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := hz
    change Φ (B.apartmentMap (coords (AffineMap.lineMap p q t))) =
      Ψ (B.apartmentMap (coords (AffineMap.lineMap p q t)))
    rw [coords.apply_lineMap]
    exact hsegment hp hq ht₀ ht₁
  have hsys := (B.isAffineRootSystemWithRankZero_affineRoots hunit).transport coords.symm
  have hsub : (↑(AffineRootSystem.facetClosureVertexFinset hsys (coords.symm x)) :
      Set (TranslationSpace B.i)) ⊆ fixed := by
    intro z hz
    have hv := ((AffineRootSystem.mem_facetClosureVertexFinset hsys (coords.symm x) z).mp hz).2
    apply hvertex
    exact (AffineRootSystem.isVertex_transportedRoots_iff coords.symm B.affineRoots (coords z)).1
      (by simpa only [coords.symm_apply_apply] using hv)
  have hx : coords.symm x ∈ fixed := convexHull_min hsub hconvex (by
    rw [AffineRootSystem.convexHull_facetClosureVertexFinset hsys]
    exact AffineRootSystem.mem_facetClosure_self _ _)
  change Φ (B.apartmentMap (coords (coords.symm x))) =
    Ψ (B.apartmentMap (coords (coords.symm x))) at hx
  simpa only [coords.apply_symm_apply] using hx

/-- Transport the integer-valued data through an automorphism followed by the
inner correction that puts the split torus back in the standard chart. -/
private theorem exists_chartIso_of_torus_square (f : G ≅ G) (c : rationalPoints G)
    (s : B.S ≅ B.S)
    (hs : B.i ≫ (f ≪≫ G.innerIso c⁻¹).hom = CommGroupScheme.groupHom s.hom ≫ B.i) :
    ∃ (a : B.Apartment ≃ᵃ[ℝ] B.Apartment) (Φ : Equiv.Perm B.ReducedBuilding),
      B.apartment.IsChartIso B.apartment (rationalPoints.map f.hom) c a Φ := by
  let f' := f ≪≫ G.innerIso c⁻¹
  let Φ := B.buildingComparison B s f' hs
  refine ⟨B.apartmentComparison B s f' hs, Φ.trans (MulAction.toPerm c), ⟨?_, ?_⟩⟩
  · intro g x
    change c • B.buildingComparison B s f' hs (g • B.apartmentMap x) = _
    rw [B.buildingComparison_smul, B.buildingComparison_apartmentMap]
    rw [show f'.hom = f.hom ≫ (G.innerIso c⁻¹).hom from rfl, map_comp_apply]
    rw [rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self]
    simp only [inv_inv, mul_smul, smul_inv_smul]
  · exact B.transportedRoots_apartmentComparison B s f' hs

end UpperBuilding

section AffineRestriction

variable {V A W P : Type u} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup W] [Module ℝ W] [AddTorsor W P]

/-- Injective affine maps with equal ranges identify their parameter spaces. -/
private theorem exists_affineEquiv_of_range_eq (a b : A →ᵃ[ℝ] P)
    (ha : Function.Injective a) (hb : Function.Injective b) (hr : Set.range a = Set.range b) :
    ∃ d : A ≃ᵃ[ℝ] A, ∀ x, b (d x) = a x := by
  obtain ⟨p⟩ := (inferInstance : Nonempty A)
  obtain ⟨L, hL⟩ := b.linear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (b.linear_injective_iff.mpr hb))
  let r : P →ᵃ[ℝ] A := AffineMap.mk' (fun y => L (y -ᵥ b p) +ᵥ p) L (b p) (by simp)
  have hrb (x : A) : r (b x) = x := by
    change L (b x -ᵥ b p) +ᵥ p = x
    rw [← AffineMap.linear_apply_vsub, ← LinearMap.comp_apply, hL, LinearMap.id_apply, vsub_vadd]
  let d := r.comp a
  have hbd (x : A) : b (d x) = a x := by
    have hx : a x ∈ Set.range b := hr ▸ Set.mem_range_self x
    obtain ⟨y, hy⟩ := hx
    change b (r (a x)) = a x
    rw [← hy, hrb]
  have hbij : Function.Bijective d := by
    constructor
    · intro x y hxy
      apply ha
      rw [← hbd, ← hbd, hxy]
    · intro y
      have hy : b y ∈ Set.range a := hr.symm ▸ Set.mem_range_self y
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, hb ((hbd x).trans hx)⟩
  exact ⟨AffineEquiv.ofBijective hbij, hbd⟩

open AffineRootSystem in
/-- Root transport commutes with restriction in a commutative square of affine maps. -/
private theorem transportedRoots_restrictedRoots
    {a b : A →ᵃ[ℝ] P} {d : A ≃ᵃ[ℝ] A} {e : P ≃ᵃ[ℝ] P}
    (h : ∀ x, b (d x) = e (a x)) (R : Set (P →ᵃ[ℝ] ℝ)) :
    transportedRoots d (restrictedRoots a R) = restrictedRoots b (transportedRoots e R) := by
  have hcomp (ψ : P →ᵃ[ℝ] ℝ) :
      affineFunctionalTransport d (ψ.comp a) = (affineFunctionalTransport e ψ).comp b := by
    ext x
    change ψ (a (d.symm x)) = ψ (e.symm (b x))
    have hx := h (d.symm x)
    rw [d.apply_symm_apply] at hx
    rw [hx, e.symm_apply_apply]
  have hnonzero (ζ : A →ᵃ[ℝ] ℝ) :
      (affineFunctionalTransport d ζ).linear ≠ 0 ↔ ζ.linear ≠ 0 := by
    have hz (x : V) := affineFunctionalTransport_linear_apply d ζ x
    constructor
    · intro ht hzero
      apply ht
      ext y
      obtain ⟨x, rfl⟩ := d.linear.surjective y
      rw [hz, hzero]
      rfl
    · intro ht hzero
      apply ht
      ext x
      rw [← hz, hzero]
      rfl
  ext φ
  constructor
  · rintro ⟨_, ⟨ψ, hψ, rfl, hn⟩, rfl⟩
    exact ⟨affineFunctionalTransport e ψ, ⟨ψ, hψ, rfl⟩, (hcomp ψ).symm,
      (hnonzero _).2 hn⟩
  · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl, hn⟩
    exact ⟨ψ.comp a, ⟨ψ, hψ, rfl, (hnonzero _).1 (hcomp ψ ▸ hn)⟩, hcomp ψ⟩

end AffineRestriction

section Descent

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

local notation "K" => inertiaFixedField k
local notation "H_K" => baseChanged k K H
local notation "bc" => GroupScheme.baseChange (algebraBaseMap k K)

local instance : IsAffineHom (H_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom (baseMap k K))
  infer_instance

/-- Naturality on rational points and upper chart rigidity give commutation on the building. -/
private theorem chartIso_commutes_with_galois
    (C : MaximalUnramified.BuildingData k H_K)
    (Γ : MaximalUnramified.SemilinearApartmentData (G := H) C) (f : H ≅ H)
    {c : rationalPoints H_K} {a : C.Apartment ≃ᵃ[ℝ] C.Apartment}
    {Φ : Equiv.Perm C.ReducedBuilding}
    (hΦ : C.apartment.IsChartIso C.apartment (rationalPoints.map ((bc).mapIso f).hom) c a Φ)
    {σ : K ≃ₐ[k] K} {d : rationalPoints H_K} {b : C.Apartment ≃ᵃ[ℝ] C.Apartment}
    (hσ : C.apartment.IsChartIso C.apartment (rationalConjugate k K H σ).toMonoidHom
      d b (Γ.action σ)) (y : C.ReducedBuilding) :
    Φ (Γ.action σ y) = Γ.action σ (Φ y) := by
  let φ := rationalPoints.map ((bc).mapIso f).hom
  let τ := rationalConjugate k K H σ
  have hcomm : τ.toMonoidHom.comp φ = φ.comp τ.toMonoidHom :=
    MonoidHom.ext (rationalConjugate_map k K f.hom σ)
  have hsurj : Function.Surjective (φ.comp τ.toMonoidHom) :=
    (pointsEquiv ((bc).mapIso f)).surjective.comp τ.surjective
  have h := chartIso_eq_of_surjective C (MaximalUnramified.exists_order_eq_one k) hsurj
    (hσ.trans hΦ) (hcomm ▸ hΦ.trans hσ)
  exact DFunLike.congr_fun h y

set_option maxHeartbeats 1500000 in
/-- A descended automorphism takes a special torus to one in a translated lower chart.
Align the two upper charts through this torus, then restrict the resulting isomorphism
to the coefficient-fixed building. -/
private theorem exists_chartIso_and_restriction
    (D : KPBuildingDatum H) (f : H ≅ H)
    (C : MaximalUnramified.BuildingData k H_K)
    (Γ : MaximalUnramified.SemilinearApartmentData (G := H) C)
    (hΓ : ∀ σ : K ≃ₐ[k] K,
      ∃ (d : rationalPoints H_K) (b : C.Apartment ≃ᵃ[ℝ] C.Apartment),
        C.apartment.IsChartIso C.apartment
          (rationalConjugate k K H σ).toMonoidHom d b (Γ.action σ))
    (e : D.base.ReducedBuilding → C.ReducedBuilding) (he : Function.Injective e)
    (heq : ∀ (g : rationalPoints H) (y : D.base.ReducedBuilding),
      e (g • y) = rationalExtend k K H g • e y)
    (hfixed : Set.range e = {y | ∀ σ : K ≃ₐ[k] K, Γ.action σ y = y})
    (hUR : D.HasUnramifiedApartmentComparison C Γ e) :
    ∃ (c : rationalPoints H_K) (a : C.Apartment ≃ᵃ[ℝ] C.Apartment)
      (Φ : Equiv.Perm C.ReducedBuilding) (ψ : Equiv.Perm D.base.ReducedBuilding),
      C.apartment.IsChartIso C.apartment (rationalPoints.map ((bc).mapIso f).hom) c a Φ ∧
      (∀ (σ : K ≃ₐ[k] K) (y : C.ReducedBuilding), Φ (Γ.action σ y) = Γ.action σ (Φ y)) ∧
      ValuationBuildingData.IsEquivariantBuildingIso D.base.toValuationBuildingData
        D.base.toValuationBuildingData (rationalPoints.map f.hom) ψ ∧
      ∀ y, e (ψ y) = Φ (e y) := by
  let B := D.base.toValuationBuildingData
  let fK := (bc).mapIso f
  let φK := rationalPoints.map fK.hom
  obtain ⟨T, iT, q, hT⟩ := (hUR 1).1
  have hTi : CommGroupScheme.groupHom q ≫ iT = B.i := by
    simpa only [innerIso_one_hom, Category.comp_id] using hT.2.2.1
  obtain ⟨g, s, hs⟩ :=
    (maximalSplitTorusConjugacy k H D.base.isConnectedReductive).1 B.S B.S B.i
      (B.i ≫ f.hom) D.base.isMaximalSplitTorus (D.base.isMaximalSplitTorus.comp_iso f)
  let q' : B.S ⟶ T := Additive.ofMul s.hom ≫ q
  have hT' : D.IsSpecialTorusInChart g (iT ≫ f.hom) q' := by
    refine ⟨hT.1, hT.2.1.comp_iso f, ?_, ?_⟩
    · change (s.hom ≫ CommGroupScheme.groupHom q) ≫ (iT ≫ f.hom) = _
      rw [Category.assoc, ← Category.assoc (CommGroupScheme.groupHom q), hTi, hs]
    · change IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
        ((bc).map (iT ≫ f.hom))
      rw [Functor.map_comp]
      exact hT.2.2.2.comp_iso fK
  obtain ⟨h₁, t₁, a₁, h₁T, ha₁, h₁chart, h₁fixed, _, h₁roots⟩ := (hUR 1).2 T iT q hT
  obtain ⟨h₂, t₂, a₂, h₂T, ha₂, h₂chart, h₂fixed, _, h₂roots⟩ :=
    (hUR g).2 T (iT ≫ f.hom) q' hT'
  have h₁T' : (C.i ≫ fK.hom) ≫ ((H_K).innerIso (φK h₁)).hom =
      (torusGrpIso t₁).hom ≫ (bc).map (iT ≫ f.hom) := by
    have hconj : fK.hom ≫ ((H_K).innerIso (φK h₁)).hom =
        ((H_K).innerIso h₁).hom ≫ fK.hom := (innerIso_hom_comp fK.hom h₁).symm
    rw [Category.assoc, hconj, ← Category.assoc, h₁T]
    calc
      _ = (torusGrpIso t₁).hom ≫ ((bc).map iT ≫ (bc).map f.hom) :=
        Category.assoc (torusGrpIso t₁).hom ((bc).map iT) fK.hom
      _ = _ := congrArg (fun j => (torusGrpIso t₁).hom ≫ j) ((bc).map_comp iT f.hom).symm
  let c := (φK h₁)⁻¹ * h₂
  have hc : φK h₁ * c = h₂ := by
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have htorus :
      C.i ≫ (fK ≪≫ (H_K).innerIso c⁻¹).hom =
        CommGroupScheme.groupHom (t₁ ≪≫ t₂.symm).hom ≫ C.i := by
    change (C.i ≫ fK.hom ≫ ((H_K).innerIso c⁻¹).hom) = _
    rw [← Category.assoc, show c⁻¹ = h₂⁻¹ * φK h₁ by simp [c]]
    exact comp_innerIso_hom_of_common_target (i := C.i ≫ fK.hom) (i' := C.i)
      (j := (bc).map (iT ≫ f.hom)) (g := φK h₁) (h := h₂)
      (φ := torusGrpIso t₁) (ψ := torusGrpIso t₂) h₁T' h₂T
  obtain ⟨a, Φ, hΦ⟩ := exists_chartIso_of_torus_square C fK c (t₁ ≪≫ t₂.symm) htorus
  have htranslate (z : C.Apartment) :
      Φ (C.translatedApartmentMap h₁ z) = C.translatedApartmentMap h₂ (a z) := by
    change Φ (h₁ • C.apartmentMap z) = h₂ • C.apartmentMap (a z)
    rw [hΦ.map_smul_apartmentMap, hc]
  have hcomm (σ : K ≃ₐ[k] K) (y : C.ReducedBuilding) :
      Φ (Γ.action σ y) = Γ.action σ (Φ y) := by
    obtain ⟨d, b, hσ⟩ := hΓ σ
    exact chartIso_commutes_with_galois C Γ f hΦ hσ y
  have hRange (y : C.ReducedBuilding) : y ∈ Set.range e ↔ Φ y ∈ Set.range e := by
    rw [hfixed]
    change (∀ σ, Γ.action σ y = y) ↔ ∀ σ, Γ.action σ (Φ y) = Φ y
    constructor
    · intro hy σ
      rw [← hcomm, hy σ]
    · intro hy σ
      apply Φ.injective
      rw [hcomm, hy σ]
  let E := Equiv.ofInjective e he
  let ψ := E.trans ((Φ.subtypeEquiv hRange).trans E.symm)
  have hlift (y : D.base.ReducedBuilding) : e (ψ y) = Φ (e y) :=
    congrArg Subtype.val (E.apply_symm_apply ((Φ.subtypeEquiv hRange) (E y)))
  have hψeq (p : rationalPoints H) (y : B.ReducedBuilding) :
      ψ (p • y) = rationalPoints.map f.hom p • ψ y := by
    apply he
    rw [hlift, heq, chartIso_map_smul C hΦ, heq, hlift, rationalExtend_map]
    rfl
  have hRangeChart (z : C.Apartment) : z ∈ Set.range a₁ ↔ a z ∈ Set.range a₂ := by
    rw [h₁fixed, h₂fixed]
    change (∀ σ, Γ.action σ (C.translatedApartmentMap h₁ z) =
      C.translatedApartmentMap h₁ z) ↔
      ∀ σ, Γ.action σ (C.translatedApartmentMap h₂ (a z)) =
        C.translatedApartmentMap h₂ (a z)
    simp only [← htranslate, ← hcomm, Φ.injective.eq_iff]
  have hr : Set.range (a.toAffineMap.comp a₁) = Set.range a₂ := by
    ext z
    obtain ⟨x, rfl⟩ := a.surjective z
    change (∃ p, a (a₁ p) = a x) ↔ a x ∈ Set.range a₂
    simp only [a.injective.eq_iff]
    exact hRangeChart x
  obtain ⟨d, hd⟩ := exists_affineEquiv_of_range_eq (a.toAffineMap.comp a₁) a₂
    (a.injective.comp ha₁) ha₂ hr
  have hroots : AffineRootSystem.transportedRoots d B.apartment.affineRoots =
      B.apartment.affineRoots := by
    change AffineRootSystem.transportedRoots d D.base.affineRoots = D.base.affineRoots
    calc
      AffineRootSystem.transportedRoots d D.base.affineRoots =
          AffineRootSystem.transportedRoots d (AffineRootSystem.restrictedRoots a₁ C.affineRoots) :=
        congrArg (AffineRootSystem.transportedRoots d) h₁roots.symm
      _ = AffineRootSystem.restrictedRoots a₂ C.affineRoots := by
        rw [transportedRoots_restrictedRoots hd]
        exact congrArg (AffineRootSystem.restrictedRoots a₂) hΦ.transportedRoots_eq
      _ = D.base.affineRoots := h₂roots
  have hψchart (x : B.Apartment) :
      ψ (B.apartmentMap x) = g • B.apartmentMap (d x) := by
    apply he
    change e (ψ (B.apartmentMap x)) = e (D.base.translatedApartmentMap g (d x))
    have h₁base : e (B.apartmentMap x) = C.translatedApartmentMap h₁ (a₁ x) := by
      simpa only [ValuationBuildingData.translatedApartmentMap_one] using h₁chart x
    rw [hlift, h₁base, htranslate, h₂chart, hd]
    rfl
  refine ⟨c, a, Φ, ψ, hΦ, hcomm, ?_, hlift⟩
  have hψ : B.apartment.IsChartIso B.apartment (rationalPoints.map f.hom) g d ψ :=
    ⟨fun p x => by rw [hψeq, hψchart, mul_smul], hroots⟩
  exact ValuationBuildingData.isEquivariantBuildingIso_of_isChartIso
    (pointsEquiv f).surjective hψ

end Descent

set_option maxHeartbeats 1500000 in
/-- The action over the local field lifts to chart isomorphisms over the unramified field
that commute with the coefficient action and intertwine the fixed-locus embedding. -/
theorem thetaUnramifiedDescent : ThetaUnramifiedDescentStatement.{u} := by
  intro 𝔅 h𝔅 k _ _ _ _ H _ hH Θ _ θ ρ hρ C Γ hΓ e he heq hfixed hUR
  let θK := ((GroupScheme.baseChange (baseMap k (inertiaFixedField k))).mapAut H).comp θ
  have hlifts (t : Θ) :=
    exists_chartIso_and_restriction (𝔅.datum k H hH) (θ t).asIso C Γ hΓ e he heq hfixed hUR
  choose c a Φ ψ hchart₀ hcomm hψ hlift using hlifts
  let φ (t : Θ) := rationalPoints.map (θK t).asIso.hom
  have hchart (t : Θ) : C.apartment.IsChartIso C.apartment (φ t) (c t) (a t) (Φ t) := hchart₀ t
  have hsurj (t : Θ) : Function.Surjective (φ t) := (pointsEquiv (θK t).asIso).surjective
  have hφone : φ 1 = MonoidHom.id _ := by
    change rationalPoints.map (θK 1).asIso.hom = _
    rw [map_one]
    ext p
    simp only [Aut.one_asIso, Iso.refl_hom, rationalPoints.map_apply,
      Grp.id_hom_hom, Category.comp_id, MonoidHom.id_apply]
  have hφmul (s t : Θ) : (φ s).comp (φ t) = φ (s * t) := by
    change _ = rationalPoints.map (θK (s * t)).asIso.hom
    rw [map_mul]
    exact (map_comp_eq (θK t).asIso.hom (θK s).asIso.hom).symm
  have hunit := MaximalUnramified.exists_order_eq_one k
  let ρK : Θ →* Equiv.Perm C.ReducedBuilding :=
    { toFun := Φ
      map_one' := chartIso_eq_of_surjective C hunit (hsurj 1)
        (hchart 1) (hφone.symm ▸ KPApartmentData.IsChartIso.refl C.apartment)
      map_mul' := fun s t => chartIso_eq_of_surjective C hunit (hsurj (s * t))
        (hchart (s * t)) (hφmul s t ▸ (hchart t).trans (hchart s)) }
  refine ⟨ρK, fun t => ⟨c t, a t, hchart t⟩, hcomm, ?_⟩
  intro t y
  have hcomp (g : rationalPoints H) (z : 𝔅.building k H hH) :
      ((ψ t).trans (ρ t⁻¹)) (g • z) = g • ((ψ t).trans (ρ t⁻¹)) z := by
    rw [Equiv.trans_apply, (hψ t).2, (hρ t⁻¹).2, Equiv.trans_apply]
    have hg : rationalPoints.map (θ t⁻¹).asIso.hom
        (rationalPoints.map (θ t).asIso.hom g) = g := by
      rw [← map_comp_apply]
      change rationalPoints.map (θ t⁻¹ * θ t).asIso.hom g = g
      rw [← map_mul, inv_mul_cancel, map_one θ]
      simp only [Aut.one_asIso, Iso.refl_hom, rationalPoints.map_apply,
        Grp.id_hom_hom, Category.comp_id]
    rw [hg]
  have hid := equivariantBuildingAutomorphism 𝔅 h𝔅 k H hH _
    ⟨(hψ t).1.trans (hρ t⁻¹).1, hcomp⟩
  change ρ t⁻¹ * ψ t = 1 at hid
  have hsame : ψ t = ρ t := by
    apply mul_left_cancel (a := ρ t⁻¹)
    rw [hid, ← map_mul, inv_mul_cancel, map_one]
  change e (ρ t y) = Φ t (e y)
  rw [← hsame]
  exact hlift t y

end Langlands.Geometry.Building
