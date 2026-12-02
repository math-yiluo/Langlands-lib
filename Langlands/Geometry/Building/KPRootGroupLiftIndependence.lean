import Langlands.Geometry.Building.KPCentralizerApartmentLiftComparison
import Langlands.Geometry.Building.UnramifiedTorusUnitFixedApartmentProof
import Langlands.Geometry.Building.TorusUnitApartmentFixation
import Langlands.Geometry.Building.KPUnramifiedComparisonRootHelpers
import Langlands.Geometry.Building.TorusRestrictedRootFixer
import Langlands.Geometry.Building.UnramifiedRootTranslationPositivity
import Langlands.Geometry.Building.UnramifiedZeroJumpFieldComparisonProof
import Langlands.Geometry.Building.RootValueTorusDouble
import Langlands.Geometry.Building.RootFacetFieldRestriction
import Langlands.Geometry.Building.OmegaCompatibleApartmentUniquenessProof
import Langlands.Geometry.Building.RootCharacterValuationKernel
import Langlands.Geometry.Building.RootFixerExchange
import Langlands.Geometry.Building.ChamberIwahoriProof

/-! # Root groups at points of `A(S)` do not depend on the special-torus lift

Let `P` be building data of a group `G` over a nonarchimedean local field `F` with maximal
unramified extension `K`, and let `L`, `L'` be apartment lifts of `P` to `K` attached to special
tori. The apartment of `P` is an affine space under `V(S)` modulo the common kernel of the
relative roots; for `v ∈ V(S)`, `v + z` denotes translation by the class of `v`. For a relative
root `a`, a point `z` of the apartment of `P` and `v ∈ V(S)` with `a(v) = 0`, the main result
`rootGroupPoints_inf_oneStabilizer_eq_of_eval_eq_zero` shows that the root group of `a_K` meets `G(K)^1 ∩ G(K)_{L.e z}` and `G(K)^1 ∩ G(K)_{L'.e (v + z)}` in the
same subgroup (compare Kaletha–Prasad, Lemma 9.4.2 and Lemma 9.4.6(1)).

The proof combines:

* `exists_isSameBuildingPoint`: `L.e z` and `L'.e y'` present the same point of the building
  of `G_K` for some `y'` (Kaletha–Prasad, Proposition 9.3.13, through
  `unramifiedTorusUnitFixedApartment`);
* `restrictedDepthZero_le_of_filtration_le`: within one lift, inclusions of the filtrations
  `U_{a,·,0}` and `U_{2a,·,0}` over `F` give the inclusion of the depth-zero subgroups of `a_K`
  over `K`, through the zero-jump comparison `unramifiedZeroJumpFieldComparison`
  (Kaletha–Prasad, Proposition 9.4.28).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private instance rootGroupLiftAffineHom {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]

/-- Two apartment presentations of the same building point have the same fixer. -/
theorem IsSameBuildingPoint.fixer_eq {B B' : BuildingData F H} {x : B.Apartment}
    {x' : B'.Apartment} (h : B.IsSameBuildingPoint B' x x') :
    B.fixer (B.apartmentMap x) = B'.fixer (B'.apartmentMap x') := by
  obtain ⟨g, e, he, hx⟩ := h
  have hmap := B.map_fixer_buildingComparison B' e (H.innerIso g) he (B.apartmentMap x)
  rw [hx, rationalPoints_map_innerIso] at hmap
  apply Subgroup.map_injective (f := (MulAut.conj g).toMonoidHom)
    (MulAut.conj g).injective
  rw [hmap]
  ext k
  simp only [Subgroup.mem_map, IntegerValuationBuildingData.mem_fixer]
  constructor
  · intro hk
    refine ⟨g⁻¹ * k * g, ?_, by simp [mul_assoc]⟩
    rw [mul_smul, mul_smul, hk, inv_smul_smul]
  · rintro ⟨k', hk', rfl⟩
    change (g * k' * g⁻¹) • g • B'.apartmentMap x' = g • B'.apartmentMap x'
    rw [mul_smul, mul_smul, inv_smul_smul, hk']

/-- Two apartment presentations of the same building point have the same one-stabilizer. -/
theorem IsSameBuildingPoint.oneStabilizer_eq {B B' : BuildingData F H} {x : B.Apartment}
    {x' : B'.Apartment} (h : B.IsSameBuildingPoint B' x x') :
    B.oneStabilizer (B.apartmentMap x) = B'.oneStabilizer (B'.apartmentMap x') := by
  change characterValuationKernel _ _ ⊓ B.fixer (B.apartmentMap x) =
    characterValuationKernel _ _ ⊓ B'.fixer (B'.apartmentMap x')
  rw [h.fixer_eq]

end MaximalUnramified.BuildingData

section JumpTransfer

variable {k : Type u} [Field k]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} [IsAffineHom G.X.hom] [Mono i.hom.hom.left]
  {φ : RootFunctionFamily T G} [Smooth G.X.hom]

/-- A point of the restricted root group whose restricted value is positive lies in the
restricted depth subgroup at some positive depth. -/
theorem exists_pos_mem_torusRestrictedRootDepthSubgroup
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs i) (hφ : IsRootDatumValuation i φ)
    (f : S ⟶ T) (α : characterLattice S)
    (hα : α ∈ relativeRoots (CommGroupScheme.groupHom f ≫ i))
    (g : rationalPoints G) (hg : g ∈ rootGroupPoints (CommGroupScheme.groupHom f ≫ i) α)
    (hpos : ((0 : ℝ) : WithTop ℝ) < torusRestrictedRootFunctionFamily hS hT hE hφ f α g) :
    ∃ s : ℝ, 0 < s ∧ g ∈ torusRestrictedRootDepthSubgroup hφ f α s := by
  by_cases htop : torusRestrictedRootFunctionFamily hS hT hE hφ f α g = ⊤
  · refine ⟨1, one_pos, ?_⟩
    rw [← le_torusRestrictedRootFunctionFamily_iff hS hT hE hφ f α hα g hg, htop]
    exact le_top
  · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hc] at hpos
    refine ⟨c, WithTop.coe_lt_coe.mp hpos, ?_⟩
    rw [← le_torusRestrictedRootFunctionFamily_iff hS hT hE hφ f α hα g hg, ← hc]

/-- If a point `g` of the restricted root group has restricted value exactly `0` (it lies in
the depth subgroup at `0` and at no positive depth), then `α` or `2α` has a filtration jump at
`0` for the restricted family. -/
theorem isRootFiltrationJump_torusRestricted_of_value_zero
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs i) (hφ : IsRootDatumValuation i φ)
    (f : S ⟶ T) (α : characterLattice S)
    (hα : α ∈ relativeRoots (CommGroupScheme.groupHom f ≫ i))
    (h4 : (4 : ℕ) • α ∉ relativeRoots (CommGroupScheme.groupHom f ≫ i))
    (g : rationalPoints G) (hg : g ∈ torusRestrictedRootDepthSubgroup hφ f α 0)
    (hgs : ∀ s : ℝ, 0 < s → g ∉ torusRestrictedRootDepthSubgroup hφ f α s) :
    IsRootFiltrationJump (CommGroupScheme.groupHom f ≫ i)
        (torusRestrictedRootFunctionFamily hS hT hE hφ f) α 0 ∨
      ((2 : ℕ) • α ∈ relativeRoots (CommGroupScheme.groupHom f ≫ i) ∧
        IsRootFiltrationJump (CommGroupScheme.groupHom f ≫ i)
          (torusRestrictedRootFunctionFamily hS hT hE hφ f) ((2 : ℕ) • α) 0) := by
  by_contra hcon
  rw [not_or, not_and_or] at hcon
  obtain ⟨hj1, hj2⟩ := hcon
  unfold IsRootFiltrationJump at hj1
  rw [not_not] at hj1
  have hgF : g ∈ rootFiltration (CommGroupScheme.groupHom f ≫ i)
      (torusRestrictedRootFunctionFamily hS hT hE hφ f) α 0 := by
    rw [rootFiltration_torusRestrictedRootFunctionFamily hS hT hE hφ f α hα 0]
    exact hg
  obtain ⟨h, ⟨hhU, hhpos⟩, k, hk, hhk0⟩ := hj1 hgF
  have hhk : h * k = g := hhk0
  obtain ⟨s₁, hs₁, hh⟩ :=
    exists_pos_mem_torusRestrictedRootDepthSubgroup hS hT hE hφ f α hα h hhU hhpos
  have hh0 : h ∈ torusRestrictedRootDepthSubgroup hφ f α 0 :=
    torusRestrictedRootDepthSubgroup_antitone hφ f α hs₁.le hh
  have hk0 : k ∈ torusRestrictedRootDepthSubgroup hφ f α 0 := by
    have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hh0) hg
    rwa [← hhk, inv_mul_cancel_left] at this
  obtain ⟨s₂, hs₂, hks⟩ :
      ∃ s₂ : ℝ, 0 < s₂ ∧ k ∈ torusRestrictedRootDepthSubgroup hφ f α s₂ := by
    by_cases h2α : (2 : ℕ) • α ∈ relativeRoots (CommGroupScheme.groupHom f ≫ i)
    · have hkU : k ∈ rootGroupPoints (CommGroupScheme.groupHom f ≫ i) ((2 : ℕ) • α) := by
        simpa only [doubleRootGroupPoints, ite_eq_left h2α, SetLike.mem_coe] using hk
      have hk2 : k ∈ torusRestrictedRootDepthSubgroup hφ f ((2 : ℕ) • α) (2 * 0) := by
        rw [torusRestrictedRootDepthSubgroup_double_eq hS hT hE hφ f α hα.1 0]
        exact ⟨hk0, hkU⟩
      have hj2' := hj2
      rw [or_iff_right (not_not.mpr h2α)] at hj2'
      unfold IsRootFiltrationJump at hj2'
      rw [not_not] at hj2'
      have hkF : k ∈ rootFiltration (CommGroupScheme.groupHom f ≫ i)
          (torusRestrictedRootFunctionFamily hS hT hE hφ f) ((2 : ℕ) • α) 0 := by
        rw [rootFiltration_torusRestrictedRootFunctionFamily hS hT hE hφ f _ h2α 0]
        rw [mul_zero] at hk2
        exact hk2
      obtain ⟨k₁, ⟨hk₁U, hk₁pos⟩, k₂, hk₂, hk120⟩ := hj2' hkF
      have hk12 : k₁ * k₂ = k := hk120
      have h4' : (2 : ℕ) • ((2 : ℕ) • α) ∉ relativeRoots (CommGroupScheme.groupHom f ≫ i) := by
        rw [smul_smul]
        exact h4
      have hk₂1 : k₂ = 1 := by
        simpa only [doubleRootGroupPoints, ite_eq_right h4', SetLike.mem_coe, Subgroup.mem_bot] using hk₂
      rw [hk₂1, mul_one] at hk12
      subst hk12
      obtain ⟨s, hs, hk₁s⟩ :=
        exists_pos_mem_torusRestrictedRootDepthSubgroup hS hT hE hφ f _ h2α k₁ hk₁U hk₁pos
      refine ⟨s / 2, half_pos hs, ?_⟩
      rw [show s = 2 * (s / 2) by ring,
        torusRestrictedRootDepthSubgroup_double_eq hS hT hE hφ f α hα.1] at hk₁s
      exact hk₁s.1
    · have hk1 : k = 1 := by
        simpa only [doubleRootGroupPoints, ite_eq_right h2α, SetLike.mem_coe, Subgroup.mem_bot] using hk
      exact ⟨1, one_pos, hk1 ▸ Subgroup.one_mem _⟩
  apply hgs (min s₁ s₂) (lt_min hs₁ hs₂)
  rw [← hhk]
  exact Subgroup.mul_mem _
    (torusRestrictedRootDepthSubgroup_antitone hφ f α (min_le_left _ _) hh)
    (torusRestrictedRootDepthSubgroup_antitone hφ f α (min_le_right _ _) hks)

end JumpTransfer

/-- A filtration jump at `0` is witnessed by a point of the filtration at `0` whose value is
not positive. -/
theorem exists_mem_rootFiltration_not_pos_of_isRootFiltrationJump {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {i : S.toGrp ⟶ G} {φ : RootFunctionFamily S G} {a : characterLattice S}
    (h : IsRootFiltrationJump i φ a 0) :
    ∃ g ∈ rootFiltration i φ a 0, ¬ ((0 : ℝ) : WithTop ℝ) < φ a g := by
  by_contra hcon
  push Not at hcon
  apply h
  intro g hg
  exact ⟨g, ⟨hg.1, hcon g hg⟩, 1, (doubleRootGroupPoints i a).one_mem, mul_one g⟩

namespace KPApartmentData

section JumpExclusion

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
  [Mono i.hom.hom.left] [IsAffineHom G.X.hom] {ω : kˣ → ℝ} {D : KPApartmentData i ω}

/-- Let `x₂ = x₁ + v` and `x' = x₁ + v'` with `b(v) = -r` and `b(v') = -c`, where
`0 ≤ c < r`. If `U_{b,x₁,0} ⊆ U_{b,x₂,0}`, then `b` has no filtration jump at value `0` at the
point `x'`: a point of `U_{b,x',0} = U_{b,x₁,c}` would lie in `U_{b,x₁,r} = U_{b,x',r-c}`. -/
theorem not_isRootFiltrationJump_of_filtration_le (x₁ : D.Apartment) (b : characterLattice S)
    (v v' : V S) (r c : ℝ) (hv : eval S b v = -r) (hv' : eval S b v' = -c)
    (hc : 0 ≤ c) (hcr : c < r)
    (hle : D.filtration x₁ b 0 ≤
      D.filtration ((Submodule.Quotient.mk v : TranslationSpace i) +ᵥ x₁) b 0) :
    ¬ IsRootFiltrationJump i
      ((Submodule.Quotient.mk v' : TranslationSpace i) +ᵥ x₁).val b 0 := by
  intro hjump
  obtain ⟨g, hg, hgpos⟩ := exists_mem_rootFiltration_not_pos_of_isRootFiltrationJump hjump
  have hg' : g ∈ D.filtration ((Submodule.Quotient.mk v' : TranslationSpace i) +ᵥ x₁) b 0 :=
    hg
  rw [filtration_mk_vadd, hv', zero_sub, neg_neg] at hg'
  have hg2 := hle (D.filtration_antitone x₁ b hc hg')
  rw [filtration_mk_vadd, hv, zero_sub, neg_neg] at hg2
  have hg3 : g ∈ D.filtration ((Submodule.Quotient.mk v' : TranslationSpace i) +ᵥ x₁) b
      (r - c) := by
    rw [filtration_mk_vadd, hv', sub_neg_eq_add, sub_add_cancel]
    exact hg2
  exact hgpos (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (sub_pos.mpr hcr))
    (KPApartmentData.mem_filtration.mp hg3).2)

end JumpExclusion

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (i : T.toGrp ⟶ G) (j : T'.toGrp ⟶ G)
  [Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map i).hom.hom.left]
  [Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map j).hom.hom.left]
  {ω : Kˣ → ℝ}
  (e : (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T ≅
    (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T')
  (g : rationalPoints (baseChanged k K G))
  (h : (GroupScheme.baseChange (algebraBaseMap k K)).map i ≫
      (GroupScheme.innerIso (baseChanged k K G) g).hom =
    CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange (algebraBaseMap k K)).map j)
  (D : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map i) ω)
  (D' : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T')
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j) ω)

/-- Let `D'` be the transport of `D` along conjugation by `g`. If a point `p` of the reduced
building of `D` is fixed by the image of the common kernel of the character valuations of
`A(K)` under `iA : A → G` (for a split torus `A`, its maximal bounded subgroup `A(K)_b`), then
so is `g⁻¹` times the transport of `p`. -/
theorem isFixedByScalarTorusUnits_inv_smul_transport
    {A : GroupScheme (Spec (CommRingCat.of k))} (iA : A ⟶ G)
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (hDE : D.transport e (GroupScheme.innerIso (baseChanged k K G) g) h = D')
    (p : D.ReducedBuilding) (hp : IsFixedByScalarTorusUnits k K v iA p) :
    IsFixedByScalarTorusUnits k K v iA
      (g⁻¹ • Equiv.cast (congrArg (fun B : KPApartmentData
            (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T')
            ((GroupScheme.baseChange (algebraBaseMap k K)).map j) ω => B.ReducedBuilding) hDE)
          (D.reducedBuildingTransportEquiv e (GroupScheme.innerIso (baseChanged k K G) g) h
            p)) := by
  subst hDE
  intro s hs
  simp only [Equiv.cast_apply, cast_eq]
  have h1 := D.reducedBuildingTransportEquiv_smul e
    (GroupScheme.innerIso (baseChanged k K G) g) h
    (rationalPoints.map ((GroupScheme.baseChange (baseMap k K)).map iA) s) p
  rw [hp s hs, rationalPoints_map_innerIso] at h1
  set u := rationalPoints.map ((GroupScheme.baseChange (baseMap k K)).map iA) s
  set q := D.reducedBuildingTransportEquiv e (GroupScheme.innerIso (baseChanged k K G) g) h p
  change q = (g * u * g⁻¹) • q at h1
  change u • g⁻¹ • q = g⁻¹ • q
  conv_rhs => rw [h1]
  rw [smul_smul, smul_smul, show g⁻¹ * (g * u * g⁻¹) = u * g⁻¹ by group]

end KPApartmentData

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)


/-- The apartment class of a lift is `Gal(K/F)`-stable: it contains the fixed points
`L.e y`. -/
theorem galoisStable (y : P.Apartment) :
    KPApartmentData.GaloisStable F (UnramifiedClosure F) t.iT L.apartment :=
  (KPApartmentData.galoisStable_iff_equipollent F (UnramifiedClosure F) t.iT L.apartment (L.e y)).2 fun σ => by
    rw [L.fixed y σ]
    exact Equipollent.refl _

/-- Field restriction is injective on the `Gal(K/F)`-fixed points of the apartment of a lift,
and every fixed point restricts to a point of the apartment of `P`. -/
theorem restrict_injective_and_surjective :
    letI : Smooth G.X.hom := P.isConnectedReductive.smooth
    (∀ x x' : L.apartment.Apartment,
      (∀ σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F,
        RootFunctionFamily.galoisAction F (UnramifiedClosure F) t.T G σ x.val = x.val) →
      (∀ σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F,
        RootFunctionFamily.galoisAction F (UnramifiedClosure F) t.T G σ x'.val = x'.val) →
      torusFieldRestrictedRootFunctionFamily (k := F) (K := UnramifiedClosure F)
          P.isMaximalSplitTorus.isSplitSubtorus.1 t.isMaximalSplitTorus.isSplitSubtorus.1
          L.oppositeFactorPairs (L.apartment.isRootDatumValuation_of_mem x.mem)
          ((CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map t.f) =
        torusFieldRestrictedRootFunctionFamily (k := F) (K := UnramifiedClosure F)
          P.isMaximalSplitTorus.isSplitSubtorus.1 t.isMaximalSplitTorus.isSplitSubtorus.1
          L.oppositeFactorPairs (L.apartment.isRootDatumValuation_of_mem x'.mem)
          ((CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map t.f) → x = x') ∧
    ∀ x : L.apartment.Apartment,
      (∀ σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F,
        RootFunctionFamily.galoisAction F (UnramifiedClosure F) t.T G σ x.val = x.val) →
      torusFieldRestrictedRootFunctionFamily (k := F) (K := UnramifiedClosure F)
          P.isMaximalSplitTorus.isSplitSubtorus.1 t.isMaximalSplitTorus.isSplitSubtorus.1
          L.oppositeFactorPairs (L.apartment.isRootDatumValuation_of_mem x.mem)
          ((CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map t.f) ∈
        P.apartment.carrier := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨DS, CS, h6S, hcarrier, hinj, -⟩ := unramifiedValuationDescent F G
    P.isConnectedReductive P.S P.i P.isMaximalSplitTorus t.T t.iT t.f t.factor
    t.isMaximalSplitTorus L.oppositeFactorPairs L.apartment L.centralizer L.isOmegaCompatible
  have hDS : DS = P.apartment :=
    omegaCompatibleApartmentUniqueness F G P.isConnectedReductive P.S P.i
      P.isMaximalSplitTorus P.centralizer DS P.apartment
      (h6S.of_centralizerDatum P.centralizer) P.isOmegaCompatible
  refine ⟨fun x x' hx hx' h => hinj x x' hx hx' h, fun x hx => ?_⟩
  rw [← hDS]
  exact (hcarrier _).2 ⟨x, hx, rfl⟩

/-- Every `Gal(K/F)`-fixed point of the apartment of a lift is `L.e y` for a point `y` of the
apartment of `P`. -/
theorem exists_eq_e_of_fixed (x : L.apartment.Apartment)
    (hx : ∀ σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F,
      RootFunctionFamily.galoisAction F (UnramifiedClosure F) t.T G σ x.val = x.val) :
    ∃ y : P.Apartment, x = L.e y := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨hinj, hsurj⟩ := L.restrict_injective_and_surjective
  let y : P.Apartment := ⟨_, hsurj x hx⟩
  exact ⟨y, hinj x (L.e y) hx (L.fixed y) (L.restrict y)⟩

/-- The lift commutes with translations: `L.e (v + y)` is the translate of `L.e y` by the image
of `v` in the cocharacter space of `T_K`. -/
theorem e_mk_vadd (y : P.Apartment) (v : V P.S) :
    L.e ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ y) =
      L.apartment.descentTranslate t.f P.isMaximalSplitTorus.isSplitSubtorus.1 (L.e y) v := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨hinj, -⟩ := L.restrict_injective_and_surjective
  apply hinj _ _ (L.fixed _)
    (L.apartment.galois_fixed_descentTranslate t.f P.isMaximalSplitTorus.isSplitSubtorus.1
      (L.e y) (L.fixed y) v)
  rw [← L.restrict, KPApartmentData.val_mk_vadd, L.restrict y,
    L.apartment.restricted_descentTranslate t.f P.isMaximalSplitTorus.isSplitSubtorus.1
      t.isMaximalSplitTorus.isSplitSubtorus.1 L.oppositeFactorPairs (L.e y) v]

/-- The image of `L.e y` in the reduced building of the lift is `Gal(K/F)`-fixed. -/
theorem apartmentMap_e_galoisFixed (y : P.Apartment)
    (σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F) :
    KPApartmentData.galoisQuotientAction F (UnramifiedClosure F) t.iT L.apartment
        (L.galoisStable y) σ (L.apartment.apartmentMap (L.e y)) =
      L.apartment.apartmentMap (L.e y) := by
  rw [KPApartmentData.galoisQuotientAction_apartmentMap]
  congr 1
  exact KPApartmentData.Apartment.ext (L.fixed y σ)

/-- The image of `L.e y` in the reduced building of the lift is fixed by the maximal bounded
subgroup `S(K)_b` of `S(K)`. -/
theorem apartmentMap_e_isFixedByUnramifiedTorusUnits (y : P.Apartment) :
    IsFixedByUnramifiedTorusUnits F P.i (L.apartment.apartmentMap (L.e y)) := by
  have h := isFixedByScalarTorusUnits_apartmentMap F (UnramifiedClosure F)
    (MaximalUnramified.valuation F) t.iT (CommGroupScheme.groupHom t.f) L.apartment
    L.centralizer L.isOmegaCompatible (L.e y)
  rwa [t.factor] at h

/-- **KP Proposition 9.3.13 for a lift.** A point of the reduced building of a lift that is
fixed by `Gal(K/F)` and by the maximal bounded subgroup `S(K)_b` of `S(K)` is the image of
`L.e y` for a point `y` of the apartment of `P`. -/
theorem exists_eq_apartmentMap_e (y₀ : P.Apartment) (q : L.apartment.ReducedBuilding)
    (hq : ∀ σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F,
      KPApartmentData.galoisQuotientAction F (UnramifiedClosure F) t.iT L.apartment
        (L.galoisStable y₀) σ q = q)
    (hu : IsFixedByUnramifiedTorusUnits F P.i q) :
    ∃ y : P.Apartment, q = L.apartment.apartmentMap (L.e y) := by
  obtain ⟨x, hxΓ, hx⟩ := unramifiedTorusUnitFixedApartment F G P.isConnectedReductive P.S P.i
    P.isMaximalSplitTorus t.T t.iT t.f t.factor t.isMaximalSplitTorus L.apartment
    L.centralizer L.isOmegaCompatible (L.galoisStable y₀) q hq hu
  obtain ⟨y, hy⟩ := L.exists_eq_e_of_fixed x hxΓ
  exact ⟨y, hx.symm.trans (congrArg L.apartment.apartmentMap hy)⟩

/-- **Comparison of two lifts (KP Proposition 9.3.13).** For special-torus lifts `L` and
`L'` and a point `y` of the apartment of `P`, the point `L.e y` presents the same point of the
building of `G_K` as `L'.e y'` for some point `y'` of the apartment of `P`. -/
theorem exists_isSameBuildingPoint {t' : P.UnramifiedComparisonTorus}
    (L' : t'.ApartmentLift) (y : P.Apartment) :
    ∃ y' : P.Apartment,
      L.buildingData.IsSameBuildingPoint L'.buildingData (L.e y) (L'.e y') := by
  obtain ⟨g, e₀, he₀⟩ := (maximalSplitTorusConjugacy (UnramifiedClosure F) _
    L.buildingData.isConnectedReductive).1 t.upstairsTorus t'.upstairsTorus
    t.upstairsInclusion t'.upstairsInclusion t.isMaximalSplitTorus t'.isMaximalSplitTorus
  let e := CommGroupScheme.isoOfGroupIso e₀
  have he : L.buildingData.i ≫ (GroupScheme.innerIso _ g).hom =
      CommGroupScheme.groupHom e.hom ≫ L'.buildingData.i := he₀
  have hDE := IntegerValuationBuildingData.transport_apartment_eq L.buildingData
    L'.buildingData e (GroupScheme.innerIso _ g) he
  have hfix := KPApartmentData.galoisQuotientAction_inv_smul_transport F (UnramifiedClosure F)
    t.iT t'.iT e g he L.apartment L'.apartment hDE (L.galoisStable y) (L'.galoisStable y)
    (L.apartment.apartmentMap (L.e y)) (L.apartmentMap_e_galoisFixed y)
  have hunit := KPApartmentData.isFixedByScalarTorusUnits_inv_smul_transport F
    (UnramifiedClosure F) t.iT t'.iT e g he L.apartment L'.apartment P.i
    (MaximalUnramified.valuation F) hDE (L.apartment.apartmentMap (L.e y))
    (L.apartmentMap_e_isFixedByUnramifiedTorusUnits y)
  obtain ⟨y', hy'⟩ := L'.exists_eq_apartmentMap_e y _ hfix hunit
  refine ⟨y', g, e, he, ?_⟩
  change Equiv.cast (congrArg (fun A : KPApartmentData
      (S := t'.upstairsTorus) t'.upstairsInclusion
      (IntegerValuation.order (MaximalUnramified.valuation F)) => A.ReducedBuilding) hDE)
    (L.apartment.reducedBuildingTransportEquiv e (GroupScheme.innerIso _ g) he
      (L.apartment.apartmentMap (L.e y))) = g • _
  exact (smul_inv_smul g _).symm.trans (congrArg (fun y => g • y) hy')

local notation "fK" =>
  CategoryTheory.Functor.map
    (CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))) t.f
local notation "aK" a => characterLattice.baseChange (algebraBaseMap F (UnramifiedClosure F)) P.S a
local notation "iK" => CommGroupScheme.groupHom fK ≫ t.upstairsInclusion

/-- Translating a point of the apartment of a lift by the image of `v ∈ V(S)` shifts the
restricted depth of `a_K` by `a(v)`. -/
theorem restrictedDepth_descentTranslate_sub (z : L.apartment.Apartment)
    (a : characterLattice P.S) (v : V P.S) (s : ℝ) :
    torusRestrictedRootDepthSubgroup
        (L.apartment.descentTranslate t.f P.isMaximalSplitTorus.isSplitSubtorus.1 z v).isValuation
        fK (aK a) s =
      torusRestrictedRootDepthSubgroup z.isValuation fK (aK a) (s - eval P.S a v) := by
  unfold torusRestrictedRootDepthSubgroup
  refine iSup_congr fun χ => iSup_congr fun hχ => iSup_congr fun m =>
    iSup_congr fun hm => iSup_congr fun heq => ?_
  apply SetLike.coe_injective
  change rootFiltration t.upstairsInclusion
    (descentCocharacterMap F (UnramifiedClosure F) t.f
      P.isMaximalSplitTorus.isSplitSubtorus.1 v +ᵥ z.val) χ (m * s) =
    rootFiltration t.upstairsInclusion z.val χ (m * (s - eval P.S a v))
  rw [rootFiltration_vadd', eval_descentCocharacterMap, heq,
    eval_nsmul_char, eval_splitCocharacterBaseChange]
  congr 1
  ring

/-- The scalar extension of a relative root of `P` is a relative root of `S_K` in `G_K`. -/
theorem baseChange_mem_relativeRoots (a : relativeRoots P.i) :
    (aK a.val) ∈ relativeRoots (CommGroupScheme.groupHom fK ≫ t.upstairsInclusion) := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  rw [fieldFactorization (t := t)]
  exact (mem_roots_baseChange_iff (K := UnramifiedClosure F) G P.S
    P.isMaximalSplitTorus.isSplitSubtorus.1 P.i a.val).mpr a.2

/-- The root group of `a_K` meets the one-stabilizer of `L.e w` in the restricted depth-zero
subgroup at `L.e w`. -/
theorem rootGroupPoints_inf_oneStabilizer_eq (a : relativeRoots P.i) (w : P.Apartment) :
    rootGroupPoints iK (aK a.val) ⊓
        L.buildingData.oneStabilizer (L.buildingData.apartmentMap (L.e w)) =
      torusRestrictedRootDepthSubgroup (L.e w).isValuation fK (aK a.val) 0 := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hS := P.isMaximalSplitTorus.isSplitSubtorus.1
  have haK : (aK a.val) ≠ 0 :=
    ((mem_roots_baseChange_iff (K := UnramifiedClosure F) G P.S hS P.i a.val).mpr a.2).1
  have hker : rootGroupPoints iK (aK a.val) ≤
      characterValuationKernel (MaximalUnramified.valuation F)
        (baseChanged F (UnramifiedClosure F) G) :=
    rootGroupPoints_le_characterValuationKernel (hS.baseChange _) iK (aK a.val) haK
      (MaximalUnramified.valuation F)
  rw [← L.apartment.restrictedRootGroupPoints_inf_reducedFixer_eq_depthZero
    L.buildingData.isConnectedReductive t.isMaximalSplitTorus (hS.baseChange _)
    L.oppositeFactorPairs fK (aK a.val) haK (L.e w)]
  ext g
  rw [Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_inf]
  constructor
  · rintro ⟨hg, -, hfix⟩
    exact ⟨hg, hfix⟩
  · rintro ⟨hg, hfix⟩
    exact ⟨hg, hker hg, hfix⟩

/-- The filtration `U_{b,w,0}` of `P` is the preimage in `G(F)` of the points of the root
group of `b_K` that fix `L.e w` and lie in `G(K)^1`. -/
theorem filtration_zero_eq_comap (b : relativeRoots P.i) (w : P.Apartment) :
    P.filtration w b.val 0 =
      (rootGroupPoints iK (aK b.val) ⊓
        L.buildingData.oneStabilizer (L.buildingData.apartmentMap (L.e w))).comap
          (rationalExtend F (UnramifiedClosure F) G) := by
  rw [L.rootGroupPoints_inf_oneStabilizer_eq b w]
  exact L.filtration_eq_restrictedDepth w b 0

/-- **Restricted depth zero at two points of the apartment of `P`.** If
`U_{a,w₁,0} ⊆ U_{a,w₂,0}` and, when `2a` is a root, `U_{2a,w₁,0} ⊆ U_{2a,w₂,0}`, then the
restricted depth-zero subgroup of `a_K` at `L.e w₁` lies in the one at `L.e w₂`. Otherwise a
point of the former has restricted value `c` with `0 ≤ c < r = -a(w₂ - w₁)`; at the point
`w' = w₁ + (c/r)(w₂ - w₁)` it has value `0`, so `a_K` or `2a_K` jumps at `0` there, hence (KP
Proposition 9.4.28) `a` or `2a` jumps at `0` at `w'`, which the inclusion of filtrations
excludes. -/
theorem restrictedDepthZero_le_of_filtration_le (a : relativeRoots P.i) (w₁ w₂ : P.Apartment)
    (h1 : P.filtration w₁ a.val 0 ≤ P.filtration w₂ a.val 0)
    (h2 : (2 : ℕ) • a.val ∈ relativeRoots P.i →
      P.filtration w₁ ((2 : ℕ) • a.val) 0 ≤ P.filtration w₂ ((2 : ℕ) • a.val) 0) :
    torusRestrictedRootDepthSubgroup (L.e w₁).isValuation fK (aK a.val) 0 ≤
      torusRestrictedRootDepthSubgroup (L.e w₂).isValuation fK (aK a.val) 0 := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hS := P.isMaximalSplitTorus.isSplitSubtorus.1
  have hT := t.isMaximalSplitTorus.isSplitSubtorus.1
  have haK : (aK a.val) ≠ 0 :=
    ((mem_roots_baseChange_iff (K := UnramifiedClosure F) G P.S hS P.i a.val).mpr a.2).1
  have hαK := baseChange_mem_relativeRoots (t := t) a
  obtain ⟨v, rfl⟩ := P.apartment.exists_mk_vadd_eq w₁ w₂
  intro g hg
  rw [L.e_mk_vadd, L.restrictedDepth_descentTranslate_sub, zero_sub]
  by_contra hgr
  have hgU : g ∈ rootGroupPoints (CommGroupScheme.groupHom fK ≫ t.upstairsInclusion)
      (aK a.val) := by
    rw [← L.apartment.restrictedRootGroupPoints_inf_reducedFixer_eq_depthZero
      L.buildingData.isConnectedReductive t.isMaximalSplitTorus (hS.baseChange _)
      L.oppositeFactorPairs fK (aK a.val) haK (L.e w₁)] at hg
    exact hg.1
  have hle := le_torusRestrictedRootFunctionFamily_iff (hS.baseChange _) hT
    L.oppositeFactorPairs (L.e w₁).isValuation fK (aK a.val) hαK g hgU
  have h0 := (hle 0).mpr hg
  have hnr : ¬ (((-eval P.S a.val v : ℝ)) : WithTop ℝ) ≤
      torusRestrictedRootFunctionFamily (hS.baseChange _) hT L.oppositeFactorPairs
        (L.e w₁).isValuation fK (aK a.val) g :=
    fun h => hgr ((hle _).mp h)
  have htop : torusRestrictedRootFunctionFamily (hS.baseChange _) hT L.oppositeFactorPairs
      (L.e w₁).isValuation fK (aK a.val) g ≠ ⊤ := by
    intro h
    rw [h] at hnr
    exact hnr le_top
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp htop
  set r := -eval P.S a.val v with hr
  have hc0 : 0 ≤ c := by
    rw [← hc] at h0
    exact WithTop.coe_le_coe.mp h0
  have hcr : c < r := by
    rw [← hc] at hnr
    exact lt_of_not_ge fun h => hnr (WithTop.coe_le_coe.mpr h)
  have hr0 : 0 < r := lt_of_le_of_lt hc0 hcr
  have hv : eval P.S a.val v = -r := by rw [hr, neg_neg]
  let v' : V P.S := (c / r) • v
  have hv' : eval P.S a.val v' = -c := by
    change eval P.S a.val ((c / r) • v) = -c
    rw [map_smul, smul_eq_mul, hv, mul_neg, div_mul_cancel₀ c hr0.ne']
  let w' : P.Apartment := (Submodule.Quotient.mk v' : TranslationSpace P.i) +ᵥ w₁
  have hg' : g ∈ torusRestrictedRootDepthSubgroup (L.e w').isValuation fK (aK a.val) 0 := by
    change g ∈ torusRestrictedRootDepthSubgroup
      (L.e ((Submodule.Quotient.mk v' : TranslationSpace P.i) +ᵥ w₁)).isValuation fK
        (aK a.val) 0
    rw [L.e_mk_vadd, L.restrictedDepth_descentTranslate_sub, hv', zero_sub, neg_neg]
    rw [← hle c, ← hc]
  have hgs : ∀ s : ℝ, 0 < s →
      g ∉ torusRestrictedRootDepthSubgroup (L.e w').isValuation fK (aK a.val) s := by
    intro s hs hgs
    change g ∈ torusRestrictedRootDepthSubgroup
      (L.e ((Submodule.Quotient.mk v' : TranslationSpace P.i) +ᵥ w₁)).isValuation fK
        (aK a.val) s at hgs
    rw [L.e_mk_vadd, L.restrictedDepth_descentTranslate_sub, hv', sub_neg_eq_add,
      ← hle, ← hc] at hgs
    have := WithTop.coe_le_coe.mp hgs
    linarith
  have h4 : (4 : ℕ) • (aK a.val) ∉
      relativeRoots (CommGroupScheme.groupHom fK ≫ t.upstairsInclusion) := by
    rw [fieldFactorization (t := t)]
    exact KPApartmentData.no_quadruple_root_fieldExtend P.i hS P.hasOppositeFactorPairs (aK a.val)
      ((mem_roots_baseChange_iff (K := UnramifiedClosure F) G P.S hS P.i a.val).mpr a.2)
  have hjump := isRootFiltrationJump_torusRestricted_of_value_zero (hS.baseChange _) hT
    L.oppositeFactorPairs (L.e w').isValuation fK (aK a.val) hαK h4 g hg' hgs
  rw [fieldFactorization (t := t)] at hjump
  rcases hjump with hj | ⟨h2K, hj⟩
  · have hjF := (unramifiedZeroJumpFieldComparison F G P.isConnectedReductive P.S P.i
      P.isMaximalSplitTorus t.T t.iT t.f t.factor t.isMaximalSplitTorus L.oppositeFactorPairs
      L.apartment L.centralizer L.isOmegaCompatible (L.e w') (L.fixed w') w'.val _
      (L.restrict w').symm rfl a.val a.2).mpr hj
    exact P.apartment.not_isRootFiltrationJump_of_filtration_le w₁ a.val v v' r c hv hv'
      hc0 hcr h1 hjF
  · rw [← map_nsmul] at h2K hj
    have h2a : (2 : ℕ) • a.val ∈ relativeRoots P.i :=
      (mem_roots_baseChange_iff (K := UnramifiedClosure F) G P.S hS P.i _).mp h2K
    have hjF := (unramifiedZeroJumpFieldComparison F G P.isConnectedReductive P.S P.i
      P.isMaximalSplitTorus t.T t.iT t.f t.factor t.isMaximalSplitTorus L.oppositeFactorPairs
      L.apartment L.centralizer L.isOmegaCompatible (L.e w') (L.fixed w') w'.val _
      (L.restrict w').symm rfl _ h2a).mpr hj
    have hv2 : eval P.S ((2 : ℕ) • a.val) v = -(2 * r) := by
      rw [eval_nsmul_char, hv]
      push_cast
      ring
    have hv2' : eval P.S ((2 : ℕ) • a.val) v' = -(2 * c) := by
      rw [eval_nsmul_char, hv']
      push_cast
      ring
    exact P.apartment.not_isRootFiltrationJump_of_filtration_le w₁ _ v v' (2 * r) (2 * c)
      hv2 hv2' (by linarith) (by linarith) (h2 h2a) hjF

/-- **Root groups at points of `A(S)` do not depend on the lift.** Let `L`, `L'` be
special-torus apartment lifts, `z` a point of the apartment of `P` and `v ∈ V(S)` with
`a(v) = 0`. Then the root group of `a_K` meets the one-stabilizers of `L.e z` and of
`L'.e (v + z)`, `v + z` the translate of `z` by the class of `v`, in the same subgroup of
`G(K)`. -/
theorem rootGroupPoints_inf_oneStabilizer_eq_of_eval_eq_zero {t' : P.UnramifiedComparisonTorus}
    (L' : t'.ApartmentLift) (a : relativeRoots P.i) (z : P.Apartment) (v : V P.S)
    (hv : eval P.S a.val v = 0) :
    rootGroupPoints iK (aK a.val) ⊓
        L.buildingData.oneStabilizer (L.buildingData.apartmentMap (L.e z)) =
      rootGroupPoints (CommGroupScheme.groupHom
          ((CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map t'.f) ≫
            t'.upstairsInclusion) (aK a.val) ⊓
        L'.buildingData.oneStabilizer (L'.buildingData.apartmentMap
          (L'.e ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ z))) := by
  obtain ⟨y', hy'⟩ := L.exists_isSameBuildingPoint L' z
  have hfil : ∀ b : relativeRoots P.i, P.filtration y' b.val 0 = P.filtration z b.val 0 := by
    intro b
    rw [L.filtration_zero_eq_comap b z, L'.filtration_zero_eq_comap b y',
      hy'.oneStabilizer_eq, fieldFactorization (t := t), fieldFactorization (t := t')]
  have hfa : P.filtration y' a.val 0 =
      P.filtration ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ z) a.val 0 := by
    rw [hfil a]
    change _ = P.apartment.filtration _ _ _
    rw [KPApartmentData.filtration_mk_vadd, hv, sub_zero]
  have hf2a : (2 : ℕ) • a.val ∈ relativeRoots P.i → P.filtration y' ((2 : ℕ) • a.val) 0 =
      P.filtration ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ z)
        ((2 : ℕ) • a.val) 0 := by
    intro h2a
    rw [hfil ⟨_, h2a⟩]
    change _ = P.apartment.filtration _ _ _
    rw [KPApartmentData.filtration_mk_vadd, eval_nsmul_char, hv, mul_zero, sub_zero]
  have hrg : rootGroupPoints iK (aK a.val) = rootGroupPoints (CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map t'.f) ≫
        t'.upstairsInclusion) (aK a.val) := by
    rw [fieldFactorization (t := t), fieldFactorization (t := t')]
  rw [hy'.oneStabilizer_eq, hrg, L'.rootGroupPoints_inf_oneStabilizer_eq a y',
    L'.rootGroupPoints_inf_oneStabilizer_eq a]
  exact le_antisymm
    (L'.restrictedDepthZero_le_of_filtration_le a _ _ hfa.le fun h => (hf2a h).le)
    (L'.restrictedDepthZero_le_of_filtration_le a _ _ hfa.ge fun h => (hf2a h).ge)

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

end Langlands.Geometry.Building
