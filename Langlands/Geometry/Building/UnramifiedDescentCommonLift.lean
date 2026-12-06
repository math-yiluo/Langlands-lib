import Langlands.Geometry.Building.TowerPinnedApartmentFixedness
import Langlands.Geometry.Building.SplitTowerRebasedExtension

/-! # Lifting unramified descent into a common split apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

variable {k K E : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} {j : T.toGrp ⟶ G}
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  {vK : Valuation K (WithZero (Multiplicative ℤ))}
  {w : Valuation E (WithZero (Multiplicative ℤ))}

local notation "b" => algebraBaseMap k K
local notation "c" => algebraBaseMap K E
local notation "d" => algebraBaseMap k E
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "T_E" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange d) T
local notation "T_KE" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange c) T_K
local notation "G_K" => baseChanged k K G
local notation "G_E" => baseChanged k E G
local notation "G_KE" => baseChanged K E G_K
local notation "j_K" => (CategoryTheory.Functor.map (GroupScheme.baseChange b) j :
  CommGroupScheme.toGrp T_K ⟶ G_K)
local notation "j_E" => (CategoryTheory.Functor.map (GroupScheme.baseChange d) j :
  CommGroupScheme.toGrp T_E ⟶ G_E)
local notation "j_KE" => (CategoryTheory.Functor.map (GroupScheme.baseChange c) j_K :
  CommGroupScheme.toGrp T_KE ⟶ G_KE)

private instance affineK : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance
private instance affineE : IsAffineHom (G_E).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom d)
  infer_instance
private instance smoothK [Smooth G.X.hom] : Smooth (G_K).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom b)
  infer_instance

local notation "t" => torusTowerIso k K E T
local notation "p" => Iso.symm (towerBaseChangeIso k K E G)
local notation "sq" => towerBaseChangeIso_square k K E j

variable [hmE : Mono ((GroupScheme.baseChange (algebraBaseMap k E)).map j).hom.hom.left]
  [hmKE : Mono ((GroupScheme.baseChange (algebraBaseMap K E)).map
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j)).hom.hom.left]
  (B : IntegerValuationBuildingData v G) (s : B.S ⟶ T)
  (BK : @IntegerValuationBuildingData K _ vK (baseChanged k K G) affineK)
  (sK : BK.S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
  (u : UnramifiedBuildingFixedLocus B BK)
  (A : @KPApartmentData E _ ((CommGroupScheme.baseChange (algebraBaseMap k E)).obj T)
    (baseChanged k E G) ((GroupScheme.baseChange (algebraBaseMap k E)).map j) hmE affineE
    (IntegerValuation.order w))
  (r : ℕ)

set_option maxHeartbeats 450000 in
private theorem tower_extend_from_ground (g : rationalPoints G) :
    rationalPoints.map (towerBaseChangeIso k K E G).hom
      (rationalExtend K E G_K (rationalExtend k K G g)) = rationalExtend k E G g := by
  exact (rationalPoints_map_towerBaseChangeIso_rationalExtend k K E G
    (rationalExtend k K G g)).trans (fieldEmbeddingSectionHom_rationalExtend G g)

private theorem fixed_inverse_transport_of_val
    {F : Type u} [Field F] {S T' : CommGroupScheme (Spec (CommRingCat.of F))}
    {J H : GroupScheme (Spec (CommRingCat.of F))}
    {i : S.toGrp ⟶ J} {i' : T'.toGrp ⟶ H}
    [Mono i.hom.hom.left] [Mono i'.hom.hom.left] [IsAffineHom J.X.hom] [IsAffineHom H.X.hom]
    {ω : Fˣ → ℝ} (D : KPApartmentData i ω) (q₀ : S ≅ T') (p₀ : J ≅ H)
    (h : i ≫ p₀.hom = CommGroupScheme.groupHom q₀.hom ≫ i')
    (x : (D.transport q₀ p₀ h).Apartment)
    (act : RootFunctionFamily S J → RootFunctionFamily S J)
    (hfix : act (RootFunctionFamily.transportEquiv q₀.symm p₀.symm x.val) =
      RootFunctionFamily.transportEquiv q₀.symm p₀.symm x.val) :
    act ((D.apartmentTransportEquiv q₀ p₀ h).symm x).val =
      ((D.apartmentTransportEquiv q₀ p₀ h).symm x).val := by
  have hx : ((D.apartmentTransportEquiv q₀ p₀ h).symm x).val =
      RootFunctionFamily.transportEquiv q₀.symm p₀.symm x.val :=
    RootFunctionFamily.ext fun _ _ => rfl
  exact (congrArg act hx).trans (hfix.trans hx.symm)

section Composition

variable (hup : ((GroupScheme.baseChange (algebraBaseMap k E)).map j) ≫
    (towerBaseChangeIso k K E G).inv =
  CommGroupScheme.groupHom (torusTowerIso k K E T).hom ≫
    (GroupScheme.baseChange (algebraBaseMap K E)).map
      ((GroupScheme.baseChange (algebraBaseMap k K)).map j))

local notation "AE" => A.transport t p hup
local notation "q" => A.reducedBuildingTransportEquiv t p hup
local notation "a" => A.apartmentTransportEquiv t p hup

set_option maxHeartbeats 650000 in
private theorem comp_descent
    (hs : CommGroupScheme.groupHom s ≫ j = B.i)
    (α : B.Apartment → BK.Apartment)
    (hα : ∀ x, u.embedding (B.apartmentMap x) = BK.apartmentMap (α x))
    (f : BK.ReducedBuilding → (AE).ReducedBuilding)
    (hf : ∀ g x, f (g • x) = rationalExtend K E G_K g • f x)
    (β : BK.Apartment → (AE).Apartment)
    (hβ : ∀ y, f (BK.apartmentMap y) = (AE).apartmentMap (β y))
    (hβv : ∀ (y : BK.Apartment) (z : V BK.S),
      β ((rootAnnihilator BK.i).mkQ z +ᵥ y) =
        (rootAnnihilator j_KE).mkQ ((r : ℝ) • scalarExtensionDirection E sK z) +ᵥ β y)
    (dir : V B.S →ₗ[ℝ] V BK.S)
    (hαv : ∀ (x : B.Apartment) (z : V B.S),
      α ((rootAnnihilator B.i).mkQ z +ᵥ x) = (rootAnnihilator BK.i).mkQ (dir z) +ᵥ α x)
    (hdir : ∀ z : V B.S, (cocharacterRealCongr t).symm
      (scalarExtensionDirection E sK (dir z)) = scalarExtensionDirection E s z)
    (hfixed : ∀ x : B.Apartment, ∀ σ : E ≃ₐ[k] E,
      let ξ := @RootFunctionFamily.transportEquiv E _ T_KE T_E G_KE G_E
        (Iso.symm t) (Iso.symm p) (β (α x)).val
      RootFunctionFamily.galoisAction k E T G σ ξ = ξ) :
    @IsGaloisScalarExtension k _ E _ _ v w G _ T j hmE B s A r ((q).symm ∘ f ∘ u.embedding) := by
  refine ⟨hs, ?_, ?_⟩
  · as_aux_lemma =>
    intro g x
    change (q).symm (f (u.embedding (g • x))) = rationalExtend k E G g • (q).symm (f (u.embedding x))
    rw [u.equivariant, hf, KPApartmentData.reducedBuildingTransportEquiv_symm_smul,
      Iso.symm_inv, tower_extend_from_ground]
  · refine ⟨(a).symm ∘ β ∘ α, ?_, ?_, ?_⟩
    · as_aux_lemma =>
      intro x
      change (q).symm (f (u.embedding (B.apartmentMap x))) = A.apartmentMap ((a).symm (β (α x)))
      rw [hα, hβ, KPApartmentData.reducedBuildingTransportEquiv_symm_apartmentMap]
    · as_aux_lemma =>
      intro x z
      change (a).symm (β (α ((rootAnnihilator B.i).mkQ z +ᵥ x))) =
        (rootAnnihilator j_E).mkQ ((r : ℝ) • scalarExtensionDirection E s z) +ᵥ (a).symm (β (α x))
      rw [hαv, hβv, KPApartmentData.apartmentTransportEquiv_symm_vadd, map_smul, hdir]
    · as_aux_lemma =>
      intro x σ
      exact @fixed_inverse_transport_of_val E _ T_E T_KE G_E G_KE j_E j_KE
        hmE hmKE affineE _ (IntegerValuation.order w) A t p hup (β (α x))
        (RootFunctionFamily.galoisAction k E T G σ) (hfixed x σ)

end Composition

omit hmE hmKE in
set_option maxHeartbeats 450000 in
private theorem centralizer_directions
    (hs : CommGroupScheme.groupHom s ≫ j = B.i)
    (hrep : (torusCentralizer BK.i).IsRepresentedBy j_K)
    (hsK : CommGroupScheme.groupHom sK ≫ j_K = BK.i)
    (f : (CommGroupScheme.baseChange b).obj B.S ⟶ BK.S)
    (hf : CommGroupScheme.groupHom f ≫ BK.i = (GroupScheme.baseChange b).map B.i)
    (z : V B.S) :
    (cocharacterRealCongr t).symm (scalarExtensionDirection E sK
      (cocharacterMapReal f (splitCocharacterBaseChange (K := K) B.S
        B.isMaximalSplitTorus.isSplitSubtorus.1 z))) = scalarExtensionDirection E s z := by
  have hfs : f ≫ sK = (CommGroupScheme.baseChange b).map s := by
    apply congrArg Additive.ofMul
    apply hrep.hom_ext
    change (CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom sK) ≫ j_K =
      (GroupScheme.baseChange b).map (CommGroupScheme.groupHom s) ≫ j_K
    rw [Category.assoc, hsK, hf, ← Functor.map_comp, hs]
  exact scalarExtensionDirection_tower_factor s sK f hfs
    B.isMaximalSplitTorus.isSplitSubtorus.1 z

variable [Smooth G.X.hom] [hfinite : LocallyOfFiniteType (baseChanged k K G).X.hom]
  [FiniteDimensional K E] [IsGalois K E] [Normal k K]
  [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
  [Finite (relativeRoots
    (T := (CommGroupScheme.baseChange (algebraBaseMap K E)).obj
      ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
    ((GroupScheme.baseChange (algebraBaseMap K E)).map
      ((GroupScheme.baseChange (algebraBaseMap k K)).map j)))]
  (hvK : Function.Surjective vK) (hHK : HenselianLocalRing vK.valuationSubring)
  (hrep : (torusCentralizer BK.i).IsRepresentedBy ((GroupScheme.baseChange (algebraBaseMap k K)).map j))
  (hjc : IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap k K)).map j))

local notation "vE" => henselianExtensionValuation hvK hHK E
local notation "rE" => henselianRamificationIndex hvK hHK E
local notation "sₖ" => (Additive.ofMul (torusCentralizerFactor BK.i hrep) : BK.S ⟶ T_K)

private structure DescentPinnedChart
    (α : B.Apartment → BK.Apartment)
    (D : KPApartmentData (S := T_KE) j_KE (IntegerValuation.order vE)) where
  lift : BK.ReducedBuilding ↪ D.ReducedBuilding
  chart : BK.Apartment → D.Apartment
  on_chart (y : BK.Apartment) : lift (BK.apartmentMap y) = D.apartmentMap (chart y)
  on_smul (g : rationalPoints G_K) (y : BK.ReducedBuilding) :
    lift (g • y) = rationalExtend K E G_K g • lift y
  on_vadd (y : BK.Apartment) (z : V BK.S) :
    chart ((rootAnnihilator BK.i).mkQ z +ᵥ y) =
      (rootAnnihilator j_KE).mkQ ((rE : ℝ) • scalarExtensionDirection E sₖ z) +ᵥ chart y
  fixed (y : BK.Apartment) (σ : E ≃ₐ[K] E) :
    RootFunctionFamily.galoisAction K E T_K G_K σ (chart y).val = (chart y).val
  fixed_lower (x : B.Apartment) (σ : E ≃ₐ[k] E) :
    let ξ := @RootFunctionFamily.transportEquiv E _ T_KE T_E G_KE G_E
      (Iso.symm t) (Iso.symm p) (chart (α x)).val
    RootFunctionFamily.galoisAction k E T G σ ξ = ξ

set_option maxHeartbeats 500000 in
private def descentPinnedChart
    (D : KPApartmentData (S := T_KE) j_KE (IntegerValuation.order vE))
    (hT : IsTorus (T_K).toGrp)
    (hTKE : IsSplitTorus (T_KE).toGrp) (hmax : IsMaximalTorus (T := T_KE) j_KE)
    (hsK : IsLargestSplitSubtorus (A := BK.S) (H := T_K) (torusCentralizerFactor BK.i hrep))
    (hTE : IsSplitTorus (T_E).toGrp)
    (hOpp : RelativeRoot.HasOppositeFactorPairs (T := T_E) j_E)
    (hOppTower : RelativeRoot.HasOppositeFactorPairs (T := T_KE) j_KE)
    (hstable : ∀ Q : @KPApartmentData E _ T_E G_E j_E hmE affineE (IntegerValuation.order vE),
      @KPApartmentData.GaloisStable k E _ _ _ T G _ j hmE (IntegerValuation.order vE) Q)
    (α : B.Apartment → BK.Apartment)
    (hα : ∀ x, (α x).val.IsFixedOnRestrictedCharacters (T := T) sₖ) :
    DescentPinnedChart B BK hvK hHK hrep α D := by
  let P := @IntegerValuationBuildingData.normalizedCentralizerChart K E _ _ _ _ _ G_K
    affineK smoothK hfinite vK hvK hHK BK T_K j_K hT hrep hjc hTKE hmKE
  have hG := connectedReductiveFieldExtensionStatement K E G_K BK.isConnectedReductive
  have hadd (x y : Eˣ) : IntegerValuation.order vE (x * y) =
      IntegerValuation.order vE x + IntegerValuation.order vE y := by
    simp only [IntegerValuation.order, map_mul, toAdd_mul, Int.cast_add]
  have hd : P.apartment = D :=
    KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus hG hTKE hmax hadd P.apartment D
  have hP : DescentPinnedChart B BK hvK hHK hrep α P.apartment := by
    refine ⟨P.embedding, P.chart, P.embedding_chart, P.equivariant, P.chart_vadd, P.fixed, ?_⟩
    intro x σ
    let ξ := @RootFunctionFamily.transportEquiv E _ T_KE T_E G_KE G_E
      (Iso.symm t) (towerBaseChangeIso k K E G) (P.chart (α x)).val
    change RootFunctionFamily.galoisAction k E T G σ ξ = ξ
    exact @IntegerValuationBuildingData.pinnedApartmentExtension_tower_galoisFixed
      k K E _ _ _ _ _ _ _ G _ _ T j hfinite _ _ _ _ _ hmE hmKE _ vK
        hvK hHK BK hT hrep hjc hTKE hsK hTE hOpp hOppTower hstable (α x) (hα x) σ
  exact hd ▸ hP

include hjc in
set_option maxHeartbeats 800000 in
/-- The lift from the upper unramified building can be taken into the tower
transport of any given split apartment. Composing with descent and transporting
back gives the defining properties of the ground-field Galois scalar extension. -/
theorem exists_unramifiedDescent_commonLift
    (hw : vE = w)
    (A₀ : @KPApartmentData E _ T_E G_E j_E hmE affineE (IntegerValuation.order w))
    (hs : CommGroupScheme.groupHom s ≫ j = B.i)
    (hT : IsTorus (T_K).toGrp)
    (hTKE : IsSplitTorus (T_KE).toGrp) (hmax : IsMaximalTorus (T := T_KE) j_KE)
    (hsK : IsLargestSplitSubtorus (A := BK.S) (H := T_K) (torusCentralizerFactor BK.i hrep))
    (hTE : IsSplitTorus (T_E).toGrp)
    (hOpp : RelativeRoot.HasOppositeFactorPairs (T := T_E) j_E)
    (hOppTower : RelativeRoot.HasOppositeFactorPairs (T := T_KE) j_KE)
    (hstable : ∀ Q : @KPApartmentData E _ T_E G_E j_E hmE affineE (IntegerValuation.order w),
      @KPApartmentData.GaloisStable k E _ _ _ T G _ j hmE (IntegerValuation.order w) Q)
    (f : (CommGroupScheme.baseChange b).obj B.S ⟶ BK.S)
    (hf : CommGroupScheme.groupHom f ≫ BK.i = (GroupScheme.baseChange b).map B.i)
    (α : B.Apartment →ᵃ[ℝ] BK.Apartment)
    (hα : α.linear.comp (rootAnnihilator B.i).mkQ =
      (rootAnnihilator BK.i).mkQ.comp ((cocharacterMapReal f).comp
        (splitCocharacterBaseChange (K := K) B.S
          B.isMaximalSplitTorus.isSplitSubtorus.1).toLinearMap))
    (hdesc : ∀ x, u.embedding (B.apartmentMap x) = BK.apartmentMap (α x))
    (hfixed : ∀ x, (α x).val.IsFixedOnRestrictedCharacters (T := T) sₖ) :
    ∃ (M : BK.ReducedBuilding ↪ (A₀.transport t p sq).ReducedBuilding),
      @IsGaloisScalarExtension K _ E _ _ vK w G_K affineK T_K j_K hmKE BK sₖ
        (A₀.transport t p sq) rE M ∧
      @IsGaloisScalarExtension k _ E _ _ v w G _ T j hmE B s A₀ rE
        ((A₀.reducedBuildingTransportEquiv t p sq).symm ∘ M ∘ u.embedding) := by
  subst w
  let D := A₀.transport t p sq
  let C := descentPinnedChart B BK hvK hHK hrep hjc D hT hTKE hmax hsK hTE hOpp hOppTower hstable
    (⇑α) hfixed
  let dir := (cocharacterMapReal f).comp
    (splitCocharacterBaseChange (K := K) B.S B.isMaximalSplitTorus.isSplitSubtorus.1).toLinearMap
  have hvadd (x : B.Apartment) (z : V B.S) :
      α ((rootAnnihilator B.i).mkQ z +ᵥ x) = (rootAnnihilator BK.i).mkQ (dir z) +ᵥ α x := by
    rw [AffineMap.map_vadd]
    exact congrArg (· +ᵥ α x) (DFunLike.congr_fun hα z)
  refine ⟨C.lift, ⟨torusCentralizerFactor_comp BK.i hrep, C.on_smul,
    C.chart, C.on_chart, C.on_vadd, C.fixed⟩, ?_⟩
  exact comp_descent B s BK sₖ u A₀ rE sq hs (⇑α) hdesc C.lift C.on_smul C.chart C.on_chart C.on_vadd
    dir hvadd (centralizer_directions B s BK sₖ hs hrep (torusCentralizerFactor_comp BK.i hrep) f hf)
    C.fixed_lower

end Langlands.Geometry.Building
