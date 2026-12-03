import Langlands.Geometry.Building.Admissible.IsomorphismProof
import Langlands.Geometry.Building.ChapterSevenBuildingAxiomsProof
import Langlands.Geometry.Building.CrossTorusComposition
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedLiftTransport
import Langlands.Geometry.Building.KPRootGroupLiftIndependence
import Langlands.Geometry.Building.KPUnramifiedLiftParahoricDescent
import Langlands.Geometry.Building.TameDescent.EquivariantRigidityProof
import Langlands.Geometry.Building.UnramifiedDescentOfGroupAxioms.ApartmentIndependence
import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.Geometry.Building.ValuationBuildingChartIso

/-! # Rational automorphisms and unramified apartment lifts -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Langlands.Geometry.Building

private instance extendedAffineHom
    {k E : Type u} [Field k] [Field E] [Algebra k E]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] :
    IsAffineHom (baseChanged k E H).X.hom := by
  change IsAffineHom (pullback.snd H.X.hom (algebraBaseMap k E))
  infer_instance

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "K" => UnramifiedClosure F
local notation "b" => algebraBaseMap F K
local notation "G_K" => baseChanged F K G

variable {P : ParahoricBuildingData G}

/-- Normalize an automorphism by an inner automorphism so that it preserves the
reference split torus. Rigidity identifies its chart with the supplied chart
followed by the action of the conjugating element. -/
private theorem normalizeChart (hP : P.SatisfiesApartmentAxioms) (θ : G ≅ G)
    {c : rationalPoints G} {a : P.Apartment ≃ᵃ[ℝ] P.Apartment}
    {Φ : P.ReducedBuilding ≃ P.ReducedBuilding}
    (hΦ : P.apartment.IsChartIso P.apartment (rationalPoints.map θ.hom) c a Φ) :
    ∃ (d : rationalPoints G) (s : P.S ≅ P.S)
      (_ : P.i ≫ (θ ≪≫ G.innerIso d).hom = CommGroupScheme.groupHom s.hom ≫ P.i)
      (a₀ : P.Apartment ≃ᵃ[ℝ] P.Apartment) (Φ₀ : P.ReducedBuilding ≃ P.ReducedBuilding),
      P.apartment.IsChartIso P.apartment (rationalPoints.map (θ ≪≫ G.innerIso d).hom) 1
        a₀ Φ₀ ∧ ∀ z, Φ₀ z = d • Φ z := by
  let B := P.toValuationBuildingData
  obtain ⟨d, s, hs, t, -⟩ := B.exists_transfer_of_isIso B θ.hom
  let φ := θ ≪≫ G.innerIso d
  let ρ := rationalPoints.mapEquiv φ
  have h₀ : P.apartment.IsChartIso P.apartment ρ.toMonoidHom 1 t.e t.reducedBuildingEquiv := by
    refine ⟨?_, t.transportedRoots_eq⟩
    intro g x
    change t.reducedBuildingEquiv (g • B.apartment.apartmentMap x) =
      (ρ g * 1) • B.apartment.apartmentMap (t.e x)
    rw [t.reducedBuildingEquiv_smul, t.reducedBuildingEquiv_apartmentMap, mul_one]
    rfl
  have hmap : (MulAut.conj d).toMonoidHom.comp (rationalPoints.map θ.hom) = ρ.toMonoidHom := by
    rw [rationalPoints.mapEquiv_toMonoidHom, ← rationalPoints_map_innerIso]
    ext g
    simp only [MonoidHom.comp_apply, φ, Iso.trans_hom, rationalPoints.map_apply,
      Grp.comp_hom_hom, Category.assoc]
  have h₁ := hΦ.trans (KPApartmentData.IsChartIso.smul P.apartment d)
  rw [hmap] at h₁
  have hi : P.apartment.IsChartIso P.apartment ρ.symm.toMonoidHom 1 t.e.symm
      t.reducedBuildingEquiv.symm := by
    constructor
    · intro g x
      apply t.reducedBuildingEquiv.injective
      rw [Equiv.apply_symm_apply, mul_one, h₀.map_smul_apartmentMap, mul_one]
      simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      exact congrArg (fun y : B.apartment.Apartment => g • B.apartment.apartmentMap y)
        (t.e.apply_symm_apply x).symm
    · calc
        _ = AffineRootSystem.transportedRoots (t.e.trans t.e.symm) P.apartment.affineRoots := by
          rw [KPApartmentData.transportedRoots_trans, h₀.transportedRoots_eq]
        _ = _ := by
          rw [AffineEquiv.self_trans_symm, KPApartmentData.transportedRoots_refl]
  have hid : ρ.toMonoidHom.comp ρ.symm.toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro g
    exact ρ.apply_symm_apply g
  have hc := hi.trans h₁
  rw [hid] at hc
  have hE := ValuationBuildingData.isEquivariantBuildingIso_of_isChartIso
    (B₁ := B) (B₂ := B) Function.surjective_id hc
  obtain ⟨R, -, hR, -, -, -, -, hTS⟩ := chapterSevenBuildingAxioms F G P hP
  have hfix (z : P.ReducedBuilding) :
      (t.reducedBuildingEquiv.symm.trans (Φ.trans (MulAction.toPerm d))) z = z := by
    obtain ⟨g, x, rfl⟩ := B.exists_smul_apartmentMap z
    rw [hE.2, P.apply_apartmentMap_eq_of_isEquivariantBuildingIso hTS hP
      hR.normalizerApartmentStabilizer hE]
    rfl
  refine ⟨d, s, hs, t.e, t.reducedBuildingEquiv, h₀, fun z => ?_⟩
  simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, MulAction.toPerm_apply] using
    (hfix (t.reducedBuildingEquiv z)).symm

open UnramifiedBuildingDescent

variable {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)

/-- The pointwise lifts are the affine map furnished by valuation descent. -/
private theorem exists_affineLift :
    ∃ a : P.Apartment →ᵃ[ℝ] L.buildingData.Apartment, ∀ w, a w = L.e w := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  let B := P.toValuationBuildingData
  let res := apartmentRestriction t.isMaximalSplitTorus L.oppositeFactorPairs L.apartment B t.f
  obtain ⟨hinj, hsurj⟩ := L.restrict_injective_and_surjective
  have hcar (ψ : RootFunctionFamily B.S G) :
      ψ ∈ B.apartment.carrier ↔
        ∃ x : L.apartment.Apartment, apartmentGaloisFixed L.apartment x ∧ ψ = res x := by
    constructor
    · intro hψ
      let w : P.Apartment := ⟨ψ, hψ⟩
      exact ⟨L.e w, L.fixed w, L.restrict w⟩
    · rintro ⟨x, hx, rfl⟩
      exact hsurj x hx
  refine ⟨descentAffineMap t.isMaximalSplitTorus L.oppositeFactorPairs
    L.apartment B t.f hcar hinj, fun w => ?_⟩
  exact descentPoint_eq B (apartmentGaloisFixed L.apartment) res hcar hinj
    (L.fixed w) w (L.restrict w)

/-- An equivariant map with an affine chart and image in the fixed apartment is
the lift map. Compare both maps with the reference apartment descent. -/
private theorem eq_buildingMap_of_affine_chart
    (hB : ∃ R : P.toValuationBuildingData.PolysimplicialRealization, P.SatisfiesBuildingAxiom R)
    (E : P.ReducedBuilding → L.buildingData.ReducedBuilding)
    (k : rationalPoints G_K) (a : P.Apartment →ᵃ[ℝ] L.buildingData.Apartment)
    (he : ∀ (g : rationalPoints G) (z : P.ReducedBuilding),
      E (g • z) = rationalExtend F K G g • E z)
    (ha : ∀ w, E (P.apartmentMap w) = k • L.buildingData.apartmentMap (a w))
    (himage : ∀ w, ∃ w', E (P.apartmentMap w) = L.buildingMap (P.apartmentMap w')) :
    ∀ z, E z = L.buildingMap z := by
  let B := P.toValuationBuildingData
  let C := L.buildingData
  obtain ⟨w₀⟩ := (inferInstance : Nonempty P.Apartment)
  let Γ := UnramifiedBuildingDescent.semilinearData t.iT C.isConnectedReductive
    t.isMaximalSplitTorus L.centralizer L.isOmegaCompatible (L.galoisStable w₀)
  obtain ⟨H⟩ : Nonempty (ReferenceApartmentDescent B C Γ) :=
    referenceApartmentDescent B hB t.iT t.f t.factor C.isConnectedReductive
      t.isMaximalSplitTorus L.apartment L.centralizer L.isOmegaCompatible (L.galoisStable w₀)
  have hlift_image (w : P.Apartment) :
      ∃ w', H.embedding (P.apartmentMap w') = L.buildingMap (P.apartmentMap w) := by
    have hw : L.e w ∈ Set.range H.apartment := by
      rw [H.apartment_range]
      intro σ
      exact (semilinearData_action_apply t.iT C.isConnectedReductive
        t.isMaximalSplitTorus L.centralizer L.isOmegaCompatible _ σ _).trans
          (L.apartmentMap_e_galoisFixed w σ)
    obtain ⟨w', hw'⟩ := hw
    refine ⟨w', ?_⟩
    rw [H.apartment_compatible, hw', L.buildingMap_apartmentMap]
  let f := (CommGroupScheme.baseChange b).map t.f
  have hf : CommGroupScheme.groupHom f ≫ C.i = (GroupScheme.baseChange b).map B.i :=
    baseChange_groupHom_comp_of_factorization t.f t.factor
  obtain ⟨aL, haL⟩ := exists_affineLift L
  have hL := H.eq_on_apartment_of_affine_chart f hf L.buildingMap 1 aL
    L.buildingMap_smul (fun w => by rw [L.buildingMap_apartmentMap, haL, one_smul]) hlift_image
  have hE := H.eq_on_apartment_of_affine_chart f hf E k a he ha (fun w => by
    obtain ⟨w', hw'⟩ := himage w
    exact ⟨w', (hL w').trans hw'.symm⟩)
  intro z
  obtain ⟨g, w, rfl⟩ := B.exists_smul_apartmentMap z
  rw [he, L.buildingMap_smul, ← hE w, hL w]

omit [IsAffineHom G.X.hom] in
/-- Transport along a scalar-extended automorphism commutes with coefficient
conjugation on valuation families when the source torus itself is unchanged. -/
private theorem galoisAction_transport_baseChange
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (θ : G ≅ G)
    (σ : K ≃ₐ[F] K)
    (ϕ : RootFunctionFamily ((CommGroupScheme.baseChange b).obj T) G_K) :
    RootFunctionFamily.galoisAction F K T G σ
        (RootFunctionFamily.transportEquiv (Iso.refl _) ((GroupScheme.baseChange b).mapIso θ) ϕ) =
      RootFunctionFamily.transportEquiv (Iso.refl _) ((GroupScheme.baseChange b).mapIso θ)
        (RootFunctionFamily.galoisAction F K T G σ ϕ) := by
  let f := (GroupScheme.baseChange b).mapIso θ
  let T_K := (CommGroupScheme.baseChange b).obj T
  apply RootFunctionFamily.ext
  intro a u
  obtain ⟨a, rfl⟩ := (Representation.apply_bijective
    (characterLattice.galoisRepresentation F K T) σ).2 a
  obtain ⟨u, rfl⟩ := (rationalConjugate F K G σ).surjective u
  obtain ⟨u, rfl⟩ := (rationalPoints.mapEquiv f).surjective u
  simp only [rationalPoints.mapEquiv_apply]
  rw [RootFunctionFamily.galoisAction_apply_conjugate]
  have hnat : rationalConjugate F K G σ (rationalPoints.map f.hom u) =
      rationalPoints.map f.hom (rationalConjugate F K G σ u) :=
    rationalConjugate_map F K θ.hom σ u
  rw [hnat]
  have hchar (a : characterLattice T_K) : characterLattice.congr (Iso.refl T_K) a = a := by
    simp [characterLattice.congr_apply]
  have happ (ψ : RootFunctionFamily T_K G_K) (a : characterLattice T_K)
      (v : rationalPoints G_K) :
      RootFunctionFamily.transportEquiv (Iso.refl T_K) f ψ a (rationalPoints.map f.hom v) =
        ψ a v := by
    simpa only [hchar] using RootFunctionFamily.transportEquiv_apply_map (Iso.refl T_K) f ψ a v
  rw [happ, happ,
    RootFunctionFamily.galoisAction_apply_conjugate]

/-- Identify the conjugate of a fixed apartment point by its transported
valuation family, then cancel the conjugation in the target building. -/
private theorem galoisFixed_inv_smul_apartmentMap
    {k E : Type u} [Field k] [Field E] [Algebra k E]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {T₁ T₂ : CommGroupScheme (Spec (CommRingCat.of k))}
    (i₁ : T₁.toGrp ⟶ H) (i₂ : T₂.toGrp ⟶ H)
    [Mono ((GroupScheme.baseChange (algebraBaseMap k E)).map i₁).hom.hom.left]
    [Mono ((GroupScheme.baseChange (algebraBaseMap k E)).map i₂).hom.hom.left]
    {ω : Eˣ → ℝ} (g : rationalPoints (baseChanged k E H))
    (e : (CommGroupScheme.baseChange (algebraBaseMap k E)).obj T₁ ≅
      (CommGroupScheme.baseChange (algebraBaseMap k E)).obj T₂)
    (h : (GroupScheme.baseChange (algebraBaseMap k E)).map i₁ ≫
        ((baseChanged k E H).innerIso g).hom =
      CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange (algebraBaseMap k E)).map i₂)
    (D : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k E)).obj T₁)
      ((GroupScheme.baseChange (algebraBaseMap k E)).map i₁) ω)
    (D' : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k E)).obj T₂)
      ((GroupScheme.baseChange (algebraBaseMap k E)).map i₂) ω)
    (hD' : KPApartmentData.GaloisStable k E i₂ D')
    (z : D.Apartment) (z' : D'.Apartment)
    (hz : ∀ τ : E ≃ₐ[k] E, RootFunctionFamily.galoisAction k E T₁ H τ z.val = z.val)
    (hz' : RootFunctionFamily.transportEquiv e ((baseChanged k E H).innerIso g) z.val = z'.val)
    (σ : E ≃ₐ[k] E) :
    KPApartmentData.galoisQuotientAction k E i₂ D' hD' σ (g⁻¹ • D'.apartmentMap z') =
      g⁻¹ • D'.apartmentMap z' := by
  let f := (baseChanged k E H).innerIso g
  have hD : KPApartmentData.GaloisStable k E i₁ D :=
    (KPApartmentData.galoisStable_iff_equipollent k E i₁ D z).2 fun τ => by
      rw [hz τ]
      exact Equipollent.refl _
  have hq (τ : E ≃ₐ[k] E) :
      KPApartmentData.galoisQuotientAction k E i₁ D hD τ (D.apartmentMap z) =
        D.apartmentMap z := by
    rw [KPApartmentData.galoisQuotientAction_apartmentMap]
    exact congrArg D.apartmentMap (KPApartmentData.Apartment.ext (hz τ))
  have hmem : RootFunctionFamily.transportEquiv e f z.val ∈ D'.carrier := by
    rw [hz']
    exact z'.mem
  let W := D.reducedBuildingTransportEquivOfMem e f h D' z hmem
  have hfixed := KPApartmentData.galoisQuotientAction_inv_smul_transport k E
    i₁ i₂ e g h D D' (D.transport_eq_of_mem e f h D' z hmem)
    hD hD' (D.apartmentMap z) hq σ
  change KPApartmentData.galoisQuotientAction k E i₂ D' hD' σ
      (g⁻¹ • W (D.apartmentMap z)) = g⁻¹ • W (D.apartmentMap z) at hfixed
  have hpoint : W (D.apartmentMap z) = D'.apartmentMap z' := by
    unfold W
    rw [KPApartmentData.reducedBuildingTransportEquivOfMem_apartmentMap]
    exact congrArg D'.apartmentMap (KPApartmentData.Apartment.ext hz')
  rwa [hpoint] at hfixed

/-- The auxiliary conjugation makes the tori match. Canceling it on the target
building leaves the image of a fixed point under the scalar-extended automorphism. -/
private theorem buildingComparison_galoisFixed
    {t' : P.UnramifiedComparisonTorus} (L' : t'.ApartmentLift)
    (θ : G ≅ G) (g : rationalPoints G_K) (e : L.buildingData.S ≅ L'.buildingData.S)
    (he : L.buildingData.i ≫ ((GroupScheme.baseChange b).mapIso θ ≪≫ (G_K).innerIso g).hom =
      CommGroupScheme.groupHom e.hom ≫ L'.buildingData.i)
    (y : P.Apartment) (σ : K ≃ₐ[F] K) :
    KPApartmentData.galoisQuotientAction F K t'.iT L'.apartment (L'.galoisStable y) σ
        (g⁻¹ • L.buildingData.buildingComparison L'.buildingData e
          ((GroupScheme.baseChange b).mapIso θ ≪≫ (G_K).innerIso g) he
          (L.buildingData.apartmentMap (L.e y))) =
      g⁻¹ • L.buildingData.buildingComparison L'.buildingData e
        ((GroupScheme.baseChange b).mapIso θ ≪≫ (G_K).innerIso g) he
        (L.buildingData.apartmentMap (L.e y)) := by
  let j := t.iT ≫ θ.hom
  let jK := (GroupScheme.baseChange b).map j
  let f := (GroupScheme.baseChange b).mapIso θ
  let p := (G_K).innerIso g
  have hj : IsMaximalSplitTorus (T := t.upstairsTorus) jK := by
    change IsMaximalSplitTorus (T := t.upstairsTorus) ((GroupScheme.baseChange b).map (t.iT ≫ θ.hom))
    rw [Functor.map_comp]
    exact t.isMaximalSplitTorus.comp_iso f
  let : Mono jK.hom.hom.left := mono_of_isMaximalSplitTorus hj
  have hf : t.upstairsInclusion ≫ f.hom = CommGroupScheme.groupHom (Iso.refl t.upstairsTorus).hom ≫ jK := by
    change (GroupScheme.baseChange b).map t.iT ≫ (GroupScheme.baseChange b).map θ.hom =
      𝟙 t.upstairsTorus.toGrp ≫ (GroupScheme.baseChange b).map (t.iT ≫ θ.hom)
    rw [Functor.map_comp, Category.id_comp]
  have hg : jK ≫ p.hom = CommGroupScheme.groupHom e.hom ≫ t'.upstairsInclusion := by
    change (GroupScheme.baseChange b).map (t.iT ≫ θ.hom) ≫ p.hom = _
    rw [Functor.map_comp, Category.assoc]
    exact he
  let M := L.apartment.transport (Iso.refl t.upstairsTorus) f hf
  let z := L.apartment.apartmentTransportEquiv (Iso.refl t.upstairsTorus) f hf (L.e y)
  have hz (τ : K ≃ₐ[F] K) : RootFunctionFamily.galoisAction F K t.T G τ z.val = z.val := by
    change RootFunctionFamily.galoisAction F K t.T G τ
        (RootFunctionFamily.transportEquiv (Iso.refl t.upstairsTorus) f (L.e y).val) = _
    rw [galoisAction_transport_baseChange t.T θ τ, L.fixed y τ]
    rfl
  let z' := L.buildingData.apartmentComparison L'.buildingData e (f ≪≫ p) he (L.e y)
  have hz' : RootFunctionFamily.transportEquiv e p z.val = z'.val := by
    change RootFunctionFamily.transportEquiv e p
        (RootFunctionFamily.transportEquiv (Iso.refl t.upstairsTorus) f (L.e y).val) =
      RootFunctionFamily.transportEquiv e (f ≪≫ p) (L.e y).val
    rw [RootFunctionFamily.transportEquiv_trans, Iso.refl_trans]
  rw [L.buildingData.buildingComparison_apartmentMap]
  exact galoisFixed_inv_smul_apartmentMap j t'.iT g e hg M L'.apartment
    (L'.galoisStable y) z z' hz hz' σ

/-- An equivariant map for an automorphism preserving the split torus carries
the fixed locus of its unramified torus units into the corresponding fixed locus. -/
private theorem fixedByUnramifiedTorusUnits_of_equivariant
    (φ : G ≅ G) (s : P.S ≅ P.S)
    (hs : P.i ≫ φ.hom = CommGroupScheme.groupHom s.hom ≫ P.i)
    {Y Y' : Type*} [MulAction (rationalPoints G_K) Y] [MulAction (rationalPoints G_K) Y']
    (W : Y → Y')
    (hW : ∀ (k : rationalPoints G_K) (z : Y),
      W (k • z) = rationalPoints.map ((GroupScheme.baseChange b).map φ.hom) k • W z)
    {z : Y} (hz : IsFixedByUnramifiedTorusUnits F P.i z) :
    IsFixedByUnramifiedTorusUnits F P.i (W z) := by
  let sK := (CommGroupScheme.baseChange b).mapIso s
  let iK := (GroupScheme.baseChange b).map P.i
  have hsK : iK ≫ (GroupScheme.baseChange b).map φ.hom =
      CommGroupScheme.groupHom sK.hom ≫ iK := by
    rw [← Functor.map_comp]
    exact (baseChange_groupHom_comp_of_factorization («K» := K) s.hom hs.symm).symm
  intro r hr
  let r' := rationalPoints.map (CommGroupScheme.groupHom sK.inv) r
  have hr' : r' ∈ characterValuationKernel (MaximalUnramified.valuation F)
      ((CommGroupScheme.baseChange b).obj P.S).toGrp :=
    IntegerValuation.map_mem_characterValuationKernel _ _ hr
  have hrr' : rationalPoints.map (CommGroupScheme.groupHom sK.hom) r' = r := by
    rw [show r' = rationalPoints.map (CommGroupScheme.groupHom sK.inv) r from rfl,
      ← rationalPoints.map_comp_apply]
    change rationalPoints.map (CommGroupScheme.groupHom (sK.inv ≫ sK.hom)) r = r
    rw [sK.inv_hom_id]
    change (r ≫ 𝟙 _) = r
    exact Category.comp_id r
  have hact := congrArg W (hz r' hr')
  change W (rationalPoints.map iK r' • z) = W z at hact
  rw [hW, ← rationalPoints.map_comp_apply, hsK, rationalPoints.map_comp_apply] at hact
  exact (congrArg (fun q => rationalPoints.map iK q • W z) hrr').symm.trans hact

/-- Compare the two lift maps after normalizing the downstairs chart and
transporting the upstairs building. -/
private theorem transportLiftedPoint
    (hP : P.SatisfiesApartmentAxioms) (θ : G ≅ G) (x x' : P.Apartment)
    (hθ : P.AutomorphismMapsPoint θ x x')
    {t' : P.UnramifiedComparisonTorus} (L' : t'.ApartmentLift) :
    P.AutomorphismMapsLiftedPoint θ x x' L L' := by
  obtain ⟨c, a, Φ, hΦ, hx⟩ := hθ
  let B := P.toValuationBuildingData
  let C := L.buildingData
  let C' := L'.buildingData
  obtain ⟨d, s, hs, a₀, Φ₀, h₀, hΦ₀⟩ := normalizeChart hP θ hΦ
  let φ := θ ≪≫ G.innerIso d
  let f := (GroupScheme.baseChange b).mapIso θ
  obtain ⟨g, e₀, he₀⟩ := (maximalSplitTorusConjugacy K G_K C'.isConnectedReductive).1
    C.S C'.S (C.i ≫ f.hom) C'.i (C.isMaximalSplitTorus.comp_iso f) C'.isMaximalSplitTorus
  let e := CommGroupScheme.isoOfGroupIso e₀
  have he : C.i ≫ (f ≪≫ (G_K).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ C'.i := by
    change C.i ≫ f.hom ≫ ((G_K).innerIso g).hom = _
    rw [← Category.assoc]
    exact he₀
  let U := C.buildingComparison C' e (f ≪≫ (G_K).innerIso g) he
  let dK := rationalExtend F K G d
  let W (z : C.ReducedBuilding) : C'.ReducedBuilding := dK • (g⁻¹ • U z)
  have hφK : (GroupScheme.baseChange b).map φ.hom = f.hom ≫ ((G_K).innerIso dK).hom := by
    change (GroupScheme.baseChange b).map (θ.hom ≫ (G.innerIso d).hom) =
      (GroupScheme.baseChange b).map θ.hom ≫ ((G_K).innerIso (rationalExtend F K G d)).hom
    rw [Functor.map_comp, baseChange_innerIso_hom, ← rationalExtend_eq_baseChangeBasePoint]
  have hW (k : rationalPoints G_K) (z : C.ReducedBuilding) :
      W (k • z) = rationalPoints.map ((GroupScheme.baseChange b).map φ.hom) k • W z := by
    change dK • (g⁻¹ • U (k • z)) =
      rationalPoints.map ((GroupScheme.baseChange b).map φ.hom) k • (dK • (g⁻¹ • U z))
    rw [C.buildingComparison_smul, hφK]
    simp only [Iso.trans_hom, ValuationBuildingData.map_comp_innerIso_apply, smul_smul]
    congr 1
    group
  let E (z : P.ReducedBuilding) : C'.ReducedBuilding := W (L.buildingMap (Φ₀.symm z))
  let ρ := rationalPoints.mapEquiv φ
  have h₀eq := ValuationBuildingData.isEquivariantBuildingIso_of_isChartIso
    (B₁ := B) (B₂ := B) ρ.surjective h₀
  have h₀inv (k : rationalPoints G) (z : P.ReducedBuilding) :
      Φ₀.symm (k • z) = ρ.symm k • Φ₀.symm z := by
    apply Φ₀.injective
    rw [Equiv.apply_symm_apply, h₀eq.2]
    change _ = ρ (ρ.symm k) • Φ₀ (Φ₀.symm z)
    rw [MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hE (k : rationalPoints G) (z : P.ReducedBuilding) :
      E (k • z) = rationalExtend F K G k • E z := by
    change W (L.buildingMap (Φ₀.symm (k • z))) = _
    rw [h₀inv, L.buildingMap_smul, hW, ← rationalExtend_map]
    exact congrArg (fun q => rationalExtend F K G q • E z) (ρ.apply_symm_apply k)
  have h₀ap (y : P.Apartment) : Φ₀ (P.apartmentMap y) = P.apartmentMap (a₀ y) := by
    simpa only [one_smul, map_one, mul_one] using h₀.map_smul_apartmentMap 1 y
  have h₀ap_inv (w : P.Apartment) : Φ₀.symm (P.apartmentMap w) = P.apartmentMap (a₀.symm w) := by
    apply Φ₀.injective
    rw [Equiv.apply_symm_apply, h₀ap, AffineEquiv.apply_symm_apply]
  obtain ⟨aL, haL⟩ := exists_affineLift L
  let aU := C.apartmentComparison C' e (f ≪≫ (G_K).innerIso g) he
  let aE := aU.toAffineMap.comp (aL.comp a₀.symm.toAffineMap)
  have hEap (w : P.Apartment) : E (P.apartmentMap w) = W (C.apartmentMap (L.e (a₀.symm w))) := by
    change W (L.buildingMap (Φ₀.symm (P.apartmentMap w))) = _
    rw [h₀ap_inv, L.buildingMap_apartmentMap]
  have hEa (w : P.Apartment) : E (P.apartmentMap w) = (dK * g⁻¹) • C'.apartmentMap (aE w) := by
    rw [hEap]
    change dK • (g⁻¹ • U (C.apartmentMap (L.e (a₀.symm w)))) =
      (dK * g⁻¹) • C'.apartmentMap (aU (aL (a₀.symm w)))
    rw [C.buildingComparison_apartmentMap, smul_smul, haL]
  have hEimage (w : P.Apartment) :
      ∃ w', E (P.apartmentMap w) = L'.buildingMap (P.apartmentMap w') := by
    let y := a₀.symm w
    let z := W (C.apartmentMap (L.e y))
    have hgal (σ : K ≃ₐ[F] K) :
        KPApartmentData.galoisQuotientAction F K t'.iT L'.apartment (L'.galoisStable y) σ z = z := by
      change KPApartmentData.galoisQuotientAction F K t'.iT L'.apartment (L'.galoisStable y) σ
          (dK • (g⁻¹ • U (C.apartmentMap (L.e y)))) = dK • (g⁻¹ • U (C.apartmentMap (L.e y)))
      rw [KPApartmentData.galoisQuotientAction_smul, rationalConjugate_rationalExtend]
      exact congrArg (dK • ·) (buildingComparison_galoisFixed L L' θ g e he y σ)
    have hunit : IsFixedByUnramifiedTorusUnits F P.i z :=
      fixedByUnramifiedTorusUnits_of_equivariant φ s hs W hW (L.apartmentMap_e_isFixedByUnramifiedTorusUnits y)
    obtain ⟨w', hw'⟩ := L'.exists_eq_apartmentMap_e y z hgal hunit
    refine ⟨w', ?_⟩
    rw [hEap, L'.buildingMap_apartmentMap]
    exact hw'
  obtain ⟨R, -, hR, -, -, -, -, -⟩ := chapterSevenBuildingAxioms F G P hP
  have hsame := eq_buildingMap_of_affine_chart L' ⟨R, hR⟩ E (dK * g⁻¹) aE hE hEa hEimage
  have hΦx : Φ₀ (P.apartmentMap x) = d • P.apartmentMap x' := by rw [hΦ₀, hx]
  have h := hsame (Φ₀ (P.apartmentMap x))
  change W (L.buildingMap (Φ₀.symm (Φ₀ (P.apartmentMap x)))) = _ at h
  rw [Equiv.symm_apply_apply, L.buildingMap_apartmentMap, hΦx, L'.buildingMap_smul,
    L'.buildingMap_apartmentMap] at h
  have h' : g⁻¹ • U (C.apartmentMap (L.e x)) = C'.apartmentMap (L'.e x') :=
    (MulAction.toPerm dK).injective h
  refine ⟨g, e, he, ?_⟩
  simpa only [smul_smul, mul_inv_cancel, one_smul] using congrArg (g • ·) h'

/-- Scalar extension respects point transport for every pair of unramified
apartment lifts. -/
theorem moyPrasadUnramifiedLiftTransport : MoyPrasadUnramifiedLiftTransportStatement.{u} := by
  intro F _ _ _ _ G _ P hP θ x x' hθ t t' L L'
  exact transportLiftedPoint L hP θ x x' hθ L'

end Langlands.Geometry.Building
