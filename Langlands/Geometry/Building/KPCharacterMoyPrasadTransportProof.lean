import Langlands.Geometry.Building.KPCharacterMoyPrasadTransport
import Langlands.Geometry.Building.KPCharacterMoyPrasadDescentProof
import Langlands.Geometry.Building.ChamberIwahoriProof
import Langlands.GroupScheme.Rational.RootGeneratedWeylRepresentatives

/-! # Transport of the geometric-character Moy–Prasad groups between KP realizations -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel NNReal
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

open UnramifiedBuildingDescent

section Lift

variable {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)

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

end Lift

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

/-- The conjugation matching the two upstairs tori carries the lift of a point of
the apartment of `P` to a Galois-fixed point of the reduced building of a lift for `P'`. -/
private theorem buildingComparison_galoisFixed
    {P P' : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    {t' : P'.UnramifiedComparisonTorus} (L' : t'.ApartmentLift)
    (θ : G ≅ G) (g : rationalPoints G_K) (e : L.buildingData.S ≅ L'.buildingData.S)
    (he : L.buildingData.i ≫ ((GroupScheme.baseChange b).mapIso θ ≪≫ (G_K).innerIso g).hom =
      CommGroupScheme.groupHom e.hom ≫ L'.buildingData.i)
    (y : P.Apartment) (y' : P'.Apartment) (σ : K ≃ₐ[F] K) :
    KPApartmentData.galoisQuotientAction F K t'.iT L'.apartment (L'.galoisStable y') σ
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
  have hf : t.upstairsInclusion ≫ f.hom =
      CommGroupScheme.groupHom (Iso.refl t.upstairsTorus).hom ≫ jK := by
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
    (L'.galoisStable y') z z' hz hz' σ

/-- An equivariant map for an automorphism carrying one split torus onto another
carries the fixed locus of the unramified units of the first torus into the fixed
locus of those of the second. -/
private theorem fixedByUnramifiedTorusUnits_of_equivariant
    {P P' : ParahoricBuildingData G}
    (φ : G ≅ G) (s : P.S ≅ P'.S)
    (hs : P.i ≫ φ.hom = CommGroupScheme.groupHom s.hom ≫ P'.i)
    {Y Y' : Type*} [MulAction (rationalPoints G_K) Y] [MulAction (rationalPoints G_K) Y']
    (W : Y → Y')
    (hW : ∀ (k : rationalPoints G_K) (z : Y),
      W (k • z) = rationalPoints.map ((GroupScheme.baseChange b).map φ.hom) k • W z)
    {z : Y} (hz : IsFixedByUnramifiedTorusUnits F P.i z) :
    IsFixedByUnramifiedTorusUnits F P'.i (W z) := by
  let sK := (CommGroupScheme.baseChange b).mapIso s
  let iK := (GroupScheme.baseChange b).map P.i
  let iK' := (GroupScheme.baseChange b).map P'.i
  have hsK : iK ≫ (GroupScheme.baseChange b).map φ.hom =
      CommGroupScheme.groupHom sK.hom ≫ iK' := by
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
  exact (congrArg (fun q => rationalPoints.map iK' q • W z) hrr').symm.trans hact

/-- **Lifted transport.** Let `φ` be an automorphism of `G` carrying the split torus of `P`
onto that of `P'`, and let `Φ₀` be a `φ`-equivariant bijection of reduced buildings that is
given on the standard apartments by an affine isomorphism `a₀`. Then the scalar extension of
`φ` carries the lift of `x` in a special apartment for `P` to the lift of `a₀ x` in a special
apartment for `P'`. -/
private theorem transferLiftedPoint
    {P P' : ParahoricBuildingData G} (hP' : P'.SatisfiesApartmentAxioms) (φ : G ≅ G)
    (s : P.S ≅ P'.S) (hs : P.i ≫ φ.hom = CommGroupScheme.groupHom s.hom ≫ P'.i)
    (a₀ : P.Apartment ≃ᵃ[ℝ] P'.Apartment) (Φ₀ : P.ReducedBuilding ≃ P'.ReducedBuilding)
    (hΦsmul : ∀ (k : rationalPoints G) (z : P.ReducedBuilding),
      Φ₀ (k • z) = rationalPoints.map φ.hom k • Φ₀ z)
    (hΦap : ∀ y, Φ₀ (P.apartmentMap y) = P'.apartmentMap (a₀ y))
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    {t' : P'.UnramifiedComparisonTorus} (L' : t'.ApartmentLift) (x : P.Apartment) :
    L.buildingData.AutomorphismMapsPoint L'.buildingData
      ((GroupScheme.baseChange b).mapIso φ) (L.e x) (L'.e (a₀ x)) := by
  let C := L.buildingData
  let C' := L'.buildingData
  let f := (GroupScheme.baseChange b).mapIso φ
  obtain ⟨g, e₀, he₀⟩ := (maximalSplitTorusConjugacy K G_K C'.isConnectedReductive).1
    C.S C'.S (C.i ≫ f.hom) C'.i (C.isMaximalSplitTorus.comp_iso f) C'.isMaximalSplitTorus
  let e := CommGroupScheme.isoOfGroupIso e₀
  have he : C.i ≫ (f ≪≫ (G_K).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ C'.i := by
    change C.i ≫ f.hom ≫ ((G_K).innerIso g).hom = _
    rw [← Category.assoc]
    exact he₀
  let U := C.buildingComparison C' e (f ≪≫ (G_K).innerIso g) he
  let W (z : C.ReducedBuilding) : C'.ReducedBuilding := g⁻¹ • U z
  have hW (k : rationalPoints G_K) (z : C.ReducedBuilding) :
      W (k • z) = rationalPoints.map ((GroupScheme.baseChange b).map φ.hom) k • W z := by
    change g⁻¹ • U (k • z) =
      rationalPoints.map ((GroupScheme.baseChange b).map φ.hom) k • (g⁻¹ • U z)
    rw [C.buildingComparison_smul]
    simp only [Iso.trans_hom, ValuationBuildingData.map_comp_innerIso_apply, smul_smul]
    congr 1
    group
    rfl
  let E (z : P'.ReducedBuilding) : C'.ReducedBuilding := W (L.buildingMap (Φ₀.symm z))
  let ρ := rationalPoints.mapEquiv φ
  have h₀inv (k : rationalPoints G) (z : P'.ReducedBuilding) :
      Φ₀.symm (k • z) = ρ.symm k • Φ₀.symm z := by
    apply Φ₀.injective
    rw [Equiv.apply_symm_apply, hΦsmul]
    change _ = ρ (ρ.symm k) • Φ₀ (Φ₀.symm z)
    rw [MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hE (k : rationalPoints G) (z : P'.ReducedBuilding) :
      E (k • z) = rationalExtend F K G k • E z := by
    change W (L.buildingMap (Φ₀.symm (k • z))) = _
    rw [h₀inv, L.buildingMap_smul, hW, ← rationalExtend_map]
    exact congrArg (fun q => rationalExtend F K G q • E z) (ρ.apply_symm_apply k)
  have h₀ap_inv (w : P'.Apartment) :
      Φ₀.symm (P'.apartmentMap w) = P.apartmentMap (a₀.symm w) := by
    apply Φ₀.injective
    rw [Equiv.apply_symm_apply, hΦap, AffineEquiv.apply_symm_apply]
  obtain ⟨aL, haL⟩ := exists_affineLift L
  let aU := C.apartmentComparison C' e (f ≪≫ (G_K).innerIso g) he
  let aE := aU.toAffineMap.comp (aL.comp a₀.symm.toAffineMap)
  have hEap (w : P'.Apartment) :
      E (P'.apartmentMap w) = W (C.apartmentMap (L.e (a₀.symm w))) := by
    change W (L.buildingMap (Φ₀.symm (P'.apartmentMap w))) = _
    rw [h₀ap_inv, L.buildingMap_apartmentMap]
  have hEa (w : P'.Apartment) : E (P'.apartmentMap w) = g⁻¹ • C'.apartmentMap (aE w) := by
    rw [hEap]
    change g⁻¹ • U (C.apartmentMap (L.e (a₀.symm w))) =
      g⁻¹ • C'.apartmentMap (aU (aL (a₀.symm w)))
    rw [C.buildingComparison_apartmentMap, haL]
  have hEimage (w : P'.Apartment) :
      ∃ w', E (P'.apartmentMap w) = L'.buildingMap (P'.apartmentMap w') := by
    let y := a₀.symm w
    let z := W (C.apartmentMap (L.e y))
    have hgal (σ : K ≃ₐ[F] K) :
        KPApartmentData.galoisQuotientAction F K t'.iT L'.apartment (L'.galoisStable w) σ z =
          z :=
      buildingComparison_galoisFixed L L' φ g e he y w σ
    have hunit : IsFixedByUnramifiedTorusUnits F P'.i z :=
      fixedByUnramifiedTorusUnits_of_equivariant φ s hs W hW
        (L.apartmentMap_e_isFixedByUnramifiedTorusUnits y)
    obtain ⟨w', hw'⟩ := L'.exists_eq_apartmentMap_e w z hgal hunit
    refine ⟨w', ?_⟩
    rw [hEap, L'.buildingMap_apartmentMap]
    exact hw'
  obtain ⟨R, -, hR, -, -, -, -, -⟩ := chapterSevenBuildingAxioms F G P' hP'
  have hsame := eq_buildingMap_of_affine_chart L' ⟨R, hR⟩ E g⁻¹ aE hE hEa hEimage
  have h := hsame (P'.apartmentMap (a₀ x))
  rw [hEap, AffineEquiv.symm_apply_apply, L'.buildingMap_apartmentMap] at h
  refine ⟨g, e, he, ?_⟩
  change U (C.apartmentMap (L.e x)) = g • C'.apartmentMap (L'.e (a₀ x))
  rw [← h]
  exact (smul_inv_smul g _).symm

/-- An automorphism relating two apartment points carries the upstairs character group at
the first point onto the one at the second. -/
private theorem map_moyPrasad_of_automorphismMapsPoint
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    (B B' : MaximalUnramified.BuildingData F H) (f : H ≅ H)
    (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)
    {x : B.Apartment} {x' : B'.Apartment} (h : B.AutomorphismMapsPoint B' f x x') (r : ℝ≥0) :
    (B.moyPrasad hT x r).map (rationalPoints.map f.hom) = B'.moyPrasad hT' x' r := by
  obtain ⟨g, e, he, hx⟩ := h
  have hm := B.map_characterMoyPrasad_comparison B' e (f ≪≫ H.innerIso g) he hT hT' x r
  have hy : B'.apartmentMap x' =
      g⁻¹ • B'.apartmentMap (B.apartmentComparison B' e (f ≪≫ H.innerIso g) he x) := by
    rw [← B.buildingComparison_apartmentMap B' e (f ≪≫ H.innerIso g) he x, hx, inv_smul_smul]
  have heq := (MaximalUnramified.localMoyPrasadGroupProperties F H B' hT').2.1.1 g⁻¹ _ x' hy r
  rw [← heq, ← hm, Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun k => ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Iso.trans_hom,
    ValuationBuildingData.map_comp_innerIso_apply]
  group

omit [IsAffineHom G.X.hom] in
/-- Pulling back along `G(F) → G(F^ur)` commutes with transport by an automorphism. -/
private theorem map_comap_rationalExtend (φ : G ≅ G)
    (U : Subgroup (rationalPoints G_K)) :
    (U.comap (rationalExtend F K G)).map (rationalPoints.map φ.hom) =
      (U.map (rationalPoints.map ((GroupScheme.baseChange b).map φ.hom))).comap
        (rationalExtend F K G) := by
  let ρ := rationalPoints.mapEquiv φ
  let ρK := rationalPoints.mapEquiv ((GroupScheme.baseChange b).mapIso φ)
  ext k
  constructor
  · rintro ⟨k₀, hk₀, rfl⟩
    exact ⟨rationalExtend F K G k₀, hk₀, by rw [rationalExtend_map]⟩
  · rintro ⟨u, hu, huk⟩
    refine ⟨ρ.symm k, ?_, ρ.apply_symm_apply k⟩
    have hk : rationalExtend F K G (ρ.symm k) = u := by
      apply ρK.injective
      change rationalPoints.map ((GroupScheme.baseChange b).map φ.hom)
          (rationalExtend F K G (ρ.symm k)) =
        rationalPoints.map ((GroupScheme.baseChange b).map φ.hom) u
      rw [← rationalExtend_map, huk]
      exact congrArg (rationalExtend F K G) (ρ.apply_symm_apply k)
    change rationalExtend F K G (ρ.symm k) ∈ U
    rw [hk]
    exact hu

namespace ParahoricBuildingData

/-- Transport of the character groups at the points of the standard apartment. -/
private theorem map_characterMoyPrasad_apartmentMap
    {P P' : ParahoricBuildingData G} (hP : P.SatisfiesApartmentAxioms)
    (hP' : P'.SatisfiesApartmentAxioms) (φ : G ≅ G)
    (s : P.S ≅ P'.S) (hs : P.i ≫ φ.hom = CommGroupScheme.groupHom s.hom ≫ P'.i)
    (a₀ : P.Apartment ≃ᵃ[ℝ] P'.Apartment) (Φ₀ : P.ReducedBuilding ≃ P'.ReducedBuilding)
    (hΦsmul : ∀ (k : rationalPoints G) (z : P.ReducedBuilding),
      Φ₀ (k • z) = rationalPoints.map φ.hom k • Φ₀ z)
    (hΦap : ∀ y, Φ₀ (P.apartmentMap y) = P'.apartmentMap (a₀ y)) (x : P.Apartment) (r : ℝ≥0) :
    (P.characterMoyPrasad hP (P.apartmentMap x) r).map (rationalPoints.map φ.hom) =
      P'.characterMoyPrasad hP' (P'.apartmentMap (a₀ x)) r := by
  let L := P.unramifiedApartmentLift.2
  let L' := P'.unramifiedApartmentLift.2
  have hK := map_moyPrasad_of_automorphismMapsPoint L.buildingData L'.buildingData _
    L.centralizer_isTorus L'.centralizer_isTorus
    (transferLiftedPoint hP' φ s hs a₀ Φ₀ hΦsmul hΦap L L' x) r
  rw [P.characterMoyPrasad_apartmentMap, P'.characterMoyPrasad_apartmentMap,
    ← L.comap_characterMoyPrasad_eq hP, ← L'.comap_characterMoyPrasad_eq hP', ← hK,
    map_comap_rationalExtend]
  rfl

/-- Transport of the character groups at all points of the reduced building. -/
private theorem map_characterMoyPrasad_transfer
    {P P' : ParahoricBuildingData G} (hP : P.SatisfiesApartmentAxioms)
    (hP' : P'.SatisfiesApartmentAxioms) (φ : G ≅ G)
    (s : P.S ≅ P'.S) (hs : P.i ≫ φ.hom = CommGroupScheme.groupHom s.hom ≫ P'.i)
    (a₀ : P.Apartment ≃ᵃ[ℝ] P'.Apartment) (Φ₀ : P.ReducedBuilding ≃ P'.ReducedBuilding)
    (hΦsmul : ∀ (k : rationalPoints G) (z : P.ReducedBuilding),
      Φ₀ (k • z) = rationalPoints.map φ.hom k • Φ₀ z)
    (hΦap : ∀ y, Φ₀ (P.apartmentMap y) = P'.apartmentMap (a₀ y))
    (y : P.ReducedBuilding) (r : ℝ≥0) :
    (P.characterMoyPrasad hP y r).map (rationalPoints.map φ.hom) =
      P'.characterMoyPrasad hP' (Φ₀ y) r := by
  obtain ⟨g, x, rfl⟩ := P.exists_smul_apartmentMap y
  rw [P.characterMoyPrasad_smul, hΦsmul, hΦap, P'.characterMoyPrasad_smul,
    ← map_characterMoyPrasad_apartmentMap hP hP' φ s hs a₀ Φ₀ hΦsmul hΦap x r,
    Subgroup.map_map, Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun k => ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]

end ParahoricBuildingData

open ValuationBuildingData in
/-- **Canonical transport between KP realizations.** The unique `θ`-admissible map is the
transfer of the standard apartments followed by a translation; the character groups are
transported by the scalar extension argument on special apartments over `F^ur`. -/
theorem characterMoyPrasadTransport : CharacterMoyPrasadTransportStatement.{u} := by
  intro F _ _ _ _ G _ P P' hP hP' θ
  let B := P.toValuationBuildingData
  let B' := P'.toValuationBuildingData
  obtain ⟨d, s, hs, t, ht⟩ := B.exists_transfer_of_isIso B' θ.hom
  have hθ : Function.Surjective (rationalPoints.map (θ.hom ≫ (G.innerIso d).hom)) :=
    (rationalPoints.mapEquiv (asIso θ.hom ≪≫ G.innerIso d)).surjective
  let : Smooth G.X.hom := P'.isConnectedReductive.smooth
  let R : RelativeRootReflectionData B'.i :=
    RelativeRootReflectionData.ofOppositeFactorPairs P'.i
      P'.isMaximalSplitTorus.isSplitSubtorus.1 P'.hasOppositeFactorPairs
  have huniq : ∀ Ψ : P.ReducedBuilding → P'.ReducedBuilding,
      IsAdmissibleMap B B' θ.hom Ψ → Ψ = fun y => d⁻¹ • t.reducedBuildingEquiv y :=
    fun Ψ hΨ => eq_transport_of_isAdmissibleMap t hs ht hθ R hΨ
  refine ⟨⟨_, isAdmissibleMap_transport t hs ht, huniq⟩, fun Ψ hΨ => ?_⟩
  obtain rfl := huniq Ψ hΨ
  refine ⟨(MulAction.bijective d⁻¹).comp t.reducedBuildingEquiv.bijective, fun y r => ?_⟩
  let φ := θ ≪≫ G.innerIso d
  have hmain (y : P.ReducedBuilding) (r : ℝ≥0) :
      (P.characterMoyPrasad hP y r).map (rationalPoints.map φ.hom) =
        P'.characterMoyPrasad hP' (t.reducedBuildingEquiv y) r :=
    ParahoricBuildingData.map_characterMoyPrasad_transfer hP hP' φ s hs t.e
      t.reducedBuildingEquiv t.reducedBuildingEquiv_smul t.reducedBuildingEquiv_apartmentMap y r
  have hθφ : rationalPoints.map θ.hom =
      (MulAut.conj d⁻¹).toMonoidHom.comp (rationalPoints.map φ.hom) := by
    refine MonoidHom.ext fun k => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, φ,
      Iso.trans_hom, map_comp_innerIso_apply]
    group
  have hgrp (r : ℝ≥0) : (P.characterMoyPrasad hP y r).map (rationalPoints.map θ.hom) =
      P'.characterMoyPrasad hP' (d⁻¹ • t.reducedBuildingEquiv y) r := by
    rw [hθφ, ← Subgroup.map_map, hmain, P'.characterMoyPrasad_smul]
  refine ⟨hgrp r, ?_⟩
  simp only [ParahoricBuildingData.characterMoyPrasadPlus, Subgroup.map_iSup, hgrp]

end Langlands.Geometry.Building
