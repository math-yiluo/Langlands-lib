import Langlands.Geometry.Building.TameDescent.DepthMoyPrasadTransport
import Langlands.Geometry.Building.IntegerValuationVertexFixedLocus
import Langlands.Geometry.Building.ApartmentQuotientSegment
import Langlands.Geometry.Building.MaximalUnramifiedAffineWeylProof
import Langlands.Geometry.Building.AffineFacetFiniteVertices
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Stability of the ambient Moy–Prasad subgroup in fixed-point descent -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

set_option maxHeartbeats 1600000 in
/-- A supplied chart isomorphism along a based group isomorphism agrees with
the building comparison obtained by transporting the torus and root datum. -/
theorem isChartIso_eq_buildingComparison
    (B : BuildingData F G) (C : BuildingData F H)
    (e : B.S ≅ C.S) (g : G ≅ H)
    (hg : B.i ≫ g.hom = CommGroupScheme.groupHom e.hom ≫ C.i)
    {k : rationalPoints H} {a : B.Apartment ≃ᵃ[ℝ] C.Apartment}
    {Φ : B.ReducedBuilding ≃ C.ReducedBuilding}
    (hΦ : B.apartment.IsChartIso C.apartment (rationalPoints.map g.hom) k a Φ) :
    Φ = B.buildingComparison C e g hg := by
  let ψ := B.buildingComparison C e g hg
  let b := B.apartmentComparison C e g hg
  have hψ (s : rationalPoints G) (y : B.ReducedBuilding) :
      ψ (s • y) = rationalPoints.map g.hom s • ψ y :=
    B.buildingComparison_smul C e g hg s y
  have hΦ' (s : rationalPoints G) (y : B.ReducedBuilding) :
      Φ (s • y) = rationalPoints.map g.hom s • Φ y := by
    obtain ⟨t, x, rfl⟩ := B.exists_smul_apartmentMap y
    rw [← mul_smul, hΦ.map_smul_apartmentMap, hΦ.map_smul_apartmentMap,
      map_mul, mul_assoc, mul_smul]
  have hΦx (x : B.Apartment) : Φ (B.apartmentMap x) = k • C.apartmentMap (a x) := by
    simpa only [one_smul, map_one, one_mul] using hΦ.map_smul_apartmentMap 1 x
  have hψx (x : B.Apartment) : ψ (B.apartmentMap x) = C.apartmentMap (b x) :=
    B.buildingComparison_apartmentMap C e g hg x
  have hvert (x : B.Apartment) (hx : AffineRootSystem.IsVertex B.affineRoots x) :
      Φ (B.apartmentMap x) = ψ (B.apartmentMap x) := by
    apply ψ.symm.injective
    rw [Equiv.symm_apply_apply]
    apply vertex_fixed_of_commonApartments commonApartments F G B (B.isVertex_apartmentMap hx)
    intro s hs
    apply ψ.injective
    rw [hψ, Equiv.apply_symm_apply, ← hΦ', (B.mem_oneStabilizer.mp hs).2]
  have hseg (x y : B.Apartment) (hx : Φ (B.apartmentMap x) = ψ (B.apartmentMap x))
      (hy : Φ (B.apartmentMap y) = ψ (B.apartmentMap y)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      Φ (B.apartmentMap (AffineMap.lineMap x y t)) =
        ψ (B.apartmentMap (AffineMap.lineMap x y t)) := by
    rw [hΦx, hψx] at hx hy ⊢
    rw [a.apply_lineMap, b.apply_lineMap]
    exact C.apartment.smul_apartmentMap_lineMap_of_two_eq C.isConnectedReductive
      C.isMaximalSplitTorus k (a x) (a y) (b x) (b y) hx hy ht0 ht1
  ext y
  obtain ⟨s, x, rfl⟩ := B.exists_smul_apartmentMap y
  change Φ (s • B.apartmentMap x) = ψ (s • B.apartmentMap x)
  rw [hΦ', hψ]
  congr 1
  have hΨ := B.isAffineRootSystemWithRankZero_affineRoots (exists_order_eq_one F)
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : Fintype (relativeRoots B.i) := (B.isMaximalSplitTorus.1.1.finite_relativeRoots B.i).fintype
  let := RootTranslationMetric.normedAddCommGroup B.i
  let := RootTranslationMetric.normedSpace B.i
  have := RootTranslationMetric.finiteDimensional B.i
  let E : TranslationSpace B.i ≃ᵃ[ℝ] B.Apartment := AffineEquiv.vaddConst ℝ x
  let U : Set (TranslationSpace B.i) := {w | Φ (B.apartmentMap (E w)) = ψ (B.apartmentMap (E w))}
  have hU : Convex ℝ U := by
    rw [convex_iff_segment_subset]
    intro p hp q hq w hw
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hw
    change Φ (B.apartmentMap (E (AffineMap.lineMap p q t))) =
      ψ (B.apartmentMap (E (AffineMap.lineMap p q t)))
    rw [E.apply_lineMap]
    exact hseg (E p) (E q) hp hq ht0 ht1
  have hΨ' := hΨ.transport E.symm
  have hsub :
      (↑(AffineRootSystem.facetClosureVertexFinset hΨ' (E.symm x)) :
        Set (TranslationSpace B.i)) ⊆ U := by
    intro w hw
    rw [Finset.mem_coe, AffineRootSystem.mem_facetClosureVertexFinset] at hw
    exact hvert (E w) ((AffineRootSystem.isVertex_transportedRoots_iff E.symm B.affineRoots
      (E w)).mp (by simpa only [E.symm_apply_apply] using hw.2))
  have hx : E.symm x ∈ convexHull ℝ
      (↑(AffineRootSystem.facetClosureVertexFinset hΨ' (E.symm x)) :
        Set (TranslationSpace B.i)) := by
    rw [AffineRootSystem.convexHull_facetClosureVertexFinset hΨ']
    exact AffineRootSystem.mem_facetClosure_self _ _
  have h := convexHull_min hsub hU hx
  simpa only [U, Set.mem_ofPred_eq, E.apply_symm_apply] using h

private theorem cancel_torusInclusion (B : BuildingData F H)
    {S : CommGroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
    {f e : S ⟶ B.S}
    (h : CommGroupScheme.groupHom f ≫ B.i = CommGroupScheme.groupHom e ≫ B.i) :
    f = e := by
  let : Mono B.i.hom.hom := Over.mono_of_mono_left _
  apply CommGroupScheme.hom_ext_points
  intro T x
  apply (cancel_mono B.i.hom.hom).mp
  simpa only [Category.assoc, ← Grp.comp_hom_hom] using
    congrArg (fun q : S.toGrp ⟶ H => x ≫ q.hom.hom) h

/-- In the situation of the fixed-point apartment and torus of KP
Proposition 12.8.5, the pulled-back depth subgroup is stable. -/
def FixedPointMoyPrasadStabilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (H G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (Θ : Type u) [Group Θ] (θ : Θ →* Aut H) (c : G ⟶ H),
    IsFixedPointRepresentation θ c →
    ∀ (BG : BuildingData F G) (BH : BuildingData F H) (hZH : IsTorus BH.centralizer.Z)
      (ρ : Θ →* Equiv.Perm BH.ReducedBuilding),
      IsThetaBuildingAction F θ BH ρ →
    ∀ emb : BG.ReducedBuilding → BH.ReducedBuilding,
      IsFixedPointEmbedding BG BH c ρ emb →
    ∀ (h : rationalPoints H) (f₀ : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
      CommGroupScheme.groupHom f₀ ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ c →
      (∀ y : BG.Apartment, emb (BG.apartmentMap y) = h • BH.apartmentMap (a y)) →
    ∀ u : Θ → (BH.S ⟶ BH.S),
      (∀ t : Θ, CommGroupScheme.groupHom (u t) ≫ BH.i ≫ (H.innerIso h).hom =
        BH.i ≫ (H.innerIso h).hom ≫ (θ t).asIso.hom) →
    ∀ (f : characterLattice BG.S → DepthIndex) (x : BG.Apartment),
      let Y := (BH.depthMoyPrasad hZH (a x) (fun b => f (f₀ ≫ b))).map
        (MulAut.conj h).toMonoidHom
      ∀ t, Y.map (rationalPoints.map (θ t).asIso.hom) = Y

set_option maxHeartbeats 2400000 in
theorem fixedPointMoyPrasadStability : FixedPointMoyPrasadStabilityStatement.{u} := by
  intro F _ _ _ _ H G _ _ Θ _ θ c hc BG BH hZH ρ hρ emb hemb h f₀ a hf₀ ha u hu f x
  dsimp only
  intro t
  let V := BH.depthMoyPrasad hZH (a x) (fun b => f (f₀ ≫ b))
  change (V.map (MulAut.conj h).toMonoidHom).map (rationalPoints.map (θ t).asIso.hom) =
    V.map (MulAut.conj h).toMonoidHom
  let I := H.innerIso h
  let σ : Θ →* Aut H := (MulAut.conj (Aut.of I)⁻¹).toMonoidHom.comp θ
  have hσ (s : Θ) : (σ s).asIso.hom = I.hom ≫ (θ s).asIso.hom ≫ I.inv := by
    change (((Aut.of I)⁻¹ * θ s) * ((Aut.of I)⁻¹)⁻¹).asIso.hom = _
    rw [inv_inv, Aut.mul_asIso, Aut.mul_asIso, Iso.trans_hom, Iso.trans_hom,
      Aut.inv_asIso, Iso.symm_hom]
  have hi (s : Θ) : BH.i ≫ (σ s).asIso.hom = CommGroupScheme.groupHom (u s) ≫ BH.i := by
    have hs := congrArg (fun v : BH.S.toGrp ⟶ H => v ≫ I.inv) (hu s).symm
    change (BH.i ≫ I.hom ≫ (θ s).asIso.hom) ≫ I.inv =
      (CommGroupScheme.groupHom (u s) ≫ BH.i ≫ I.hom) ≫ I.inv at hs
    simpa only [hσ, Category.assoc, I.hom_inv_id, Category.comp_id] using hs
  have hInv (s : Θ) : u s ≫ u s⁻¹ = 𝟙 _ := by
    apply cancel_torusInclusion BH
    change (CommGroupScheme.groupHom (u s) ≫ CommGroupScheme.groupHom (u s⁻¹)) ≫ BH.i =
      𝟙 _ ≫ BH.i
    rw [Category.id_comp, Category.assoc, ← hi s⁻¹, ← Category.assoc, ← hi s,
      Category.assoc, map_inv, Aut.inv_asIso, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
  let e : BH.S ≅ BH.S :=
    { hom := u t
      inv := u t⁻¹
      hom_inv_id := hInv t
      inv_hom_id := by simpa only [inv_inv] using hInv t⁻¹ }
  have hcfix (s : Θ) : c ≫ (θ s).asIso.hom = c := by
    apply hom_ext_points
    intro T z
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact (hc.2 T (z ≫ c.hom.hom)).mp ⟨z, rfl⟩ s
  have hu₀ (s : Θ) : f₀ ≫ u s = f₀ := by
    apply cancel_torusInclusion BH
    apply (cancel_mono I.hom).mp
    change ((CommGroupScheme.groupHom f₀ ≫ CommGroupScheme.groupHom (u s)) ≫ BH.i) ≫ I.hom =
      (CommGroupScheme.groupHom f₀ ≫ BH.i) ≫ I.hom
    calc
      _ = CommGroupScheme.groupHom f₀ ≫
          (CommGroupScheme.groupHom (u s) ≫ BH.i ≫ I.hom) := by simp only [Category.assoc]
      _ = (CommGroupScheme.groupHom f₀ ≫ BH.i ≫ I.hom) ≫ (θ s).asIso.hom := by
        simp only [show I.hom = (H.innerIso h).hom from rfl, hu s, Category.assoc]
      _ = (CommGroupScheme.groupHom f₀ ≫ BH.i) ≫ I.hom := by
        rw [hf₀, Category.assoc, hcfix, ← hf₀, Category.assoc]
  have hnormMap :
      (MulAut.conj h⁻¹).toMonoidHom.comp
        ((rationalPoints.map (θ t).asIso.hom).comp (MulAut.conj h).toMonoidHom) =
      rationalPoints.map (σ t).asIso.hom := by
    ext z
    simp only [hσ, rationalPoints.map_comp_apply, MonoidHom.comp_apply]
    rw [rationalPoints_map_innerIso, rationalPoints_map_innerIso_inv]
  obtain ⟨k, b, hb⟩ := hρ t
  have hchart := ((KPApartmentData.IsChartIso.smul BH.apartment h).trans hb).trans
    (KPApartmentData.IsChartIso.smul BH.apartment h⁻¹)
  rw [hnormMap] at hchart
  let Ψ := (MulAction.toPerm h).trans (ρ t) |>.trans (MulAction.toPerm h⁻¹)
  have hcomp : Ψ = BH.buildingComparison BH e (σ t).asIso (hi t) :=
    isChartIso_eq_buildingComparison BH BH e (σ t).asIso (hi t) hchart
  have hfix : ρ t (h • BH.apartmentMap (a x)) = h • BH.apartmentMap (a x) := by
    rw [← ha]
    have hx : emb (BG.apartmentMap x) ∈ Set.range emb := ⟨_, rfl⟩
    rw [hemb.range_eq] at hx
    exact hx t
  have hapt : BH.apartmentComparison BH e (σ t).asIso (hi t) (a x) = a x := by
    apply BH.apartment.apartmentMap_injective BH.isConnectedReductive BH.isMaximalSplitTorus
    change BH.apartmentMap (BH.apartmentComparison BH e (σ t).asIso (hi t) (a x)) =
      BH.apartmentMap (a x)
    rw [← BH.buildingComparison_apartmentMap BH e (σ t).asIso (hi t), ← hcomp]
    change h⁻¹ • ρ t (h • BH.apartmentMap (a x)) = _
    rw [hfix, inv_smul_smul]
  have hstab : V.map (rationalPoints.map (σ t).asIso.hom) = V := by
    unfold V
    rw [BH.map_depthMoyPrasad_comparison BH e (σ t).asIso (hi t) hZH hZH _ _ _ rfl,
      hapt]
    intro b _
    rw [characterLattice.congr_apply, ← Category.assoc, show e.inv = u t⁻¹ from rfl, hu₀]
  have hcomm :
      (rationalPoints.map (θ t).asIso.hom).comp (MulAut.conj h).toMonoidHom =
        (MulAut.conj h).toMonoidHom.comp (rationalPoints.map (σ t).asIso.hom) := by
    ext z
    simp only [MonoidHom.comp_apply, ← rationalPoints_map_innerIso, ← rationalPoints.map_comp_apply]
    rw [hσ, Category.assoc, Category.assoc, I.inv_hom_id, Category.comp_id]
  rw [Subgroup.map_map, hcomm, ← Subgroup.map_map, hstab]

end Langlands.Geometry.Building.MaximalUnramified
