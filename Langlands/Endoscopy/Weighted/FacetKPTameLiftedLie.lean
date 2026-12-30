import Langlands.Endoscopy.Weighted.FacetKPTamePositive
import Langlands.Geometry.Building.KPMoyPrasadLieGradedActionProof
import Langlands.Geometry.Building.TameDescent.RamifiedLieLattice
import Langlands.Geometry.Building.TameDescent.TameLiftedFieldsProof
import Langlands.Geometry.Building.TameDescent.TameLiftedGroups
import Langlands.Geometry.Building.UnramifiedDepth.Finite.LieTower
import Langlands.GroupScheme.IntegralModel.SemilinearCoefficientDescent
import Langlands.GroupScheme.IntegralModel.SemilinearExtension
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent

/-! # Positive-depth Lie descent from the groups in apartment lifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Geometry.Building Langlands.LocalGalois.Separable
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj ValuativeRel NNReal Pointwise

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 40000

namespace LiftedLie

section Model

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G H : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G) (j : G ≅ H)

/-- The identity on the integral group realizes `j` with the new identification. -/
def transportIso : M.Iso (IntegralModel.retarget M j) j where
  iso := Iso.refl M.group
  generic_comm := by
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp,
      IntegralModel.retarget, Iso.trans_hom]

theorem transport_points {P : Subgroup (rationalPoints G)} (h : M.integralPoints = P) :
    (IntegralModel.retarget M j).integralPoints = P.map (rationalPoints.map j.hom) := by
  rw [IntegralModel.retarget_integralPoints, h]

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

theorem mem_transportModel (X : GenericLie R G) :
    GenericLie.map R j.hom X ∈ (IntegralModel.retarget M j).lieLattice ↔ X ∈ M.lieLattice := by
  constructor
  · intro hX
    have h := (transportIso M j).symm.toHom.map_lieLattice_le (Submodule.mem_map_of_mem hX)
    rw [Iso.symm_hom, ← GenericLie.map_comp, j.hom_inv_id, GenericLie.map_id] at h
    exact h
  · intro hX
    exact (transportIso M j).toHom.map_lieLattice_le (Submodule.mem_map_of_mem hX)

end Model

-- Use the same affine structure as `GenericLie.baseChangeMap_tower` on both towers.
attribute [local instance 2000] GenericLie.baseChange_isAffineHom

section Apartment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (B : KPBuildingDatum G) (hP : B.base.SatisfiesApartmentAxioms)
  (x : B.base.Apartment) (r : ℝ≥0)

/-- The smooth model used to compute the constructed Lie filtration on the apartment. -/
abbrev apartmentModel : IntegralModel ↥𝒪[F] F G :=
  B.base.moyPrasadModel moyPrasadModel hP (minimalCongruentCentralizerOrder F G B.base) x r

theorem apartmentModel_smooth :
    (apartmentModel B hP x r).baseChangeUnramified.IsSmooth := by
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  exact (apartmentModel B hP x r).isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F)
    (B.base.moyPrasadModel_isSmooth moyPrasadModel hP
      (minimalCongruentCentralizerOrder F G B.base) x r)

theorem apartmentModel_points :
    (apartmentModel B hP x r).baseChangeUnramified.integralPoints =
      B.base.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
        B.base.unramifiedApartmentLift.2.centralizer_isTorus
        (B.base.unramifiedApartmentLift.2.e x) r :=
  B.base.moyPrasadModel_unramifiedIntegralPoints moyPrasadModel hP
    (minimalCongruentCentralizerOrder F G B.base) x r

/-- Translate the apartment by `g`, then apply a generic isomorphism to the group over
its maximal unramified field. The differential of the first step cancels `Ad(g⁻¹)`. -/
theorem mem_at_translate (hL : (kpLieFiltration B hP).IsAdjointCompatible)
    (g : rationalPoints G) {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    [IsAffineHom H.X.hom] (j : baseChanged F (inertiaFixedField F) G ≅ H)
    (X : GenericLie 𝒪[F] G) :
    X ∈ (kpLieFiltration B hP).lieFiltrationOnBuilding hL (g • B.base.apartmentMap x) r ↔
      GenericLie.map (fixedFieldIntegers F) j.hom
        (GenericLie.baseChangeMap 𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X) ∈
      (IntegralModel.retarget (apartmentModel B hP x r).baseChangeUnramified
        ((baseChanged F (inertiaFixedField F) G).innerIso
          (rationalExtend F (inertiaFixedField F) G g) ≪≫ j)).lieLattice := by
  let K := inertiaFixedField F
  let A := ↥(fixedFieldIntegers F)
  let Y := GenericLie.adjoint 𝒪[F] g⁻¹ X
  have hY : GenericLie.map 𝒪[F] (G.innerIso g).hom Y = X := by
    unfold Y
    rw [GenericLie.map_innerIso, ← GenericLie.adjoint_mul, mul_inv_cancel, GenericLie.adjoint_one]
  have hc := GenericLie.baseChangeMap_target (K := K) 𝒪[F] A (G.innerIso g).hom Y
  rw [hY, baseChange_innerIso_hom, ← rationalExtend_eq_baseChangeBasePoint] at hc
  rw [lieFiltrationOnBuilding_smul_apartmentMap hL, lieFiltrationReal_coe]
  have hmem (M : Submodule 𝒪[F] (GenericLie 𝒪[F] G)) :
      X ∈ M.map (GenericLie.adjoint 𝒪[F] g) ↔ Y ∈ M := by
    constructor
    · rintro ⟨v, hv, heq⟩
      unfold Y
      rwa [← heq, ← GenericLie.adjoint_mul, inv_mul_cancel, GenericLie.adjoint_one]
    · intro h
      exact ⟨Y, h, by rw [GenericLie.map_innerIso] at hY; exact hY⟩
  rw [hmem]
  have hspan := moyPrasadLieSpan F G B.base moyPrasadModel
    Langlands.Geometry.Building.centralizerModel affineRootGroupModel minimalCongruentOrder hP
    (minimalCongruentCentralizerOrder F G B.base) x r
  change (apartmentModel B hP x r).lieLattice = (kpLieFiltration B hP).lieFiltration x r at hspan
  rw [← hspan, hc, ← GenericLie.map_comp]
  exact ((mem_transportModel (apartmentModel B hP x r).baseChangeUnramified
    ((baseChanged F K G).innerIso (rationalExtend F K G g) ≪≫ j)
    (GenericLie.baseChangeMap 𝒪[F] A K G Y)).trans
    ((apartmentModel B hP x r).baseChangeMap_mem_lieLattice_baseChangeUnramified_iff Y)).symm

private theorem mem_lower (hL : (kpLieFiltration B hP).IsAdjointCompatible)
    (g : rationalPoints G) (X : GenericLie 𝒪[F] G) :
    let K : Type u := inertiaFixedField F
    let i := (baseChanged F K G).innerIso (rationalExtend F K G g)
    let M := (apartmentModel B hP x r).baseChangeUnramified
    X ∈ (kpLieFiltration B hP).lieFiltrationOnBuilding hL (g • B.base.apartmentMap x) r ↔
      GenericLie.baseChangeMap 𝒪[F] (fixedFieldIntegers F) K G X ∈ (IntegralModel.retarget M i).lieLattice := by
  have hlower := mem_at_translate B hP x r hL g (Iso.refl _) X
  rw [Iso.refl_hom, GenericLie.map_id, Iso.trans_refl] at hlower
  exact hlower

end Apartment

section Towers

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

private theorem map_between_isos {L S : Type u} [Field L] [CommRing S] [Algebra S L]
    {P Q D : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom P.X.hom] [IsAffineHom Q.X.hom] [IsAffineHom D.X.hom]
    (i : P ≅ D) (j : Q ≅ D) {X : GenericLie S P} {Y : GenericLie S Q} {Z : GenericLie S D}
    (h : GenericLie.map S i.hom X = Z) (k : GenericLie.map S j.hom Y = Z) :
    GenericLie.map S (i ≪≫ j.symm).hom X = Y := by
  rw [Iso.trans_hom, Iso.symm_hom, GenericLie.map_comp, h, ← k, ← GenericLie.map_comp,
    Iso.hom_inv_id, GenericLie.map_id]

variable (F l K L : Type u) [Field F] [Field l] [Field K] [Field L]
  [Algebra F l] [Algebra F K] [Algebra F L] [Algebra l L] [Algebra K L]
  [IsScalarTower F l L] [IsScalarTower F K L]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  (R T A S : Type u) [CommRing R] [CommRing T] [CommRing A] [CommRing S]
  [Algebra R F] [Algebra T l] [Algebra A K] [Algebra S L]

set_option maxHeartbeats 850000 in
/-- Both iterated extensions are the direct extension to `L` in the tower coordinates. -/
theorem compare_extensions (X : GenericLie R G) :
    GenericLie.map S ((towerBaseChangeIso F l L G) ≪≫ (towerBaseChangeIso F K L G).symm).hom
      (GenericLie.baseChangeMap T S L (baseChanged F l G) (GenericLie.baseChangeMap R T l G X)) =
    GenericLie.baseChangeMap A S L (baseChanged F K G) (GenericLie.baseChangeMap R A K G X) :=
  map_between_isos (towerBaseChangeIso F l L G) (towerBaseChangeIso F K L G)
    (GenericLie.baseChangeMap_tower (l := l) G R T S X)
    (GenericLie.baseChangeMap_tower (l := K) G R A S X)

end Towers

private theorem reflect_models :
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E S : Type u) [Field E] [CommRing S] [IsDomain S] [Algebra S E] [IsFractionRing S E]
    [Algebra (inertiaFixedField F) E] [Algebra (fixedFieldIntegers F) S]
    [Algebra (fixedFieldIntegers F) E]
    [IsScalarTower (fixedFieldIntegers F) (inertiaFixedField F) E]
    [IsScalarTower (fixedFieldIntegers F) S E]
    [FiniteDimensional (inertiaFixedField F) E] [IsGalois (inertiaFixedField F) E]
    [IsCyclic (E ≃ₐ[inertiaFixedField F] E)]
    [Module.Finite (fixedFieldIntegers F) S] [Module.Projective (fixedFieldIntegers F) S]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    ¬ ringChar 𝓀[F] ∣ Nat.card (E ≃ₐ[inertiaFixedField F] E) →
    ∀ (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) G)
      (N : IntegralModel S E (baseChanged (inertiaFixedField F) E G)),
      M.IsSmooth → N.IsSmooth →
      ∀ {P : Subgroup (rationalPoints G)}
        {Q : Subgroup (rationalPoints (baseChanged (inertiaFixedField F) E G))},
      M.integralPoints = P → N.integralPoints = Q →
      (Q.comap (rationalExtend (inertiaFixedField F) E G) = P ∧
        ∀ σ : E ≃ₐ[inertiaFixedField F] E,
          Q.map (rationalConjugate (inertiaFixedField F) E G σ).toMonoidHom = Q) →
      ∀ X : GenericLie (fixedFieldIntegers F) G,
        GenericLie.baseChangeMap (fixedFieldIntegers F) S E G X ∈ N.lieLattice ↔
          X ∈ M.lieLattice := by
  intro F _ _ _ _ E S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _ ht M N hM hN P Q hP hQ h
  subst P Q
  exact MaximalUnramified.tameLieLatticeReflection F E S G ht M N hM hN h.1 h.2

section Reflection

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l] [Algebra F (inertiaFixedField l)]
  [IsScalarTower F l (inertiaFixedField l)] [Algebra (inertiaFixedField F) (inertiaFixedField l)]
  [IsScalarTower F (inertiaFixedField F) (inertiaFixedField l)]

set_option maxHeartbeats 800000 in
private theorem upper_compare
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (X : GenericLie 𝒪[F] G) :
    let K : Type u := inertiaFixedField F
    let L : Type u := inertiaFixedField l
    GenericLie.map (fixedFieldIntegers l)
        (towerBaseChangeIso F l L G ≪≫ (towerBaseChangeIso F K L G).symm).hom
        (GenericLie.baseChangeMap 𝒪[l] (fixedFieldIntegers l) L (baseChanged F l G)
          (GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X)) =
      GenericLie.baseChangeMap (fixedFieldIntegers F) (fixedFieldIntegers l) L (baseChanged F K G)
        (GenericLie.baseChangeMap 𝒪[F] (fixedFieldIntegers F) K G X) := by
  intro K L
  exact compare_extensions F l K L G 𝒪[F] 𝒪[l] (fixedFieldIntegers F) (fixedFieldIntegers l) X

set_option maxHeartbeats 800000 in
private theorem mem_upper_tower
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (C : KPBuildingDatum (baseChanged F l G))
    (hQ : C.base.SatisfiesApartmentAxioms) (hU : (kpLieFiltration C hQ).IsAdjointCompatible)
    (h : rationalPoints (baseChanged F l G)) (z : C.base.Apartment) (s : ℝ≥0)
    (X : GenericLie 𝒪[F] G) :
    let K : Type u := inertiaFixedField F
    let L : Type u := inertiaFixedField l
    let j := liftedTameIso F l K L G h
    let N := (apartmentModel C hQ z s).baseChangeUnramified
    GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X ∈
        (kpLieFiltration C hQ).lieFiltrationOnBuilding hU (h • C.base.apartmentMap z) s ↔
      GenericLie.map (fixedFieldIntegers l)
        (towerBaseChangeIso F l L G ≪≫ (towerBaseChangeIso F K L G).symm).hom
        (GenericLie.baseChangeMap 𝒪[l] (fixedFieldIntegers l) L (baseChanged F l G)
          (GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X)) ∈ (IntegralModel.retarget N j).lieLattice := by
  intro K L j N
  exact (mem_at_translate C hQ z s hU h
    (towerBaseChangeIso F l L G ≪≫ (towerBaseChangeIso F K L G).symm)
    (GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X))

set_option maxHeartbeats 800000 in
private theorem mem_upper
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (C : KPBuildingDatum (baseChanged F l G))
    (hQ : C.base.SatisfiesApartmentAxioms) (hU : (kpLieFiltration C hQ).IsAdjointCompatible)
    (h : rationalPoints (baseChanged F l G)) (z : C.base.Apartment) (s : ℝ≥0)
    (X : GenericLie 𝒪[F] G) :
    let K : Type u := inertiaFixedField F
    let L : Type u := inertiaFixedField l
    let j := liftedTameIso F l K L G h
    let N := (apartmentModel C hQ z s).baseChangeUnramified
    GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X ∈
        (kpLieFiltration C hQ).lieFiltrationOnBuilding hU (h • C.base.apartmentMap z) s ↔
      GenericLie.baseChangeMap (fixedFieldIntegers F) (fixedFieldIntegers l) L (baseChanged F K G)
        (GenericLie.baseChangeMap 𝒪[F] (fixedFieldIntegers F) K G X) ∈ (IntegralModel.retarget N j).lieLattice := by
  intro K L j N
  rw [← upper_compare (l := l) X]
  exact mem_upper_tower C hQ hU h z s X

variable
  [FiniteDimensional (inertiaFixedField F) (inertiaFixedField l)]
  [IsGalois (inertiaFixedField F) (inertiaFixedField l)]
  [IsCyclic (inertiaFixedField l ≃ₐ[inertiaFixedField F] inertiaFixedField l)]
  [Algebra (fixedFieldIntegers F) (fixedFieldIntegers l)]
  [Algebra (fixedFieldIntegers F) (inertiaFixedField l)]
  [IsScalarTower (fixedFieldIntegers F) (inertiaFixedField F) (inertiaFixedField l)]
  [IsScalarTower (fixedFieldIntegers F) (fixedFieldIntegers l) (inertiaFixedField l)]
  [Module.Finite (fixedFieldIntegers F) (fixedFieldIntegers l)]
  [Module.Projective (fixedFieldIntegers F) (fixedFieldIntegers l)]

set_option maxHeartbeats 1350000 in
/-- In the two chosen lifts, upper stability and the group preimage formula imply the
Lie preimage formula for the transported models at arbitrary nonnegative depths `r,s`. -/
theorem reflection
    (ht : ¬ ringChar 𝓀[F] ∣ Nat.card (inertiaFixedField l ≃ₐ[inertiaFixedField F] inertiaFixedField l))
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (B : KPBuildingDatum G) (C : KPBuildingDatum (baseChanged F l G))
    (hP : B.base.SatisfiesApartmentAxioms)
    (hQ : C.base.SatisfiesApartmentAxioms)
    (g : rationalPoints G) (x : B.base.Apartment)
    (h : rationalPoints (baseChanged F l G)) (z : C.base.Apartment) (r s : ℝ≥0)
    (hgroups :
      let K : Type u := inertiaFixedField F
      let L : Type u := inertiaFixedField l
      let a := B.base.unramifiedApartmentLift.2
      let b := C.base.unramifiedApartmentLift.2
      let M := (a.buildingData.minimalCongruentMoyPrasad a.centralizer_isTorus (a.e x) r).map
        (rationalPoints.map ((baseChanged F K G).innerIso (rationalExtend F K G g)).hom)
      let N := (b.buildingData.minimalCongruentMoyPrasad b.centralizer_isTorus (b.e z) s).map
        (rationalPoints.map (liftedTameIso F l K L G h).hom)
      N.comap (rationalExtend K L (baseChanged F K G)) = M ∧
        ∀ σ : L ≃ₐ[K] L,
          N.map (rationalConjugate K L (baseChanged F K G) σ).toMonoidHom = N) :
    let K : Type u := inertiaFixedField F
    let L : Type u := inertiaFixedField l
    let A := ↥(fixedFieldIntegers F)
    let S := ↥(fixedFieldIntegers l)
    let i := (baseChanged F K G).innerIso (rationalExtend F K G g)
    let j := liftedTameIso F l K L G h
    let M := (apartmentModel B hP x r).baseChangeUnramified
    let N := (apartmentModel C hQ z s).baseChangeUnramified
    ∀ Y : GenericLie A (baseChanged F K G),
      GenericLie.baseChangeMap A S L (baseChanged F K G) Y ∈ (IntegralModel.retarget N j).lieLattice ↔
        Y ∈ (IntegralModel.retarget M i).lieLattice := by
  intro K L A S i j M N
  let : Smooth (baseChanged F K G).X.hom :=
    (isConnectedReductive_baseChanged F K G B.base.isConnectedReductive).smooth
  have hM := transport_points M i (apartmentModel_points B hP x r)
  have hN := transport_points N j (apartmentModel_points C hQ z s)
  exact reflect_models F L S (baseChanged F K G) ht
    (IntegralModel.retarget M i) (IntegralModel.retarget N j)
    (IntegralModel.isSmooth_retarget M i (apartmentModel_smooth B hP x r))
    (IntegralModel.isSmooth_retarget N j (apartmentModel_smooth C hQ z s)) hM hN hgroups

end Reflection
end LiftedLie

set_option maxHeartbeats 1100000 in
/-- Positive-depth tame Lie descent follows from the group comparison
on the two maximal unramified extensions. -/
theorem kpLieTameDescentPositiveDepth_of_liftedGroups
    (hgroups : TameLiftedGroupsStatement.{u}) :
    KPLieTameDescentPositiveDepthStatement.{u} := by
  intro 𝔅 hV hU F _ _ _ _ l _ _ _ _ _ _ _ hval e he hp G _ hG ρ hρ emb hemb
    hP hL hQ hLl y r hr X
  obtain ⟨aFL, tFlL, aKL, tFKL, hfin, hgal, hcyc, aAS, aAL, tAKL, tASL, hmod, hproj,
    hdeg, hord⟩ := exists_tameLiftedFields F l hval e he hp
  let K : Type u := inertiaFixedField F
  let L : Type u := inertiaFixedField l
  have ht : ¬ ringChar 𝓀[F] ∣ Nat.card (L ≃ₐ[K] L) := by
    rwa [IsGalois.card_aut_eq_finrank K L, hdeg]
  let B := 𝔅.datum F G hG
  let C := 𝔅.datum l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)
  obtain ⟨g, x, rfl⟩ := (𝔅.buildingData F G hG).exists_smul_apartmentMap y
  obtain ⟨h, z, hz⟩ := (𝔅.baseChangeBuildingData F l G hG).exists_smul_apartmentMap
    (emb (g • B.base.apartmentMap x))
  let d : ℝ≥0 := ⟨r, hr.le⟩
  have hd : 0 < d := hr
  have hg := hgroups 𝔅 hV hU F l hval e he hp hdeg hord G hG ρ hρ emb hemb
    B.base.unramifiedApartmentLift.1 B.base.unramifiedApartmentLift.2
    C.base.unramifiedApartmentLift.1 C.base.unramifiedApartmentLift.2 g x h z hz.symm d hd
  have hmodels := LiftedLie.reflection ht B C hP hQ g x h z d (e * d) hg
    (GenericLie.baseChangeMap 𝒪[F] (fixedFieldIntegers F) K G X)
  have hlower := LiftedLie.mem_lower B hP x d hL g X
  have hupper := LiftedLie.mem_upper C hQ hLl h z (e * d) X
  have hLie := hlower.trans (hmodels.symm.trans hupper.symm)
  have hd' : ((e * d : ℝ≥0) : ℝ) = (e : ℝ) * r := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    rfl
  rw [hd', hz] at hLie
  exact hLie

end Langlands.Endoscopy.Weighted.Facet
