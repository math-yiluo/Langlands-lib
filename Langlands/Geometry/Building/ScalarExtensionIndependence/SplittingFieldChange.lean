import Langlands.Geometry.Building.ScalarExtensionIndependence.TowerDirection
import Langlands.Geometry.Building.ScalarExtensionIndependence.TowerFactorizationExplicit

/-! # Changing the splitting field of the quasi-split scalar extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

section SplittingFieldChange

variable {k ℓ K L : Type u} [Field k] [Field ℓ] [Field K] [Field L]
  [Algebra k ℓ] [Algebra k K] [Algebra k L] [Algebra ℓ K] [Algebra ℓ L] [Algebra K L]
  [IsScalarTower k ℓ K] [IsScalarTower k ℓ L] [IsScalarTower k K L] [IsScalarTower ℓ K L]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ]
  [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K]
  [FiniteDimensional k L] [IsGalois k L] [FiniteDimensional ℓ L] [IsGalois ℓ L]
  [FiniteDimensional K L] [IsGalois K L]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring)
  (P : GaloisCompatiblePinningData k K G)
  (B : IntegerValuationBuildingData v G)
  (hjP : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjcP : IsClosedSubgroup P.inclusion)
  (hTL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj P.torus).toGrp)
  (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  (a : C.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).toGrp)
  (ha : IsLargestSplitSubtorus a)
  (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion = C.i)

private instance splittingFieldChangeSourceSmooth : Smooth (baseChanged k ℓ G).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance
private instance splittingFieldChangeSourceFiniteType :
    LocallyOfFiniteType (baseChanged k ℓ G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

local notation "Q" => freshPinning P B hjP L hjcP hTL
local notation "C'" => pinnedSplitBuildingData hv hH P B hjP
local notation "hvℓ" => henselianExtensionValuation_surjective hv hH ℓ
local notation "hHℓ" => henselianExtensionValuation_henselian hv hH ℓ
local notation "θP" => quasiSplitFiniteSeparableExtension hv hH P B hjP hjcP C a ha hCa
local notation "θQ" => quasiSplitFiniteSeparableExtension (K := L) hv hH (Q) B hjP hjcP C a ha hCa
set_option quotPrecheck false
local notation "EP" => normalizedSplitChevalleyApartment hv hH P
local notation "EQ" => normalizedSplitChevalleyApartment hv hH (Q)
local notation "trP" => KPApartmentData.reducedBuildingTransportEquiv (torusTowerIso k ℓ K P.torus)
  (towerBaseChangeIso k ℓ K G).symm (towerBaseChangeIso_square k ℓ K P.inclusion) (EP)
local notation "trKL" => KPApartmentData.reducedBuildingTransportEquiv (torusTowerIso k K L (Q).torus)
  (towerBaseChangeIso k K L G).symm (towerBaseChangeIso_square k K L (Q).inclusion) (EQ)
local notation "trℓL" => KPApartmentData.reducedBuildingTransportEquiv (torusTowerIso k ℓ L (Q).torus)
  (towerBaseChangeIso k ℓ L G).symm (towerBaseChangeIso_square k ℓ L (Q).inclusion) (EQ)
local notation "ateP" => KPApartmentData.apartmentTransportEquiv (torusTowerIso k ℓ K P.torus)
  (towerBaseChangeIso k ℓ K G).symm (towerBaseChangeIso_square k ℓ K P.inclusion) (EP)
local notation "ateKL" => KPApartmentData.apartmentTransportEquiv (torusTowerIso k K L (Q).torus)
  (towerBaseChangeIso k K L G).symm (towerBaseChangeIso_square k K L (Q).inclusion) (EQ)
local notation "ateℓL" => KPApartmentData.apartmentTransportEquiv (torusTowerIso k ℓ L (Q).torus)
  (towerBaseChangeIso k ℓ L G).symm (towerBaseChangeIso_square k ℓ L (Q).inclusion) (EQ)
local notation "AP" => KPApartmentData.transport (torusTowerIso k ℓ K P.torus)
  (towerBaseChangeIso k ℓ K G).symm (towerBaseChangeIso_square k ℓ K P.inclusion) (EP)
local notation "AKL" => KPApartmentData.transport (torusTowerIso k K L (Q).torus)
  (towerBaseChangeIso k K L G).symm (towerBaseChangeIso_square k K L (Q).inclusion) (EQ)
local notation "AℓL" => KPApartmentData.transport (torusTowerIso k ℓ L (Q).torus)
  (towerBaseChangeIso k ℓ L G).symm (towerBaseChangeIso_square k ℓ L (Q).inclusion) (EQ)

omit [IsScalarTower ℓ K L] in
/-- The ramification indices of `K/ℓ` and `L/K` multiply to that of `L/ℓ`. -/
theorem henselianRamificationIndex_mul_tower :
    henselianRamificationIndex hvℓ hHℓ K *
        henselianRamificationIndex (henselianExtensionValuation_surjective hv hH K)
          (henselianExtensionValuation_henselian hv hH K) L =
      henselianRamificationIndex hvℓ hHℓ L := by
  have h1 := henselianRamificationIndex_tower hv hH ℓ K
  have h2 := henselianRamificationIndex_tower hv hH K L
  have h3 := henselianRamificationIndex_tower hv hH ℓ L
  have hpos : 0 < henselianRamificationIndex hv hH ℓ := (henselianRamificationIndex_spec hv hH ℓ).1
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← h3, h2, h1]
  ring

/-- A rational point mapped along an isomorphism and back is unchanged. -/
theorem rationalPoints_map_inv_map_hom {G₁ G₂ : GroupScheme (Spec (CommRingCat.of k))}
    (e₀ : G₁ ≅ G₂) (x : rationalPoints G₁) :
    rationalPoints.map e₀.inv (rationalPoints.map e₀.hom x) = x := by
  change (x ≫ e₀.hom.hom.hom) ≫ e₀.inv.hom.hom = x
  simp only [Category.assoc, ← Grp.comp_hom_hom, e₀.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

set_option maxHeartbeats 1600000 in
/-- **Changing the splitting field.** The quasi-split scalar extension built through a finite
Galois splitting field `K` with a pinning `P` agrees with the one built through a larger finite
Galois field `L` with the fresh pinning of the same torus. -/
theorem quasiSplitFiniteSeparableExtension_embedding_eq_freshPinning (x : B.ReducedBuilding) :
    (θP).embedding x = (θQ).embedding x := by
  have hSplitK : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus).toGrp :=
    P.isSplitTorus_baseChange
  have : IsAffineHom (C').S.toGrp.X.hom := (hjcP.baseChange (algebraBaseMap k K)).isAffineHom
  have ha' : IsLargestSplitSubtorus (𝟙 (C').S.toGrp) := isLargestSplitSubtorus_id hSplitK
  have hCa' : 𝟙 (C').S.toGrp ≫ (GroupScheme.baseChange (algebraBaseMap k K)).map (Q).inclusion =
      (C').i := Category.id_comp _
  have : Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion).hom.hom.left := by
    let : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap k K)).map
      P.inclusion).hom.hom.left := hjcP.baseChange (algebraBaseMap k K)
    infer_instance
  have : Mono ((GroupScheme.baseChange (algebraBaseMap k L)).map (Q).inclusion).hom.hom.left := by
    let : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap k L)).map
      (Q).inclusion).hom.hom.left := hjcP.baseChange (algebraBaseMap k L)
    infer_instance
  have := towerIteratedInclusion_mono (ℓ := ℓ) (K := K) P hjcP
  have := towerIteratedInclusion_mono (ℓ := ℓ) (K := L) (Q) hjcP
  have := towerIteratedInclusion_mono (ℓ := K) (K := L) (Q) hjcP
  obtain ⟨HP, βP, hPeq, hPch, hPfix, hPv, hPcomp⟩ :=
    quasiSplitFiniteSeparableExtension_factorization' hv hH P B hjP hjcP C a ha hCa
  obtain ⟨HQ, βQ, hQeq, hQch, hQfix, hQv, hQcomp⟩ :=
    quasiSplitFiniteSeparableExtension_factorization' (K := L) hv hH (Q) B hjP hjcP C a ha hCa
  obtain ⟨J, βJ, hJeq, hJch, hJfix, hJv, hJcomp⟩ :=
    quasiSplitFiniteSeparableExtension_factorization' (ℓ := K) (K := L) hv hH (Q) B hjP hjcP (C')
      (𝟙 _) ha' hCa'
  have h1a := quasiSplitFiniteSeparableExtension_embedding_eq_pinned hv hH P B hjP hjcP hTL
    (𝟙 _) ha' hCa'
  have hjt := baseChange_represents hv hH (Q) B hjP C a ha hCa
  have hjcQ : IsClosedSubgroup (Q).inclusion := hjcP
  have hjct : IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map (Q).inclusion) :=
    hjcQ.baseChange (algebraBaseMap k ℓ)
  have hkey' : (fun y => (trℓL) ((trKL).symm (J ((trP).symm (HP y))))) = ⇑HQ := by
    refine eq_of_isGaloisScalarExtension_of_torus_eq hvℓ hHℓ ((Q).baseChangeTower ℓ) C
      (GaloisCompatiblePinningData.baseChangeTower_torus ℓ (Q))
      (GaloisCompatiblePinningData.baseChangeTower_inclusion_heq ℓ (Q)) hjt hjct
      (henselianExtensionValuation hv hH L) (henselianExtensionValuation_normalized_tower hv hH ℓ L)
      (AℓL) _ _ ?inj ?gse1 HQ.injective ?gse2
    case inj =>
      exact fun y z h => HP.injective ((trP).symm.injective (J.injective ((trKL).symm.injective
        ((trℓL).injective h))))
    case gse2 => exact ⟨torusCentralizerFactor_comp C.i hjt, hQeq, βQ, hQch, hQv, hQfix⟩
    case gse1 =>
      obtain ⟨cP, hcP⟩ : ∃ c, c = C.chevalleyPoint hvℓ hHℓ (P.baseChangeTower ℓ)
          (baseChangeTower_represents hv hH P B hjP C a ha hCa)
          (baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjcP) := ⟨_, rfl⟩
      have hβPc : βP cP = (ateP) (normalizedSplitChevalleyOrigin hv hH P) := by
        apply towerTransport_apartmentMap_injective hv hH P (ℓ := ℓ)
        rw [← hPch, hcP, ← quasiSplitFiniteSeparableExtension_chevalleyPoint hv hH P B hjP hjcP C a ha hCa,
          hPcomp, B.pinnedGaloisBuildingExtension_origin hv hH P hjP hjcP,
          KPApartmentData.reducedBuildingTransportEquiv_apartmentMap]
      have hβJo : βJ (normalizedSplitChevalleyOrigin hv hH P) = (ateKL)
          (B.pinnedApartmentExtension hv hH (Q) hjP hjcP (B.chevalleyPoint hv hH P hjP hjcP)) := by
        apply towerTransport_apartmentMap_injective hv hH (Q) (ℓ := K)
        have h2 := hJcomp (B.apartmentMap (B.chevalleyPoint hv hH P hjP hjcP))
        rw [h1a, B.pinnedGaloisBuildingExtension_origin hv hH P hjP hjcP,
          B.pinnedGaloisBuildingExtension_apartment hv hH (Q) hjP hjcP,
          KPApartmentData.reducedBuildingTransportEquiv_apartmentMap] at h2
        exact (hJch _).symm.trans h2
      have hbase : (ateℓL) ((ateKL).symm (βJ ((ateP).symm (βP cP)))) = (ateℓL)
          (B.pinnedApartmentExtension hv hH (Q) hjP hjcP (B.chevalleyPoint hv hH P hjP hjcP)) := by
        rw [hβPc, Equiv.symm_apply_apply, hβJo, Equiv.symm_apply_apply]
      have hfix : ∀ σ : L ≃ₐ[ℓ] L, RootFunctionFamily.galoisAction ℓ L
          ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj (Q).torus) (baseChanged k ℓ G) σ
          ((ateℓL) ((ateKL).symm (βJ ((ateP).symm (βP cP))))).val =
          ((ateℓL) ((ateKL).symm (βJ ((ateP).symm (βP cP))))).val := by
        intro σ
        rw [hbase, KPApartmentData.apartmentTransportEquiv_val,
          RootFunctionFamily.galoisAction_tower_fixed_iff]
        exact pinnedApartmentExtension_galoisFixed hv hH (Q) B hjP hjcP _ (σ.restrictScalars k)
      have hsQ : CommGroupScheme.groupHom
          (Additive.ofMul (torusCentralizerFactor C.i hjt) :
            C.S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj (Q).torus) ≫
          (GroupScheme.baseChange (algebraBaseMap k ℓ)).map (Q).inclusion = C.i :=
        torusCentralizerFactor_comp C.i hjt
      have hTQ := towerTorus_isSplitTorus (ℓ := ℓ) (Q)
      have hαeq : ∀ y, (ateℓL) ((ateKL).symm (βJ ((ateP).symm (βP y)))) =
          C.splitApartmentExtension
            (T := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj (Q).torus)
            ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map (Q).inclusion)
            (Additive.ofMul (torusCentralizerFactor C.i hjt) :
              C.S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj (Q).torus)
            hsQ hTQ (AℓL) cP ((ateℓL) ((ateKL).symm (βJ ((ateP).symm (βP cP)))))
            (henselianRamificationIndex hvℓ hHℓ L : ℝ) y := by
        have hsJ0 : torusCentralizerFactor (C').i
            (baseChange_represents hv hH (Q) B hjP (C') (𝟙 _) ha' hCa') = 𝟙 _ := by
          apply Grp.hom_ext
          apply Over.OverMorphism.ext
          apply (cancel_mono ((GroupScheme.baseChange (algebraBaseMap k K)).map
            P.inclusion).hom.hom.left).mp
          have h := congrArg (fun q => q.hom.hom.left) (torusCentralizerFactor_comp (C').i
            (baseChange_represents hv hH (Q) B hjP (C') (𝟙 _) ha' hCa'))
          exact h.trans (Category.id_comp _).symm
        have hsJ : (Additive.ofMul (torusCentralizerFactor (C').i
              (baseChange_represents hv hH (Q) B hjP (C') (𝟙 _) ha' hCa')) :
              (C').S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k K)).obj (Q).torus) = 𝟙 _ := by
          rw [hsJ0]
          rfl
        have hLv : ∀ w : V C.S,
            (ateℓL) ((ateKL).symm (βJ ((ateP).symm (βP ((rootAnnihilator C.i).mkQ w +ᵥ cP))))) =
              (rootAnnihilator ((GroupScheme.baseChange (algebraBaseMap ℓ L)).map
                  ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map (Q).inclusion))).mkQ
                ((henselianRamificationIndex hvℓ hHℓ L : ℝ) • scalarExtensionDirection L
                  (Additive.ofMul (torusCentralizerFactor C.i hjt) :
                    C.S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj (Q).torus) w) +ᵥ
              (ateℓL) ((ateKL).symm (βJ ((ateP).symm (βP cP)))) := by
          intro w
          rw [hPv, KPApartmentData.apartmentTransportEquiv_symm_vadd]
          erw [hJv]
          rw [KPApartmentData.apartmentTransportEquiv_symm_vadd,
            KPApartmentData.apartmentTransportEquiv_mk_vadd]
          erw [scalarExtensionDirection_tower_smul k ℓ K L P.torus _ _ hsJ _ _ _
            (henselianRamificationIndex_mul_tower hv hH (ℓ := ℓ) (K := K) (L := L)) w]
          all_goals rfl
        intro y
        obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y -ᵥ cP)
        have hy : y = (rootAnnihilator C.i).mkQ w +ᵥ cP := by
          rw [show (rootAnnihilator C.i).mkQ w = y -ᵥ cP from hw, vsub_vadd]
        rw [hy, hLv, IntegerValuationBuildingData.splitApartmentExtension_mk_vadd,
          IntegerValuationBuildingData.splitApartmentExtension_origin]
      have hequiv : ∀ (g : rationalPoints (baseChanged k ℓ G)) (y : C.ReducedBuilding),
          (trℓL) ((trKL).symm (J ((trP).symm (HP (g • y))))) =
            rationalExtend ℓ L (baseChanged k ℓ G) g •
              (trℓL) ((trKL).symm (J ((trP).symm (HP y)))) := by
        intro g y
        have s1 : (trP).symm (HP (g • y)) =
            fieldEmbeddingSectionHom k ℓ K G g • (trP).symm (HP y) := by
          rw [hPeq, KPApartmentData.reducedBuildingTransportEquiv_symm_smul, Iso.symm_inv,
            rationalPoints_map_towerBaseChangeIso_rationalExtend]
        have s2 : (trKL).symm (J (fieldEmbeddingSectionHom k ℓ K G g • (trP).symm (HP y))) =
            fieldEmbeddingSectionHom k ℓ L G g • (trKL).symm (J ((trP).symm (HP y))) := by
          rw [hJeq, KPApartmentData.reducedBuildingTransportEquiv_symm_smul, Iso.symm_inv,
            rationalPoints_map_towerBaseChangeIso_rationalExtend, ← MonoidHom.comp_apply,
            fieldEmbeddingSectionHom_comp]
        have s3 : ∀ z, (trℓL) (fieldEmbeddingSectionHom k ℓ L G g • z) =
            rationalExtend ℓ L (baseChanged k ℓ G) g • (trℓL) z := by
          intro z
          rw [KPApartmentData.reducedBuildingTransportEquiv_smul, Iso.symm_hom,
            ← rationalPoints_map_towerBaseChangeIso_rationalExtend k ℓ L G g,
            rationalPoints_map_inv_map_hom]
        rw [s1, s2, s3]
      have hch : ∀ y : C.Apartment, (trℓL) ((trKL).symm (J ((trP).symm (HP (C.apartmentMap y))))) =
          (AℓL).apartmentMap ((ateℓL) ((ateKL).symm (βJ ((ateP).symm (βP y))))) := by
        intro y
        rw [hPch, KPApartmentData.reducedBuildingTransportEquiv_symm_apartmentMap]
        rw [show J ((EP).apartmentMap ((ateP).symm (βP y))) =
            (AKL).apartmentMap (βJ ((ateP).symm (βP y))) from hJch _]
        rw [KPApartmentData.reducedBuildingTransportEquiv_symm_apartmentMap,
          KPApartmentData.reducedBuildingTransportEquiv_apartmentMap]
      refine ⟨hsQ, hequiv, C.splitApartmentExtension
          (T := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj (Q).torus)
          ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map (Q).inclusion)
          (Additive.ofMul (torusCentralizerFactor C.i hjt) :
            C.S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj (Q).torus)
          hsQ hTQ (AℓL) cP ((ateℓL) ((ateKL).symm (βJ ((ateP).symm (βP cP)))))
          (henselianRamificationIndex hvℓ hHℓ L : ℝ), fun y => ?_,
        IntegerValuationBuildingData.splitApartmentExtension_mk_vadd _ _ _ _ _ _ _ _ _,
        IntegerValuationBuildingData.splitApartmentExtension_galoisFixed _ _ _ _ _ _ _ _ _ hfix⟩
      rw [← hαeq]
      exact hch y
  have hkey : ∀ y, (trℓL) ((trKL).symm (J ((trP).symm (HP y)))) = HQ y := fun y =>
    congrFun hkey' y
  apply HQ.injective
  rw [hQcomp x, ← hkey, hPcomp x, Equiv.symm_apply_apply, ← h1a x, hJcomp x,
    Equiv.symm_apply_apply]

end SplittingFieldChange

end Langlands.Geometry.Building
