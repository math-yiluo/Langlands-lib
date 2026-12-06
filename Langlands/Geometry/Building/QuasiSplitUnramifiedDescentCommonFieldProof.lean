import Langlands.Geometry.Building.QuasiSplitUnramifiedDescentCompatibilityStatement
import Langlands.Geometry.Building.Admissible.AdaptedUpstairsFixedPoint
import Langlands.Geometry.Building.QuasiSplitSplitLiftComparison
import Langlands.Geometry.Building.UnramifiedDescentCommonLift
import Langlands.Geometry.Building.UnramifiedDescentCommonNormalization
import Langlands.Geometry.Building.DescentTorusComparisons
import Langlands.FieldTheory.GaloisFiniteEnlargement

/-! # Compatibility of quasi-split scalar extension with unramified descent -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.FieldTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

private instance affineExtension {F M : Type u} [Field F] [Field M] [Algebra F M]
    {J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom J.X.hom] :
    IsAffineHom (baseChanged F M J).X.hom := by
  change IsAffineHom (Limits.pullback.snd J.X.hom (algebraBaseMap F M))
  infer_instance

private instance smoothExtension {F M : Type u} [Field F] [Field M] [Algebra F M]
    {J : GroupScheme (Spec (CommRingCat.of F))} [Smooth J.X.hom] :
    Smooth (baseChanged F M J).X.hom := by
  change Smooth (Limits.pullback.snd J.X.hom (algebraBaseMap F M))
  infer_instance

private instance finiteTypeExtension {F M : Type u} [Field F] [Field M] [Algebra F M]
    {J : GroupScheme (Spec (CommRingCat.of F))} [LocallyOfFiniteType J.X.hom] :
    LocallyOfFiniteType (baseChanged F M J).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd J.X.hom (algebraBaseMap F M))
  infer_instance

private theorem mono_of_closed {F : Type u} [Field F]
    {J H : GroupScheme (Spec (CommRingCat.of F))} {f : J ⟶ H}
    (hf : IsClosedSubgroup f) : Mono f.hom.hom.left := by
  let : IsClosedImmersion f.hom.hom.left := hf
  infer_instance

private theorem order_add {F : Type u} [Field F]
    (w : Valuation F (WithZero (Multiplicative ℤ))) (x y : Fˣ) :
    IntegerValuation.order w (x * y) = IntegerValuation.order w x + IntegerValuation.order w y := by
  simp only [IntegerValuation.order, map_mul, toAdd_mul, Int.cast_add]

private theorem order_nontrivial {F : Type u} [Field F]
    {w : Valuation F (WithZero (Multiplicative ℤ))} (hw : Function.Surjective w) :
    ∃ t : Fˣ, IntegerValuation.order w t ≠ 0 := by
  obtain ⟨t, ht⟩ := IntegerValuationBuildingData.exists_order_one_of_surjective hw
  exact ⟨t, ht ▸ one_ne_zero⟩

private theorem split_opposite {F : Type u} [Field F]
    {J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom J.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ J}
    (hJ : IsConnectedReductive J) (hs : IsSplitTorus T.toGrp) (hm : IsMaximalTorus j) :
    RelativeRoot.HasOppositeFactorPairs j := by
  let : Smooth J.X.hom := hJ.smooth
  let : Mono j.hom.hom.left := mono_of_closed hm.2.1
  exact (RelativeRoot.hasRankOneFactorization_iff_hasOppositeFactorPairs j hs).mp
    (rootRankOneFactorization F J hJ T j (hm.isMaximalSplitTorus hs))

private theorem stable_of_power {F E : Type u} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    {J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom J.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ J}
    [Mono ((GroupScheme.baseChange (algebraBaseMap F E)).map j).hom.hom.left]
    {v : Valuation F (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (w : Valuation E (WithZero (Multiplicative ℤ)))
    (hw : Function.Surjective w) {r : ℕ} (hr : 0 < r)
    (hp : ∀ x : F, w (algebraMap F E x) = v x ^ r)
    (hJ : IsConnectedReductive (baseChanged F E J))
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (hm : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F E)).map j))
    (A : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F E)).map j) (IntegerValuation.order w)) :
    KPApartmentData.GaloisStable F E j A := by
  refine KPApartmentData.galoisStable_of_isSplitTorus F E j hJ hs hm (order_add w) ?_ A
  intro σ t
  have h := integerValuation_invariant_of_henselian v hv hH w hw
    (integerValuation_isEquiv_of_pow v (w.comap (algebraMap F E)) hr hp) σ (t : E)
  rw [IntegerValuation.order, IntegerValuation.orderUnits_toAdd, IntegerValuation.order,
    IntegerValuation.orderUnits_toAdd]
  exact congrArg (fun y => ((-WithZero.log y : ℤ) : ℝ)) h

set_option maxHeartbeats 2300000 in
/-- The quasi-split scalar extension commutes with the two unramified descent
embeddings and the specified based comparison over the upper field. -/
theorem quasiSplitUnramifiedDescentCompatibility :
    QuasiSplitUnramifiedDescentCompatibilityStatement.{u} := by
  intro k ℓ K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    K₀ _ _ _ _ _ _ _ _
    K₁ _ _ _ _ _ _ _ _
    G _ _ _ _ _ _ _ _
    v hv hH vK hvK hHK hKk hLℓ
    B P hj hjc C a ha hCa BK CL dK dL
    aK haK hBKa fK hfK αK hαK hdK hfixK
    aL haL hCLa fL hfL αL hαL hdL hfixL
    PK hjPK hjcPK CL' aU haU hCaU τ hτ x
  let : Algebra k K₁ := Algebra.compHom K₁ (algebraMap k K)
  let : IsScalarTower k K K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra ℓ K₁ := Algebra.compHom K₁ (algebraMap ℓ L)
  let : IsScalarTower ℓ L K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower k L K₁ := IsScalarTower.of_algebraMap_eq fun y => by
    change algebraMap K K₁ (algebraMap k K y) = algebraMap L K₁ (algebraMap k L y)
    rw [IsScalarTower.algebraMap_apply k K L, ← IsScalarTower.algebraMap_apply K L K₁]
  let : IsScalarTower k ℓ K₁ := IsScalarTower.of_algebraMap_eq fun y => by
    change algebraMap k K₁ y = algebraMap L K₁ (algebraMap ℓ L (algebraMap k ℓ y))
    rw [← IsScalarTower.algebraMap_apply k ℓ L, ← IsScalarTower.algebraMap_apply k L K₁]
  obtain ⟨E, hField, hAlgk, hAlgℓ, hAlgK, hAlg₀, hAlg₁, htK, ht₀, htK₁, htℓ, htℓ₀, htℓ₁,
    hGal, hFin⟩ := exists_galois_finite_enlargement k ℓ K K₀ K₁
  let : Field E := hField
  let : Algebra k E := hAlgk
  let : Algebra ℓ E := hAlgℓ
  let : Algebra K E := hAlgK
  let : Algebra K₀ E := hAlg₀
  let : Algebra K₁ E := hAlg₁
  let : IsScalarTower k K E := htK
  let : IsScalarTower k K₀ E := ht₀
  let : IsScalarTower K K₁ E := htK₁
  let : IsScalarTower k ℓ E := htℓ
  let : IsScalarTower ℓ K₀ E := htℓ₀
  let : IsScalarTower ℓ K₁ E := htℓ₁
  let : IsGalois k E := hGal
  let : FiniteDimensional K E := hFin
  let : Algebra L E := Algebra.compHom E (algebraMap L K₁)
  let : IsScalarTower L K₁ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower k K₁ E := IsScalarTower.of_algebraMap_eq fun y => by
    rw [IsScalarTower.algebraMap_apply k K E, IsScalarTower.algebraMap_apply k K K₁,
      ← IsScalarTower.algebraMap_apply K K₁ E]
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun y => by
    change algebraMap K E y = algebraMap K₁ E (algebraMap L K₁ (algebraMap K L y))
    rw [← IsScalarTower.algebraMap_apply K L K₁, ← IsScalarTower.algebraMap_apply K K₁ E]
  let : IsScalarTower ℓ L E := IsScalarTower.of_algebraMap_eq fun y => by
    change algebraMap ℓ E y = algebraMap K₁ E (algebraMap L K₁ (algebraMap ℓ L y))
    rw [← IsScalarTower.algebraMap_apply ℓ L K₁, ← IsScalarTower.algebraMap_apply ℓ K₁ E]
  let : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq fun y => by
    change algebraMap k E y = algebraMap K₁ E (algebraMap L K₁ (algebraMap k L y))
    rw [← IsScalarTower.algebraMap_apply k L K₁, ← IsScalarTower.algebraMap_apply k K₁ E]
  let : IsGalois ℓ E := IsGalois.tower_top_of_isGalois k ℓ E
  let : IsGalois K E := IsGalois.tower_top_of_isGalois k K E
  let : IsGalois L E := IsGalois.tower_top_of_isGalois k L E
  let : FiniteDimensional L E := FiniteDimensional.right K L E
  let vℓ := henselianExtensionValuation hv hH ℓ
  let vL := henselianExtensionValuation hvK hHK L
  let hvℓ := henselianExtensionValuation_surjective hv hH ℓ
  let hvL := henselianExtensionValuation_surjective hvK hHK L
  let hHℓ := henselianExtensionValuation_henselian hv hH ℓ
  let hHL := henselianExtensionValuation_henselian hvK hHK L
  let w := henselianExtensionValuation hvK hHK E
  let rK := henselianRamificationIndex hvK hHK E
  let rL := henselianRamificationIndex hvL hHL E
  have hwL : henselianExtensionValuation hvL hHL E = w :=
    henselianExtensionValuation_normalized_tower hvK hHK L E
  have hposK : 0 < rK := (henselianRamificationIndex_spec hvK hHK E).1
  have hposL : 0 < rL := (henselianRamificationIndex_spec hvL hHL E).1
  have hpowK (y : K) : w (algebraMap K E y) = vK y ^ rK :=
    henselianExtensionValuation_algebraMap hvK hHK E y
  have hpowL (y : L) : w (algebraMap L E y) = vL y ^ rL :=
    hwL ▸ henselianExtensionValuation_algebraMap hvL hHL E y
  have hpowk := valuation_power_restrict w hKk hpowK
  have hpowℓ := valuation_power_restrict w hLℓ hpowL
  obtain ⟨n₀, hn₀, hpow₀, hrK₀⟩ :=
    exists_power_of_henselianExtensionValuation (F := K₀) hv hH w hposK hpowk
  obtain ⟨n₀ℓ, _, hpow₀ℓ, hrL₀⟩ :=
    exists_power_of_henselianExtensionValuation (F := K₀) hvℓ hHℓ w hposL hpowℓ
  have hv₀ := henselianExtensionValuation_normalized_tower hv hH ℓ K₀
  have hn₀eq := valuation_power_exponent_eq (henselianExtensionValuation_surjective hv hH K₀)
    w hpow₀ (hv₀ ▸ hpow₀ℓ)
  rw [← hn₀eq] at hrL₀
  obtain ⟨n₁, hn₁, hpow₁, hrK₁⟩ :=
    exists_power_of_henselianExtensionValuation (F := K₁) hvK hHK w hposK hpowK
  obtain ⟨n₁L, _, hpow₁L, hrL₁⟩ :=
    exists_power_of_henselianExtensionValuation (F := K₁) hvL hHL w hposL hpowL
  have hv₁ := henselianExtensionValuation_normalized_tower hvK hHK L K₁
  have hn₁eq := valuation_power_exponent_eq (henselianExtensionValuation_surjective hvK hHK K₁)
    w hpow₁ (hv₁ ▸ hpow₁L)
  rw [← hn₁eq] at hrL₁
  let Gℓ := baseChanged k ℓ G
  let GK := baseChanged k K G
  let GℓL := baseChanged ℓ L Gℓ
  let GKL := baseChanged K L GK
  let T := P.torus
  let j := P.inclusion
  let Tℓ := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T
  let TK := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T
  let jℓ : Tℓ.toGrp ⟶ Gℓ := (GroupScheme.baseChange (algebraBaseMap k ℓ)).map j
  let jK : TK.toGrp ⟶ GK := (GroupScheme.baseChange (algebraBaseMap k K)).map j
  let TL := (CommGroupScheme.baseChange (algebraBaseMap ℓ L)).obj Tℓ
  let jL : TL.toGrp ⟶ GℓL := (GroupScheme.baseChange (algebraBaseMap ℓ L)).map jℓ
  let TU := (CommGroupScheme.baseChange (algebraBaseMap K L)).obj PK.torus
  let jU : TU.toGrp ⟶ GKL := (GroupScheme.baseChange (algebraBaseMap K L)).map PK.inclusion
  let jE := (GroupScheme.baseChange (algebraBaseMap k E)).map j
  let jℓE := (GroupScheme.baseChange (algebraBaseMap ℓ E)).map jℓ
  let jKE := (GroupScheme.baseChange (algebraBaseMap K E)).map jK
  let jLE := (GroupScheme.baseChange (algebraBaseMap L E)).map jL
  let jPE := (GroupScheme.baseChange (algebraBaseMap K E)).map PK.inclusion
  let jUE := (GroupScheme.baseChange (algebraBaseMap L E)).map jU
  have hjℓ := baseChangeTower_represents hv hH P B hj C a ha hCa
  have hjcℓ : IsClosedSubgroup jℓ := hjc.baseChange _
  have hjcK : IsClosedSubgroup jK := hjc.baseChange _
  have hjcL : IsClosedSubgroup jL := hjcℓ.baseChange _
  have hjcU : IsClosedSubgroup jU := hjcPK.baseChange _
  let : IsAffineHom T.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType T.toGrp.X.hom := hjc.locallyOfFiniteType
  let : IsAffineHom Tℓ.toGrp.X.hom := hjcℓ.isAffineHom
  let : LocallyOfFiniteType Tℓ.toGrp.X.hom := hjcℓ.locallyOfFiniteType
  let : IsAffineHom TK.toGrp.X.hom := hjcK.isAffineHom
  let : LocallyOfFiniteType TK.toGrp.X.hom := hjcK.locallyOfFiniteType
  let : IsAffineHom TL.toGrp.X.hom := hjcL.isAffineHom
  let : LocallyOfFiniteType TL.toGrp.X.hom := hjcL.locallyOfFiniteType
  obtain ⟨hjK, hsaK⟩ := baseChange_represents_with_factor
    B.isMaximalSplitTorus.isSplitSubtorus.1 hj aK haK hBKa
  obtain ⟨hjL, hsaL⟩ := baseChange_represents_with_factor
    C.isMaximalSplitTorus.isSplitSubtorus.1 hjℓ aL haL hCLa
  obtain ⟨hjU, _⟩ := baseChange_represents_with_factor
    BK.isMaximalSplitTorus.isSplitSubtorus.1 hjPK aU haU hCaU
  have : Mono jE.hom.hom.left := mono_of_closed (hjc.baseChange (algebraBaseMap k E))
  have : Mono jℓE.hom.hom.left := mono_of_closed (hjcℓ.baseChange (algebraBaseMap ℓ E))
  have : Mono jKE.hom.hom.left := mono_of_closed (hjcK.baseChange (algebraBaseMap K E))
  have : Mono jLE.hom.hom.left := mono_of_closed (hjcL.baseChange (algebraBaseMap L E))
  have : Mono jPE.hom.hom.left := mono_of_closed (hjcPK.baseChange (algebraBaseMap K E))
  have : Mono jUE.hom.hom.left := mono_of_closed (hjcU.baseChange (algebraBaseMap L E))
  have : Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K₀)).map jℓ).hom.hom.left :=
    mono_of_closed (hjcℓ.baseChange (algebraBaseMap ℓ K₀))
  have : Mono ((GroupScheme.baseChange (algebraBaseMap L K₁)).map jU).hom.hom.left :=
    mono_of_closed (hjcU.baseChange (algebraBaseMap L K₁))
  let tK := torusTowerIso k K E T
  let pK := (towerBaseChangeIso k K E G).symm
  let sqK := towerBaseChangeIso_square k K E j
  let tℓ := torusTowerIso k ℓ E T
  let pℓ := (towerBaseChangeIso k ℓ E G).symm
  let sqℓ := towerBaseChangeIso_square k ℓ E j
  let tL := torusTowerIso ℓ L E Tℓ
  let pL := (towerBaseChangeIso ℓ L E Gℓ).symm
  let sqL := towerBaseChangeIso_square ℓ L E jℓ
  let tU := torusTowerIso K L E PK.torus
  let pU := (towerBaseChangeIso K L E GK).symm
  let sqU := towerBaseChangeIso_square K L E PK.inclusion
  let qK : PK.torus ≅ TK := centralizerRepresentativeIso (j := PK.inclusion) (j' := jK) BK.i hjPK hjK
  let gK := Iso.refl GK
  have sqRep : PK.inclusion ≫ gK.hom = CommGroupScheme.groupHom qK.hom ≫ jK :=
    (Category.comp_id _).trans
      (centralizerRepresentativeIso_comp (j := PK.inclusion) (j' := jK) BK.i hjPK hjK).symm
  let qKE := (CommGroupScheme.baseChange (algebraBaseMap K E)).mapIso qK
  let gKE := (GroupScheme.baseChange (algebraBaseMap K E)).mapIso gK
  let sqKE := scalarExtension_baseChange_square (E := E) qK gK sqRep
  let sqKi := torusTransport_inverse_square tK pK sqK
  obtain ⟨hsE, hmE⟩ := splitMaximalTorus_direct K₀ E
    P.pinning.isConnectedReductive P.isSplitTorus_baseChange P.isMaximalTorus_baseChange
  obtain ⟨hsℓE, hmℓE⟩ := splitMaximalTorus_transport tℓ pℓ sqℓ hsE hmE
  obtain ⟨hsKE, hmKE⟩ := splitMaximalTorus_transport tK pK sqK hsE hmE
  obtain ⟨hsLE, hmLE⟩ := splitMaximalTorus_transport tL pL sqL hsℓE hmℓE
  obtain ⟨hsPE, hmPE⟩ := splitMaximalTorus_direct K₁ E
    PK.pinning.isConnectedReductive PK.isSplitTorus_baseChange PK.isMaximalTorus_baseChange
  obtain ⟨hsUE, hmUE⟩ := splitMaximalTorus_transport tU pU sqU hsPE hmPE
  have := (hsE.finite_relativeRoots jE).to_subtype
  have := (hsℓE.finite_relativeRoots jℓE).to_subtype
  have := (hsKE.finite_relativeRoots jKE).to_subtype
  have := (hsLE.finite_relativeRoots jLE).to_subtype
  have := (hsPE.finite_relativeRoots jPE).to_subtype
  have := (hsUE.finite_relativeRoots jUE).to_subtype
  have hGE := connectedReductiveFieldExtensionStatement k E G B.isConnectedReductive
  have hGℓE := connectedReductiveFieldExtensionStatement ℓ E Gℓ C.isConnectedReductive
  have hGKE := connectedReductiveFieldExtensionStatement K E GK BK.isConnectedReductive
  have hGLE := connectedReductiveFieldExtensionStatement L E GℓL CL.isConnectedReductive
  have hT : IsTorus T.toGrp := IsTorus.of_baseChange (K := E) hsE.isTorus
  have hTK : IsTorus TK.toGrp := hT.baseChange
  have hTℓ : IsTorus Tℓ.toGrp := hT.baseChange
  have hTL : IsTorus TL.toGrp := hTℓ.baseChange
  have hPK : IsTorus PK.torus.toGrp := IsTorus.of_baseChange (K := E) hsPE.isTorus
  have hTU : IsTorus TU.toGrp := hPK.baseChange
  let P' := BK.normalizedCentralizerChart hvK hHK hPK hjPK hjcPK hsPE
  let AP := P'.apartment
  let Pmap := P'.embedding
  have hPmap := P'.isGaloisScalarExtension
  let A := AP.transport (qKE ≪≫ tK.symm) (gKE ≪≫ pK.symm)
    (torusTransport_composition_square qKE gKE sqKE tK.symm pK.symm sqKi)
  let Aℓ := A.transport tℓ pℓ sqℓ
  let AK := A.transport tK pK sqK
  let AL := Aℓ.transport tL pL sqL
  let AU := AP.transport tU pU sqU
  let s : B.S ⟶ T := Additive.ofMul (torusCentralizerFactor B.i hj)
  let sℓ : C.S ⟶ Tℓ := Additive.ofMul (torusCentralizerFactor C.i hjℓ)
  have hkfix : ∀ y : B.Apartment,
      (αK y).val.IsFixedOnRestrictedCharacters (T := T)
        (Additive.ofMul (torusCentralizerFactor BK.i hjK)) := by
    intro y
    rw [hsaK]
    exact hfixK y
  have hℓfix : ∀ y : C.Apartment,
      (αL y).val.IsFixedOnRestrictedCharacters (T := Tℓ)
        (Additive.ofMul (torusCentralizerFactor CL.i hjL)) := by
    intro y
    rw [hsaL]
    exact hfixL y
  obtain ⟨M, hM, hMd⟩ := exists_unramifiedDescent_commonLift (j := j) B s BK dK
    hvK hHK hjK hjcK rfl A (torusCentralizerFactor_comp B.i hj) hTK hsKE hmKE
    (hsaK.symm ▸ haK) hsE (split_opposite hGE hsE hmE) (split_opposite hGKE hsKE hmKE)
    (stable_of_power hv hH w (henselianExtensionValuation_surjective hvK hHK E) hposK hpowk hGE hsE hmE)
    fK hfK αK hαK hdK hkfix
  obtain ⟨N, hN, hNd⟩ := exists_unramifiedDescent_commonLift (j := jℓ) C sℓ CL dL
    hvL hHL hjL hjcL hwL Aℓ (torusCentralizerFactor_comp C.i hjℓ) hTL hsLE hmLE
    (hsaL.symm ▸ haL) hsℓE (split_opposite hGℓE hsℓE hmℓE) (split_opposite hGLE hsLE hmLE)
    (stable_of_power hvℓ hHℓ w (henselianExtensionValuation_surjective hvK hHK E) hposL hpowℓ
      hGℓE hsℓE hmℓE)
    fL hfL αL hαL hdL hℓfix
  obtain ⟨U, hU⟩ := CL'.exists_normalizedCentralizerLift hvL hHL hTU hjU hjcU hwL hsUE AU
  let QK := A.reducedBuildingTransportEquiv tK pK sqK
  let Qℓ := A.reducedBuildingTransportEquiv tℓ pℓ sqℓ
  let QL := Aℓ.reducedBuildingTransportEquiv tL pL sqL
  let QU := AP.reducedBuildingTransportEquiv tU pU sqU
  have hMd' : IsGaloisScalarExtension E w j B s A rK (QK.symm ∘ M ∘ dK.embedding) := hMd
  have hNd' : IsGaloisScalarExtension E w jℓ C sℓ Aℓ rL (QL.symm ∘ N ∘ dL.embedding) := hNd
  rw [hrK₀] at hMd'
  rw [hrL₀] at hNd'
  have hPmap' : IsGaloisScalarExtension E w PK.inclusion BK
      (Additive.ofMul (torusCentralizerFactor BK.i hjPK)) AP rK Pmap := hPmap
  have hU' : IsGaloisScalarExtension E w jU CL'
      (Additive.ofMul (torusCentralizerFactor CL'.i hjU)) AU rL U := hU
  rw [hrK₁] at hPmap'
  rw [hrL₁] at hU'
  let θ := (quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa).embedding
  let θ' := (quasiSplitFiniteSeparableExtension hvK hHK PK BK hjPK hjcPK CL' aU haU hCaU).embedding
  have hbottom := quasiSplitFiniteSeparableExtension_comp_splitLifts hv hH P B hj hjc C a ha hCa
    A (stable_of_power hv hH w (henselianExtensionValuation_surjective hvK hHK E)
      hposK hpowk hGE hsE hmE A) hsE hmE hsℓE hmℓE hn₀
    (IntegerValuation.order_eq_mul_of_comap_pow hpow₀)
    (order_nontrivial (henselianExtensionValuation_surjective hv hH K₀)) _ _ hMd' hNd' x
  have htop := quasiSplitFiniteSeparableExtension_comp_splitLifts hvK hHK PK BK hjPK hjcPK CL' aU haU hCaU
    AP (stable_of_power hvK hHK w (henselianExtensionValuation_surjective hvK hHK E)
      hposK hpowK hGKE hsPE hmPE AP) hsPE hmPE hsUE hmUE hn₁
    (IntegerValuation.order_eq_mul_of_comap_pow hpow₁)
    (order_nontrivial (henselianExtensionValuation_surjective hvK hHK K₁)) _ _ hPmap' hU' (dK.embedding x)
  let pKL := towerBaseChangeIso k K L G ≪≫ (towerBaseChangeIso k ℓ L G).symm
  let qFirst := (CommGroupScheme.baseChange (algebraBaseMap K L)).mapIso qK
  let qSecond := (torusTowerIso k K L T).symm
  let qThird := torusTowerIso k ℓ L T
  let qL := (qFirst ≪≫ qSecond) ≪≫ qThird
  let pFirst := towerBaseChangeIso k K L G
  let pSecond := (towerBaseChangeIso k ℓ L G).symm
  have hsKL := scalarExtension_baseChange_square (E := L) qK gK sqRep
  have hsKL' : jU ≫ (Iso.refl GKL).hom =
      CommGroupScheme.groupHom qFirst.hom ≫
        (GroupScheme.baseChange (algebraBaseMap K L)).map jK := by
    simpa only [gK, qFirst, Functor.mapIso_refl] using hsKL
  have hsKL'' := torusTransport_inverse_square (torusTowerIso k K L T)
    (towerBaseChangeIso k K L G).symm (towerBaseChangeIso_square k K L j)
  have sqRepL : jU ≫ pKL.hom = CommGroupScheme.groupHom qL.hom ≫ jL := by
    have hsPath := torusTransport_composition_square qFirst (Iso.refl GKL) hsKL' qSecond pFirst hsKL''
    have htPath := torusTransport_composition_square (qFirst ≪≫ qSecond) ((Iso.refl GKL) ≪≫ pFirst)
      hsPath qThird pSecond (towerBaseChangeIso_square k ℓ L j)
    simpa only [pKL, qL, pFirst, pSecond, Iso.refl_trans] using htPath
  let qLE := (CommGroupScheme.baseChange (algebraBaseMap L E)).mapIso qL
  let gLE := (GroupScheme.baseChange (algebraBaseMap L E)).mapIso pKL
  let sqLE := scalarExtension_baseChange_square (E := E) qL pKL sqRepL
  let xP : AP.Apartment := Classical.choice inferInstance
  let xU : AU.Apartment := Classical.choice inferInstance
  have eqAK : AP.transport qKE gKE sqKE = AK :=
    KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus hGKE hsKE hmKE (order_add w) _ _
  have eqAL : AU.transport qLE gLE sqLE = AL :=
    KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus hGLE hsLE hmLE (order_add w) _ _
  have hxP : RootFunctionFamily.transportEquiv qKE gKE xP.val ∈ AK.carrier :=
    eqAK ▸ ⟨xP.val, xP.mem, rfl⟩
  have hxU : RootFunctionFamily.transportEquiv qLE gLE xU.val ∈ AL.carrier :=
    eqAL ▸ ⟨xU.val, xU.mem, rfl⟩
  let WP := AP.reducedBuildingTransportEquivOfMem qKE gKE sqKE AK xP hxP
  let WU := AU.reducedBuildingTransportEquivOfMem qLE gLE sqLE AL xU hxU
  let eK := Iso.refl BK.S
  let heK := torusTransport_identity_square BK.i
  have eqM := IsGaloisScalarExtension.eq_basedComparison BK BK eK gK heK qK sqRep
    _ _ (centralizerFactors_compare hjPK hjK eK gK qK heK sqRep)
    (BK.centralizerFactor_isLargestSplitSubtorus hjK hjcK) hsKE hGKE hmKE AP AK xP hxP
    hposK hPmap hM (dK.embedding x)
  rw [IntegerValuationBuildingData.buildingComparison_refl] at eqM
  let compL := CL'.buildingComparison CL τ pKL hτ
  have eqN := IsGaloisScalarExtension.eq_basedComparison CL' CL τ pKL hτ qL sqRepL
    _ _ (centralizerFactors_compare hjU hjL τ pKL qL hτ sqRepL)
    (CL.centralizerFactor_isLargestSplitSubtorus hjL hjcL) hsLE hGLE hmLE AU AL xU hxU
    hposL hU hN (θ' (dK.embedding x))
  have hrouteU := (KPApartmentData.followsBasedIso_transport (A₁ := AP) tU pU sqU).comp
    (KPApartmentData.followsBasedIso_ofMem qLE gLE sqLE xU hxU)
  have hrouteD :=
    (((KPApartmentData.followsBasedIso_ofMem qKE gKE sqKE xP hxP).comp
      (KPApartmentData.followsBasedIso_transport_symm (A₁ := A) tK pK sqK)).comp
      (KPApartmentData.followsBasedIso_transport (A₁ := A) tℓ pℓ sqℓ)).comp
      (KPApartmentData.followsBasedIso_transport (A₁ := Aℓ) tL pL sqL)
  have hgroup : pU ≪≫ gLE = ((gKE ≪≫ pK.symm) ≪≫ pℓ) ≪≫ pL := by
    simpa only [pU, gLE, pK, pℓ, pL, gKE, gK, Gℓ, GK, pKL, Functor.mapIso_refl,
      Iso.refl_trans, Iso.symm_symm_eq, Iso.trans_symm, Iso.trans_assoc] using
        (towerBaseChangeIso_descentSquare k ℓ K L E G)
  have sqRouteU := torusTransport_composition_square tU pU sqU qLE gLE sqLE
  have sqRouteD := torusTransport_composition_square ((qKE ≪≫ tK.symm) ≪≫ tℓ)
    ((gKE ≪≫ pK.symm) ≪≫ pℓ)
    (torusTransport_composition_square (qKE ≪≫ tK.symm) (gKE ≪≫ pK.symm)
      (torusTransport_composition_square qKE gKE sqKE tK.symm pK.symm sqKi)
      tℓ pℓ sqℓ) tL pL sqL
  have htorus : tU ≪≫ qLE = ((qKE ≪≫ tK.symm) ≪≫ tℓ) ≪≫ tL :=
    KPApartmentData.torusIso_eq_of_square _ _ _ sqRouteU (hgroup.symm ▸ sqRouteD)
  have hroute : (WU : AU.ReducedBuilding → AL.ReducedBuilding) ∘ QU =
      QL ∘ (Qℓ ∘ (QK.symm ∘ WP)) := by
    exact (hgroup ▸ htorus ▸ hrouteU).unique hrouteD
  apply N.injective
  change N (dL.embedding (θ x)) = N (compL (θ' (dK.embedding x)))
  calc
    N (dL.embedding (θ x)) = QL (Qℓ (QK.symm (M (dK.embedding x)))) := by
      exact (QL.apply_symm_apply _).symm.trans (congrArg QL hbottom)
    _ = WU (QU (Pmap (dK.embedding x))) :=
      (congrArg (fun y => QL (Qℓ (QK.symm y))) eqM.symm).trans
        (congrFun hroute (Pmap (dK.embedding x))).symm
    _ = WU (U (θ' (dK.embedding x))) := congrArg WU htop.symm
    _ = N (compL (θ' (dK.embedding x))) := eqN

end Langlands.Geometry.Building
