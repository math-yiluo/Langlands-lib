import Langlands.Geometry.Building.Admissible.CentralCoordinates
import Langlands.BruhatTits.SpecialCompact.LeviCompactInclusion
import Langlands.BruhatTits.SpecialCompact.LeviApartmentComparison
import Langlands.BruhatTits.SpecialCompact.LeviCompactAlgebraicInclusion
import Langlands.Geometry.Building.FullValidity.DatumTransport.AffineApartment
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReduction
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.TorusCentralizerFactorization
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # The common apartment of a Levi subgroup and its ambient group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Plancherel
open Langlands.BruhatTits Langlands.BruhatTits.SpecialCompact

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {M H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]

section Normalizer

variable (B : ValuationBuildingData M)

/-- The derivative of the enlarged normalizer action in full cocharacter coordinates. -/
theorem normalizer_smul_enlarged_vadd (n : normalizerPoints B.i) (v : V B.S)
    (x : B.EnlargedApartment) :
    n • (B.enlargedTranslation v +ᵥ x) =
      B.enlargedTranslation (RealTorusSpace.normalizerAction B.i n v) +ᵥ n • x := by
  apply Prod.ext
  · change n • ((Submodule.Quotient.mk v : TranslationSpace B.i) +ᵥ x.1) = _
    rw [KPApartmentData.smul_vadd, translationAction_mk]
    rfl
  · apply (CentralFactor.dualEquiv M).injective
    apply AddMonoidHom.ext
    intro χ
    change (CentralFactor.dualEquiv M
      ((n : rationalPoints M) • ((B.enlargedTranslation v).2 + x.2))) χ =
      (CentralFactor.dualEquiv M
        ((B.enlargedTranslation (RealTorusSpace.normalizerAction B.i n v)).2 + (n : rationalPoints M) • x.2)) χ
    rw [CentralFactor.smul_apply, map_add, AddMonoidHom.add_apply,
      map_add, AddMonoidHom.add_apply, CentralFactor.smul_apply,
      enlargedTranslation_snd, enlargedTranslation_snd]
    change eval B.S (torusCharacterRestrict B.i χ) v + _ - _ =
      eval B.S (torusCharacterRestrict B.i χ) (n • v) + (_ - _)
    rw [eval_normalizer_smul, weylAction_torusCharacterRestrict]
    abel

/-- The action of a centralizer point on the enlarged apartment is the translation
prescribed by its rational character valuations. -/
theorem centralizer_smul_enlarged (Z : CentralizerDatum B.i)
    (hZ : B.apartment.IsOmegaCompatible Z) (z : rationalPoints Z.Z) (x : B.EnlargedApartment) :
    Z.toNormalizer z • x = B.enlargedTranslation (Z.translation z).toAdd +ᵥ x := by
  apply Prod.ext
  · exact hZ.smul_eq_vadd z x.1
  · apply (CentralFactor.dualEquiv M).injective
    apply AddMonoidHom.ext
    intro χ
    change CentralFactor.dualEquiv M (rationalPoints.map Z.j z • x.2) χ =
      CentralFactor.dualEquiv M ((B.enlargedTranslation (Z.translation z).toAdd).2 + x.2) χ
    have hχ : Cartan.characterRestriction B.i χ =
        Cartan.characterRestriction Z.s (characterRestrict Z.j χ) := by
      change Additive.ofMul (B.i ≫ χ.toMul) = Additive.ofMul (Z.s ≫ Z.j ≫ χ.toMul)
      rw [← Category.assoc, Z.comp_eq]
    rw [CentralFactor.smul_apply, map_add, AddMonoidHom.add_apply, enlargedTranslation_snd,
      hχ, eval_centralizerTranslation, rationalCharacterValuation_characterRestrict]
    ring

private def normalizerDisplacement (L : V B.S ≃ₗ[ℝ] (TranslationSpace B.i × CentralFactor M))
    (x : B.EnlargedApartment) (n : normalizerPoints B.i) : V B.S := L.symm (n • x -ᵥ x)

private theorem enlargedTranslation_displacement_vadd
    (L : V B.S ≃ₗ[ℝ] (TranslationSpace B.i × CentralFactor M)) (hL : (L : _ →ₗ[ℝ] _) =
      B.enlargedTranslation) (x : B.EnlargedApartment) (n : normalizerPoints B.i) :
    B.enlargedTranslation (B.normalizerDisplacement L x n) +ᵥ x = n • x := by
  rw [← hL]
  change L (L.symm (n • x -ᵥ x)) +ᵥ x = _
  rw [L.apply_symm_apply, vsub_vadd]

private theorem normalizerDisplacement_mul
    (L : V B.S ≃ₗ[ℝ] (TranslationSpace B.i × CentralFactor M)) (hL : (L : _ →ₗ[ℝ] _) =
      B.enlargedTranslation) (x : B.EnlargedApartment) (n t : normalizerPoints B.i) :
    B.normalizerDisplacement L x (n * t) =
      RealTorusSpace.normalizerAction B.i n (B.normalizerDisplacement L x t) + B.normalizerDisplacement L x n := by
  apply L.injective
  apply (vadd_right_cancel x)
  change L.toLinearMap _ +ᵥ x = L.toLinearMap _ +ᵥ x
  rw [hL, enlargedTranslation_displacement_vadd B L hL, mul_smul, map_add, add_vadd,
    enlargedTranslation_displacement_vadd B L hL,
    ← normalizer_smul_enlarged_vadd, enlargedTranslation_displacement_vadd B L hL]

end Normalizer

section Restriction

variable (B : ValuationBuildingData M) (m : M ⟶ H)
variable [Mono (B.i ≫ m).hom.hom.left]
variable (D : KPApartmentData (B.i ≫ m) (localFieldOrder F))
variable (Z : CentralizerDatum (B.i ≫ m))
variable (ν : cocharacterLattice B.S)
variable (hm : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ (B.i ≫ m))).IsRepresentedBy m)
variable (hmc : IsClosedSubgroup m)

private def leviCentralizerHom : Z.Z ⟶ M :=
  hm.factorHom Z.j (by
    rw [Z.isRepresentedBy.2]
    exact torusCentralizer_le_dynamicCentralizer _ _)

omit [IsAffineHom H.X.hom] [Mono (B.i ≫ m).hom.hom.left] in
private theorem leviCentralizerHom_comp : leviCentralizerHom B m Z ν hm ≫ m = Z.j :=
  hm.factorHom_comp _ _

private def leviCentralizerDatum : CentralizerDatum B.i where
  Z := Z.Z
  j := leviCentralizerHom B m Z ν hm
  s := Z.s
  isClosedSubgroup := IsClosedSubgroup.of_comp hmc (by
    rw [leviCentralizerHom_comp]
    exact Z.isClosedSubgroup)
  isRepresentedBy := by
    have : Mono Z.j.hom.hom := Z.isRepresentedBy.1
    have : Mono m.hom.hom := hm.1
    have hcomp : (leviCentralizerHom B m Z ν hm).hom.hom ≫ m.hom.hom = Z.j.hom.hom := by
      rw [← Grp.comp_hom_hom, leviCentralizerHom_comp]
    refine ⟨mono_of_mono_fac hcomp, ?_⟩
    · rw [SubgroupFunctor.range_eq_comap_of_range_comp_eq_inf
        (leviCentralizerHom B m Z ν hm) m (torusCentralizer (B.i ≫ m)) (by
          rw [leviCentralizerHom_comp, Z.isRepresentedBy.2, hm.2]
          apply SubgroupFunctor.ext
          intro U
          ext z
          exact ⟨fun hz => ⟨torusCentralizer_le_dynamicCentralizer _ _ U hz, hz⟩,
            And.right⟩)]
      exact torusCentralizer_comp_comap_of_mono B.i m
  comp_eq := by
    apply hm.hom_ext
    rw [Category.assoc, leviCentralizerHom_comp, Z.comp_eq]
  bijective := Z.bijective

variable [Smooth H.X.hom] [ConnectedSpace H.X.left] [LocallyOfFiniteType M.X.hom]
variable (hH : IsConnectedReductive H) (hi : IsMaximalSplitTorus (B.i ≫ m))

private abbrev restrictedApartmentData : KPApartmentData B.i (localFieldOrder F) :=
  leviRestrictedApartmentData B.isMaximalSplitTorus.1.1 (B.i ≫ m) B.i m rfl ν hm hmc hH hi D

local notation "Dₘ" => restrictedApartmentData B m D ν hm hmc hH hi

private theorem leviRestricted_isOmegaCompatible
    (hD : D.IsOmegaCompatible Z) :
    (Dₘ).IsOmegaCompatible (leviCentralizerDatum B m Z ν hm hmc) := by
  rintro _ ⟨φ, hφ, rfl⟩ a ha z n hn
  have haH : a ∈ relativeRoots (B.i ≫ m) := relativeRoots_subset_of_factor hm B.i rfl ha
  have hnH : rationalPoints.map m n ∈ rootGroupPoints (B.i ≫ m) a :=
    RelativeRoot.comp_mem_subgroup B.i a m hn
  change rationalPoints Z.Z at z
  let j := leviCentralizerHom B m Z ν hm
  have hjz : rationalPoints.map m (rationalPoints.map j z) = rationalPoints.map Z.j z := by
    rw [← DatumTransport.map_comp_apply]
    exact congrArg (fun f : Z.Z ⟶ H => rationalPoints.map f z)
      (leviCentralizerHom_comp B m Z ν hm)
  change leviRestrictedRootFunctionFamily B.i m φ a
      ((rationalPoints.map j z)⁻¹ * n * rationalPoints.map j z) =
    leviRestrictedRootFunctionFamily B.i m φ a n + _
  rw [leviRestrictedRootFunctionFamily_apply B.i m φ a ha,
    leviRestrictedRootFunctionFamily_apply B.i m φ a ha, map_mul, map_mul, map_inv, hjz]
  exact hD φ hφ a haH z _ hnH

include ν hm hmc hH hi in
private theorem exists_leviRestriction_pair (hD : D.IsOmegaCompatible Z) :
    ∃ (x : D.Apartment) (y : B.Apartment), IsLeviRestriction m x y := by
  let Zₘ := leviCentralizerDatum B m Z ν hm hmc
  have hDₘ : (Dₘ).IsOmegaCompatible Zₘ :=
    leviRestricted_isOmegaCompatible B m D Z ν hm hmc hH hi hD
  have heq : Dₘ = B.apartment := omegaCompatibleApartmentUniqueness F M
    B.isConnectedReductive B.S B.i B.isMaximalSplitTorus Zₘ Dₘ B.apartment
    hDₘ (B.isOmegaCompatible.of_centralizerDatum Zₘ)
  obtain ⟨x⟩ : Nonempty D.Apartment := inferInstance
  let y := leviApartmentProjection B.isMaximalSplitTorus.1.1 (B.i ≫ m) B.i m rfl ν hm hmc hH hi D x
  have hres := isLeviRestriction_leviApartmentProjection B.isMaximalSplitTorus.1.1
    (B.i ≫ m) B.i m rfl ν hm hmc hH hi D x
  exact ⟨x, ⟨y.val, heq ▸ y.mem⟩, hres⟩

end Restriction

section EnlargedRestriction

variable (B : ValuationBuildingData M) (m : M ⟶ H)
variable (hi : IsMaximalSplitTorus (B.i ≫ m))
variable (hH : IsConnectedReductive H)
variable [Mono (B.i ≫ m).hom.hom.left]
variable (D : KPApartmentData (B.i ≫ m) (localFieldOrder F))
variable (Z : CentralizerDatum (B.i ≫ m)) (hD : D.IsOmegaCompatible Z)

private abbrev sameTorusBuildingData : ValuationBuildingData H where
  isConnectedReductive := hH
  S := B.S
  i := B.i ≫ m
  isMaximalSplitTorus := hi
  apartment := D
  centralizer := Z
  isOmegaCompatible := hD

local notation "C" => sameTorusBuildingData B m hi hH D Z hD
local notation "Nmap" => normalizerPointsMap B.i m (B.i ≫ m) rfl

variable [Smooth H.X.hom] [ConnectedSpace H.X.left] [LocallyOfFiniteType M.X.hom]
variable (ν : cocharacterLattice B.S)
variable (hm : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ (B.i ≫ m))).IsRepresentedBy m)
variable (hmc : IsClosedSubgroup m)

include hm hmc in
private theorem exists_enlargedLeviRestriction
    (hB : Function.Bijective B.enlargedTranslation) (hC : Function.Bijective (C).enlargedTranslation) :
    ∃ b : B.EnlargedApartment → (C).EnlargedApartment,
      (∀ x, IsLeviRestriction (i := B.i ≫ m) (iM := B.i) m (b x).1 x.1) ∧
      (∀ v x, b (B.enlargedTranslation v +ᵥ x) = (C).enlargedTranslation v +ᵥ b x) ∧
      ∀ (n : normalizerPoints B.i) x, b (n • x) = Nmap n • b x := by
  obtain ⟨y, x, hres⟩ := exists_leviRestriction_pair B m D Z ν hm hmc hH hi hD
  let oB : B.EnlargedApartment := (x, 0)
  let oC : (C).EnlargedApartment := (y, 0)
  let LB := LinearEquiv.ofBijective B.enlargedTranslation hB
  let LC := LinearEquiv.ofBijective (C).enlargedTranslation hC
  let P := leviProjectionFromPair (B.i ≫ m) B.i m rfl ν hm D B.apartment y x
  let b : B.EnlargedApartment → (C).EnlargedApartment := fun t =>
    (C).enlargedTranslation (LB.symm (t -ᵥ oB)) +ᵥ oC
  have ho (v : V B.S) : b (B.enlargedTranslation v +ᵥ oB) =
      (C).enlargedTranslation v +ᵥ oC := by
    change (C).enlargedTranslation (LB.symm ((_ +ᵥ oB) -ᵥ oB)) +ᵥ oC = _
    rw [vadd_vsub]
    exact congrArg (fun w => (C).enlargedTranslation w +ᵥ oC) (LB.symm_apply_apply v)
  have hrepr (t : B.EnlargedApartment) :
      B.enlargedTranslation (LB.symm (t -ᵥ oB)) +ᵥ oB = t := by
    change LB (LB.symm (t -ᵥ oB)) +ᵥ oB = _
    rw [LB.apply_symm_apply, vsub_vadd]
  have hproj (t : B.EnlargedApartment) : P (b t).1 = t.1 := by
    conv_rhs => rw [← hrepr t]
    exact leviProjectionFromPair_mk_vadd (B.i ≫ m) B.i m rfl ν hm D B.apartment y x _
  have hvadd (v : V B.S) (t : B.EnlargedApartment) :
      b (B.enlargedTranslation v +ᵥ t) = (C).enlargedTranslation v +ᵥ b t := by
    change (C).enlargedTranslation (LB.symm ((_ +ᵥ t) -ᵥ oB)) +ᵥ oC = _
    rw [vadd_vsub_assoc, map_add, map_add, add_vadd]
    change (C).enlargedTranslation (LB.symm (LB v)) +ᵥ b t = _
    rw [LB.symm_apply_apply]
  refine ⟨b, fun t => ?_, hvadd, ?_⟩
  · rw [← hproj t]
    exact isLeviRestriction_leviProjectionFromPair (B.i ≫ m) B.i m rfl ν hm D B.apartment y x
      hres (b t).1
  let dB := B.normalizerDisplacement LB oB
  let dC := (C).normalizerDisplacement LC oC
  have hdB (n : normalizerPoints B.i) : B.enlargedTranslation (dB n) +ᵥ oB = n • oB :=
    B.enlargedTranslation_displacement_vadd LB rfl oB n
  have hdC (n : normalizerPoints (C).i) : (C).enlargedTranslation (dC n) +ᵥ oC = n • oC :=
    (C).enlargedTranslation_displacement_vadd LC rfl oC n
  have hlin (n : normalizerPoints B.i) :
      RealTorusSpace.normalizerAction (C).i (Nmap n) = RealTorusSpace.normalizerAction B.i n :=
    normalizerAction_leviMap (B.i ≫ m) B.i m rfl n
  let d : normalizerPoints B.i → V B.S := fun n => dB n - dC (Nmap n)
  have hkernel (n : normalizerPoints B.i) : d n ∈ rootAnnihilator B.i := by
    apply (Submodule.Quotient.mk_eq_zero (rootAnnihilator B.i)).mp
    change (rootAnnihilator B.i).mkQ (dB n - dC (Nmap n)) = 0
    rw [map_sub, sub_eq_zero]
    have h := leviProjectionFromPair_normalizer B.isMaximalSplitTorus.1.1 (B.i ≫ m) B.i m rfl
      ν hm hmc D B.apartment y x hres n y
    rw [leviProjectionFromPair_apply_self] at h
    change P ((Nmap n • oC).1) = (n • oB).1 at h
    rw [← hdC (Nmap n), ← hdB n] at h
    have h' := (leviProjectionFromPair_mk_vadd (B.i ≫ m) B.i m rfl ν hm D B.apartment y x
      (dC (Nmap n))).symm.trans h
    exact (vadd_right_cancel x h').symm
  have hfixed (n t : normalizerPoints B.i) : RealTorusSpace.normalizerAction B.i n (d t) = d t :=
    (relativeSplitCentralDirections F M B.isConnectedReductive B.S B.i B.isMaximalSplitTorus).2.2.2.2.2.1
      (QuotientGroup.mk n) (d t) (hkernel t)
  have hmul (n t : normalizerPoints B.i) : d (n * t) = d n + d t := by
    change B.normalizerDisplacement LB oB (n * t) -
      (C).normalizerDisplacement LC oC (Nmap (n * t)) = _
    rw [map_mul, normalizerDisplacement_mul B LB rfl, normalizerDisplacement_mul C LC rfl, hlin]
    rw [add_sub_add_comm, ← map_sub]
    change RealTorusSpace.normalizerAction B.i n (d t) + d n = d n + d t
    rw [hfixed, add_comm]
  let ZM := leviCentralizerDatum B m Z ν hm hmc
  have hcentral (n : normalizerPoints B.i) (hn : (n : rationalPoints M) ∈ centralizerPoints B.i) :
      d n = 0 := by
    rw [← torusCentralizer_carrier_base, ← ZM.isRepresentedBy.2] at hn
    obtain ⟨z, hz⟩ : ∃ z : rationalPoints ZM.Z,
        rationalPoints.map ZM.j z = n.val := hn
    have hzn : ZM.toNormalizer z = n := Subtype.ext hz
    have hzc : Z.toNormalizer z = Nmap n := by
      apply Subtype.ext
      change rationalPoints.map Z.j z = rationalPoints.map m n.val
      rw [← hz]
      change rationalPoints.map Z.j z =
        rationalPoints.map m (rationalPoints.map (leviCentralizerHom B m Z ν hm) z)
      change rationalPoints Z.Z at z
      rw [← DatumTransport.map_comp_apply, leviCentralizerHom_comp]
    change dB n - dC (Nmap n) = 0
    rw [sub_eq_zero]
    have hb := B.centralizer_smul_enlarged ZM (B.isOmegaCompatible.of_centralizerDatum ZM) z oB
    have hc := (C).centralizer_smul_enlarged Z hD z oC
    rw [hzn, ← hdB] at hb
    rw [hzc, ← hdC] at hc
    exact (hB.injective (vadd_right_cancel oB hb)).trans
      (hC.injective (vadd_right_cancel oC hc)).symm
  have hzero (n : normalizerPoints B.i) : d n = 0 := by
    have := B.isConnectedReductive.finite_relativeWeylGroup B.i B.isMaximalSplitTorus
    obtain ⟨k, hk, hnk⟩ :=
      (isOfFinOrder_of_finite (QuotientGroup.mk n : relativeWeylGroup B.i)).exists_pow_eq_one
    have hn' : ((n ^ k : normalizerPoints B.i) : rationalPoints M) ∈ centralizerPoints B.i := by
      change n ^ k ∈ (centralizerPoints B.i).subgroupOf (normalizerPoints B.i)
      apply (QuotientGroup.eq_one_iff _).mp
      change (QuotientGroup.mk' _) (n ^ k) = 1
      rw [map_pow]
      exact hnk
    have hpow (l : ℕ) : d (n ^ l) = (l : ℝ) • d n := by
      induction l with
      | zero => rw [pow_zero, hcentral 1 (Subgroup.one_mem _), Nat.cast_zero, zero_smul]
      | succ l ih => rw [pow_succ, hmul (n ^ l) n, ih, Nat.cast_succ, add_smul, one_smul]
    have hz : (k : ℝ) • d n = 0 := (hpow k).symm.trans (hcentral _ hn')
    exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast Nat.ne_of_gt hk)
  have hbase (n : normalizerPoints B.i) : b (n • oB) = Nmap n • oC := by
    rw [← hdB, ho, ← hdC]
    exact congrArg (fun w => (C).enlargedTranslation w +ᵥ oC) (sub_eq_zero.mp (hzero n))
  intro n t
  obtain ⟨v, rfl⟩ : ∃ v, B.enlargedTranslation v +ᵥ oB = t := ⟨_, hrepr t⟩
  rw [normalizer_smul_enlarged_vadd, hvadd, hbase, ho,
    (C).normalizer_smul_enlarged_vadd (Nmap n) v oC, hlin]

include hm hmc in
/-- The literal restriction pair extends to an admissible map of enlarged
buildings when the base tori are the same. -/
theorem exists_isAdmissibleEnlargedMap_sameTorus
    (hB : Function.Bijective B.enlargedTranslation) (hC : Function.Bijective (C).enlargedTranslation) :
    ∃ ψ : B.EnlargedBuilding → (C).EnlargedBuilding, IsAdmissibleEnlargedMap B (C) m ψ := by
  obtain ⟨b, hres, htrans, hN⟩ :=
    exists_enlargedLeviRestriction B m hi hH D Z hD ν hm hmc hB hC
  let ψ₀ : rationalPoints M × B.Apartment → CentralFactor M → (C).EnlargedBuilding :=
    fun p c => rationalPoints.map m p.1 • (C).enlargedApartmentMap (b (p.2, p.1⁻¹ • c))
  have hrel (p q : rationalPoints M × B.Apartment)
      (hpq : B.apartment.sharpFixerFamily.setoid.r p q) : ψ₀ p = ψ₀ q := by
    rcases p with ⟨g, x⟩
    rcases q with ⟨h, y⟩
    obtain ⟨n, hn, hp⟩ := hpq
    let p : rationalPoints M := g⁻¹ * h * (n : rationalPoints M)
    have hp : p ∈ B.apartment.sharpFixer {x} := hp
    have heq : h * (n : rationalPoints M) = g * p := by dsimp [p]; group
    funext c
    let t : B.EnlargedApartment := (x, g⁻¹ • c)
    have hcent : (n : rationalPoints M) • (g⁻¹ • c) = h⁻¹ • c := by
      apply (MulAction.injective h)
      change h • ((n : rationalPoints M) • (g⁻¹ • c)) = h • (h⁻¹ • c)
      rw [← mul_smul h (n : rationalPoints M), heq, mul_smul g p,
        (CentralFactor.smul_eq_self_iff M p _).mpr
          (KPApartmentData.sharpFixer_le_normKernel_of_split B.isMaximalSplitTorus.1.1
            B.i B.apartment x hp),
        smul_inv_smul, smul_inv_smul]
    have ht : n • t = (y, h⁻¹ • c) := Prod.ext hn hcent
    have hpC : rationalPoints.map m p ∈ D.sharpFixer {(b t).1} :=
      sharpFixer_le_of_isLeviRestriction B.isMaximalSplitTorus.1.1 (B.i ≫ m) B.i m rfl
        ν hm hmc D B.apartment (b t).1 x (hres t) hp
    have hfix : rationalPoints.map m p • (C).enlargedApartmentMap (b t) =
        (C).enlargedApartmentMap (b t) := by
      apply Prod.ext
      · exact MulAction.mem_stabilizer_iff.mp
          (ApartmentQuotient.le_stabilizer_apartment D.sharpFixerFamily (b t).1 hpC)
      · exact (CentralFactor.smul_eq_self_iff H _ _).mpr
          (KPApartmentData.sharpFixer_le_normKernel_of_split hi.1.1 (B.i ≫ m) D (b t).1 hpC)
    change rationalPoints.map m g • (C).enlargedApartmentMap (b t) =
      rationalPoints.map m h • (C).enlargedApartmentMap (b (y, h⁻¹ • c))
    rw [← ht, hN, ← (C).normalizer_smul_enlargedApartmentMap, ← mul_smul]
    change rationalPoints.map m g • (C).enlargedApartmentMap (b t) =
      (rationalPoints.map m h * rationalPoints.map m (n : rationalPoints M)) •
        (C).enlargedApartmentMap (b t)
    rw [← map_mul, heq, map_mul, mul_smul, hfix]
  let ψ : B.EnlargedBuilding → (C).EnlargedBuilding :=
    fun z => Quotient.lift ψ₀ hrel z.1 z.2
  refine ⟨ψ, ⟨?_, ?_⟩⟩
  · intro k z
    rcases z with ⟨r, c⟩
    induction r using ApartmentQuotient.ind with
    | h g x =>
      change rationalPoints.map m (k * g) •
          (C).enlargedApartmentMap (b (x, (k * g)⁻¹ • (k • c))) =
        rationalPoints.map m k • (rationalPoints.map m g •
          (C).enlargedApartmentMap (b (x, g⁻¹ • c)))
      rw [mul_inv_rev, mul_smul, inv_smul_smul, map_mul, mul_smul]
  · intro g
    refine ⟨rationalPoints.map m g, 𝟙 B.S, ?_, b, ?_, ?_⟩
    · change B.i ≫ (M.innerIso g).hom ≫ m =
        (𝟙 B.S.toGrp) ≫ (B.i ≫ m) ≫ (H.innerIso (rationalPoints.map m g)).hom
      rw [Category.id_comp, innerIso_hom_comp, Category.assoc]
      rfl
    · intro t
      change rationalPoints.map m (g * 1) •
          (C).enlargedApartmentMap (b (t.1, (g * 1)⁻¹ • (g • t.2))) =
        rationalPoints.map m g • (C).enlargedApartmentMap (b t)
      rw [mul_one, inv_smul_smul]
    · have hid : cocharacterMapReal (𝟙 B.S) = LinearMap.id := by
        have h : cocharacterMapInt (𝟙 B.S) = LinearMap.id := by
          ext z
          exact Category.comp_id z
        unfold cocharacterMapReal
        rw [h, LinearMap.baseChange_id]
      rw [hid]
      exact htrans

end EnlargedRestriction

end Langlands.Geometry.Building.ValuationBuildingData
