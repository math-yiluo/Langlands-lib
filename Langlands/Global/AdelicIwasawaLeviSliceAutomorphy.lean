import Langlands.Automorphic.GroupSchemeHarishChandraLeviCompact
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicHeightMinimumLeviRestriction
import Langlands.Global.AdelicIntertwiningLeviQuotient
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction
import Langlands.Global.AdelicSquareIntegrableHeightExpansion
import Langlands.Global.EisensteinGenericInjectivity.PlaceHeight

/-! # Automorphy of normalized Levi slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  InfiniteAdelicGroupPoints RepresentationGrowth CompactIwasawa

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "P" => fam.P J
local notation "M" => fam.M J
local notation "U" => fam.U J
local notation "pG" => fam.p J
local notation "l" => fam.l J
local notation "iU" => fam.iU J
local notation "Gₐ" => AdelicGroupPoints F G
local notation "Mₐ" => AdelicGroupPoints F M
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "R∞" => CommAlgCat.of F (InfiniteAdeleRing F)
local notation "Rf" => CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)
local notation "ιₐ" => map F M G (l ≫ pG)
local notation "ι∞" => GroupScheme.affinePointsTarget (fam.M J) (l ≫ pG) R∞
local notation "ιf" => GroupScheme.affinePointsTarget (fam.M J) (l ≫ pG) Rf

private theorem levi_map_pair (a : M∞) (b : FiniteAdelicGroupPoints F M) :
    ιₐ (pair F M a b) = pair F G (ι∞ a) (ιf b) := by
  have hinf (x : Mₐ) : infinite F G (ιₐ x) = ι∞ (infinite F M x) :=
    DFunLike.congr_fun ((fam.M J).affinePointsTarget_naturality (l ≫ pG) (CommAlgCat.ofHom
      (AlgHom.fst F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))) x
  apply (split F G).injective
  simp only [split_apply, hinf, finite_map, infinite_pair, finite_pair]

private theorem moderateGrowth_leviSlice {N : ℕ} {ρ : MatrixRepresentation G (Fin N)}
    {φ : Gₐ → ℂ} (hφ : HasModerateGrowthFunction F G ρ φ) (k : Gₐ) :
    HasModerateGrowthFunction F M (ρ.restrict (l ≫ pG)) (fun m => φ (ιₐ m * k)) := by
  obtain ⟨r, _, h⟩ := HasModerateGrowthFunction.exists_compact_mul_le_height hφ
  obtain ⟨C, hC, hbound⟩ := h {k} isCompact_singleton
  have hb (m : Mₐ) : ‖φ (ιₐ m * k)‖ ≤ C * adelicHeightAtLeastOne (ρ.restrict (l ≫ pG)) m ^ r := by
    simpa only [adelicHeightAtLeastOne, adelicHeight, adelicMatrix_restrict] using
      hbound (ιₐ m) k rfl
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hm (m : Mₐ) : adelicMatrix F M (ρ.restrict (l ≫ pG)) m = 1 := by
      apply Units.ext
      ext i j
      exact Fin.elim0 i
    let B := max 1 (AdelicMatrixHeight.height F 0 1)
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨C * B ^ r, mul_pos hC (Real.rpow_pos_of_pos hB _), 0, fun m => ?_⟩
    simpa only [Real.rpow_zero, mul_one, adelicHeightAtLeastOne, adelicHeight, hm, B] using hb m
  let D : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  have hD : 0 < D := pow_pos (Nat.cast_pos.mpr hN) _
  refine ⟨C * D ^ r, mul_pos hC (Real.rpow_pos_of_pos hD _), r, fun m => ?_⟩
  calc
    _ ≤ C * adelicHeightAtLeastOne (ρ.restrict (l ≫ pG)) m ^ r := hb m
    _ = _ := by
      rw [adelicHeightAtLeastOne_eq hN, adelicHeight_eq_scalar_mul_sourceNorm,
        Real.mul_rpow hD.le (adelicSourceNorm_pos F M (ρ.restrict (l ≫ pG)) hN m).le, mul_assoc]

private theorem levi_conj_mem_radical (m : Mₐ) {x : Gₐ}
    (hx : x ∈ parabolicUnipotentImage F pG iU) : ιₐ m * x * (ιₐ m)⁻¹ ∈
      parabolicUnipotentImage F pG iU := by
  obtain ⟨v, rfl⟩ := hx
  let A := CommAlgCat.of F (Adeles F)
  let y := map F M P l m
  let u := map F U P iU v
  have h : y * u * y⁻¹ ∈ (SubgroupFunctor.range iU).carrier ((algSpec (CommRingCat.of F)).obj (op A)) :=
    (fam.isUnipotentRadical J).1.isNormal _ y u (Subgroup.mem_top _) ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := h
  change map F U P iU w = y * u * y⁻¹ at hw
  have he := congrArg (map F P G pG) hw
  rw [map_mul, map_mul, map_inv] at he
  refine ⟨w, ?_⟩
  change map F U G (iU ≫ pG) w = ιₐ m * map F U G (iU ≫ pG) v * (ιₐ m)⁻¹
  rw [map_comp_apply_of_hom (p := pG) iU w,
    map_comp_apply_of_hom (p := pG) l m, map_comp_apply_of_hom (p := pG) iU v]
  exact he

variable {N d : ℕ}
  {ρ : MatrixRepresentation G (Fin N)} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {hcalc : AdelicDifferentialCommutator F G hsmooth}

local notation "K∞[" K "]" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "hsM" => fam.leviSmooth J
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM

/-- The twists are used on the ambient group so that their Levi restrictions
evaluate to the normalized slices at the given compact arguments. -/
private theorem isAutomorphicOn_halfModulusTwist
    {K : Subgroup (AdelicGroupPoints F G)} {φ : AdelicGroupPoints F G → ℂ}
    [IsClosedImmersion (fam.p J).hom.hom.left] (hKP : IsIwasawaCompact pG K)
    (hmax : IsMaximalCompactSubgroup F G K) (hρ : IsClosedSubgroup ρ)
    (hφ : IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F pG iU l) K∞[K] ρ φ) :
    IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F pG iU l) K∞[K] ρ
      (hKP.parameterTwist φ (-halfModulusParameter F P)) := by
  let lam := -halfModulusParameter F P
  obtain ⟨hleft, hsm, hfin, hcenter, hgrowth⟩ := hφ
  have hrad : IsLeftInvariantUnder F G (parabolicUnipotentImage F pG iU) φ :=
    fun x hx g => hleft x (Subgroup.mem_sup_left hx) g
  have hTwistedCenter : ParameterTwistCenterFiniteStatement :=
    parameterTwistCenterFiniteReduction parabolicLeviCenterRestriction
  have hcen : IsCenterFiniteFunction F G hsmooth hcalc (hKP.parameterTwist φ lam) :=
    hTwistedCenter F G fam J K hKP hmax hsmooth hcalc φ hrad hsm hcenter lam
  exact ⟨hKP.isLeftInvariantUnder_parameterTwist iU l
      (fam.isUnipotentRadical J).1.isUnipotent hleft lam,
    hKP.isAdelicSmoothFunction_parameterTwist hmax hsmooth hsm lam,
    hKP.isInfiniteSubgroupFiniteFunction_parameterTwist hfin lam,
    hcen,
    hKP.hasModerateGrowthFunction_parameterTwist ρ hρ hgrowth lam⟩

/-- Ordinary restrictions after translation by a maximal compact point are automorphic
for one infinite maximal compact of the Levi. -/
private theorem exists_leviCompact_isAutomorphicOn_slices
    {K : Subgroup (AdelicGroupPoints F G)} {φ : AdelicGroupPoints F G → ℂ}
    (hmax : IsMaximalCompactSubgroup F G K)
    (hφ : IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F pG iU l) K∞[K] ρ φ) :
    ∃ H : Subgroup M∞, IsMaximalCompact H ∧
      ∀ k : K, IsAutomorphicFunctionOn F M hsM hcM (rationalSubgroup F M) H (ρ.restrict (l ≫ pG))
        (fun m => φ (ιₐ m * k.val)) := by
  have hP := (fam.isCompatible J).parabolic
  have hL := (fam.isCompatible J).levi
  have hU := fam.isUnipotentRadical J
  let : IsIso (subgroupMultiplication l iU) := hL.isIso_subgroupMultiplication_of_radical hU
  let : IsClosedImmersion (fam.iU J).hom.hom.left := hU.1.isClosedSubgroup
  let : IsAffine (fam.U J).X.left := isAffine_of_isAffineHom (fam.iU J).hom.hom.left
  have hKinf : IsMaximalCompact K∞[K] := hmax.isMaximalCompact_comap_ofInfinite
  obtain ⟨H, hH, v, hv⟩ := exists_leviCompact_conj_by_radical pG iU l fam.connectedReductive hP
    hL K∞[K] hKinf
  refine ⟨H, hH, fun k => ?_⟩
  obtain ⟨hleft, hsm, hfin, hcenter, hgrowth⟩ := hφ
  let ψ (m : Mₐ) := φ (ιₐ m * k.val)
  let a : K∞[K] := ⟨infinite F G k.val, ((hmax.mem_iff k.val).mp k.property).1⟩
  let b := finite F G k.val
  have hk : ofFinite F G b * ofInfinite F G a.val = k.val := by
    simp only [a, b, ofFinite_eq_pair, ofInfinite_eq_pair, pair_mul, one_mul, mul_one, pair_projections]
  have hLeft : IsLeftInvariantUnder F M (rationalSubgroup F M) ψ := by
    rintro _ ⟨m₀, rfl⟩ m
    change φ (ιₐ (rational F M m₀ * m) * k.val) = φ (ιₐ m * k.val)
    rw [map_mul, mul_assoc]
    exact hleft _ (Subgroup.mem_sup_right ⟨m₀, rfl⟩) _
  let φb (c : FiniteAdelicGroupPoints F M) : InfinitePlotSmoothFunctions F G :=
    ⟨functionInfiniteSlice F G φ (ιf c * b), hsm.2.1 _⟩
  have hSlice (c : FiniteAdelicGroupPoints F M) :
      functionInfiniteSlice F M ψ c = (infiniteLeviRestriction (q := pG) l a.val (φb c)).val := by
    funext m
    change φ (ιₐ (pair F M m c) * k.val) = φ (pair F G (ι∞ m * a.val) (ιf c * b))
    rw [levi_map_pair fam J, ← hk, ofFinite_eq_pair, ofInfinite_eq_pair, ← mul_assoc,
      pair_mul, pair_mul, mul_one, mul_one]
  have hSmooth : IsAdelicSmoothFunction F M ψ := by
    obtain ⟨L, hLo, hLφ⟩ := hsm.2.2
    let cL := (MulAut.conj b⁻¹).toMonoidHom.comp ιf
    refine ⟨hsm.1.comp ((ιₐ).continuous.mul continuous_const),
      fun c => (hSlice c).symm ▸ (infiniteLeviRestriction (q := pG) l a.val (φb c)).property,
      L.comap cL, hLo.preimage ((IsTopologicalGroup.continuous_conj b⁻¹).comp
        ((fam.M J).continuous_affinePointsTarget _ (l ≫ pG))), ?_⟩
    intro c hc m
    let c' := cL c
    have hbc : b * c' = ιf c * b := by
      change b * (b⁻¹ * ιf c * (b⁻¹)⁻¹) = ιf c * b
      rw [inv_inv]
      group
    have he : ιₐ (m * ofFinite F M c) * k.val = (ιₐ m * k.val) * ofFinite F G c' := by
      rw [map_mul, EisensteinGenericInjectivity.map_ofFinite, ← hk]
      calc
        _ = ιₐ m * ofFinite F G (ιf c * b) * ofInfinite F G a.val := by
          rw [map_mul]
          group
        _ = _ := by
          rw [← hbc, map_mul]
          simp only [mul_assoc, (factors_commute F G a.val c').eq]
    change φ (ιₐ (m * ofFinite F M c) * k.val) = _
    rw [he]
    exact hLφ c' hc _
  have hFinite : IsInfiniteSubgroupFiniteFunction F M H ψ := by
    let u := (fam.U J).affinePointsTarget (iU ≫ pG) R∞ v
    let c (h : H) : K∞[K] := ⟨u * ι∞ h.val * u⁻¹, hv h.val h.property⟩
    let C (h : H) : K∞[K] := a⁻¹ * c h * a
    let R : (Gₐ → ℂ) →ₗ[ℂ] (Mₐ → ℂ) := LinearMap.funLeft ℂ ℂ (fun m => ιₐ m * k.val)
    let W := Submodule.span ℂ (Set.range fun j : K∞[K] => fun g => φ (g * ofInfinite F G j.val))
    let : FiniteDimensional ℂ W := hfin
    have : FiniteDimensional ℂ (W.map R) := Module.Finite.map _ _
    refine Submodule.finiteDimensional_of_le (S₂ := W.map R) (Submodule.span_le.mpr ?_)
    rintro _ ⟨h, rfl⟩
    refine ⟨fun g => φ (g * ofInfinite F G (C h).val), Submodule.subset_span ⟨C h, rfl⟩, ?_⟩
    funext m
    let A := ofInfinite F G a.val
    let B := ofFinite F G b
    let x := ιₐ (m * ofInfinite F M h.val)
    let y := ιₐ m * ofInfinite F G (c h).val
    let uₐ := ofInfinite F G u
    have hu : uₐ ∈ parabolicUnipotentImage F pG iU := ⟨ofInfinite F U v, map_ofInfinite (iU ≫ pG) v⟩
    have hy : y = ιₐ m * (uₐ * ιₐ (ofInfinite F M h.val) * uₐ⁻¹) := by
      simp only [y, c, uₐ, map_mul, map_inv, map_ofInfinite]
    have hxy : y * x⁻¹ ∈ parabolicUnipotentImage F pG iU := by
      rw [show y * x⁻¹ = (ιₐ m * uₐ * (ιₐ m)⁻¹) * (x * uₐ⁻¹ * x⁻¹) by
        rw [hy]
        simp only [x, map_mul]
        group]
      exact (parabolicUnipotentImage F pG iU).mul_mem
        (levi_conj_mem_radical fam J m hu)
        (levi_conj_mem_radical fam J _ ((parabolicUnipotentImage F pG iU).inv_mem hu))
    have he : ιₐ m * k.val * ofInfinite F G (C h).val = y * k.val := by
      rw [← hk]
      change ιₐ m * (B * A) * ofInfinite F G (a.val⁻¹ * (c h).val * a.val) = y * (B * A)
      rw [map_mul, map_mul, map_inv]
      change ιₐ m * (B * A) * (A⁻¹ * ofInfinite F G (c h).val * A) = y * (B * A)
      calc
        _ = ιₐ m * (B * ofInfinite F G (c h).val) * A := by group
        _ = ιₐ m * (ofInfinite F G (c h).val * B) * A := by
          rw [(factors_commute F G (c h).val b).eq]
        _ = y * (B * A) := by simp only [y, mul_assoc]
    change φ (ιₐ m * k.val * ofInfinite F G (C h).val) = φ (x * k.val)
    rw [he, show y * k.val = (y * x⁻¹) * (x * k.val) by group]
    exact hleft _ (Subgroup.mem_sup_left hxy) _
  have hCenter : IsCenterFiniteFunction F M hsM hcM ψ := by
    obtain ⟨I, hI, hAnn⟩ := hcenter
    obtain ⟨pz, hpz, hAction⟩ := parabolicLeviCenterRestriction
      F G P M U pG iU l fam.connectedReductive hP hU hL inferInstance hsmooth hsM hcalc hcM a.val
    obtain ⟨IM, hIM, hKill⟩ :=
      exists_cofinite_center_ideal_of_leviRestriction l iU hcalc hcM a.val pz hpz hAction I hI
    refine ⟨IM, hIM, fun z hz c hc => ?_⟩
    have he : (⟨functionInfiniteSlice F M ψ c, hc⟩ : InfinitePlotSmoothFunctions F M) =
        infiniteLeviRestriction (q := pG) l a.val (φb c) := Subtype.ext (hSlice c)
    rw [he]
    exact hKill (φb c) (functionInfiniteSlice_unipotent_mul iU
      (fun x hx g => hleft x (Subgroup.mem_sup_left hx) g) _) (fun z hz => hAnn z hz _ _) z hz
  exact ⟨hLeft, hSmooth, hFinite, hCenter, moderateGrowth_leviSlice fam J hgrowth k.val⟩

/-- Each inverse-half-modulus Levi slice of an automorphic inducing function is
automorphic for one infinite maximal compact of the Levi. -/
theorem exists_leviCompact_isAutomorphicOn_normalizedLeviValue
    {K : Subgroup (AdelicGroupPoints F G)} {φ : AdelicGroupPoints F G → ℂ}
    (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (hmax : IsMaximalCompactSubgroup F G K) (hρ : IsClosedSubgroup ρ)
    (hφ : IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F pG iU l) K∞[K] ρ φ) :
    ∃ H : Subgroup M∞, IsMaximalCompact H ∧
      ∀ k : K, IsAutomorphicFunctionOn F M hsM hcM (rationalSubgroup F M) H (ρ.restrict (l ≫ pG))
        (fun m => normalizedLeviValue pG l φ m k.val) := by
  let : IsClosedImmersion (fam.p J).hom.hom.left := (fam.isCompatible J).parabolic.isClosedSubgroup
  let hKP := fam.isIwasawaCompact_of_bot hK J
  obtain ⟨H, hH, hSlices⟩ := exists_leviCompact_isAutomorphicOn_slices fam J hmax
    (isAutomorphicOn_halfModulusTwist fam J hKP hmax hρ hφ)
  refine ⟨H, hH, fun k => ?_⟩
  have he : (fun m => normalizedLeviValue pG l φ m k.val) =
      fun m => hKP.parameterTwist φ (-halfModulusParameter F P) (ιₐ m * k.val) := by
    funext m
    rw [normalizedLeviValue, IsIwasawaCompact.parameterTwist, map_comp_apply_of_hom,
      hKP.heightPower_map_mul, ← one_mul k.val, hKP.heightPower_mul_right _ _ k.property,
      hKP.heightPower_one, mul_one, one_mul, mul_comm]
  rw [he]
  exact hSlices k

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  InfiniteAdelicGroupPoints CompactIwasawa

/-- The normalized Levi slices of an automorphic inducing function are automorphic for one
maximal compact of the infinite Levi. -/
def NormalizedLeviSliceAutomorphyStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    ∀ (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
      (K : Subgroup (AdelicGroupPoints F G)) {N d : ℕ}
      (ρ : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsIwasawaCompact (fam.p fam.bot) K → IsMaximalCompactSubgroup F G K → IsClosedSubgroup ρ →
    ∀ φ : AdelicGroupPoints F G → ℂ,
      IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J))
        (K.comap (ofInfinite F G).toMonoidHom) ρ φ →
      ∃ H : Subgroup (InfiniteAdelicGroupPoints F (fam.M J)), IsMaximalCompact H ∧
        ∀ k : K, IsAutomorphicFunctionOn F (fam.M J) (fam.leviSmooth J)
          (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
          (rationalSubgroup F (fam.M J)) H (ρ.restrict (fam.l J ≫ fam.p J))
          (fun m => normalizedLeviValue (fam.p J) (fam.l J) φ m k.val)

theorem normalizedLeviSliceAutomorphy : NormalizedLeviSliceAutomorphyStatement := by
  intro F _ _ G _ _ _ fam J K N d ρ hsmooth hcalc hK hmax hρ φ hφ
  exact fam.exists_leviCompact_isAutomorphicOn_normalizedLeviValue J hK hmax hρ hφ

end Langlands.Global
