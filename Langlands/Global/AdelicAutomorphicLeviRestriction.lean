import Langlands.Automorphic.GroupSchemeHarishChandraLeviRestriction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicArchimedeanTripleCell
import Langlands.Global.AdelicLeviFibreConstantTerm
import Langlands.Representation.Plancherel.ParabolicRepresentedComparison

/-! # Automorphic restrictions on translated adelic Levi fibres -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.GroupScheme AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left]
  {p : P ⟶ G} (l : M ⟶ P) (iU : U ⟶ P)

local notation "Gₐ" => AdelicGroupPoints F G
local notation "Mₐ" => AdelicGroupPoints F M
local notation "R∞" => CommAlgCat.of F (InfiniteAdeleRing F)
local notation "Rfin" => CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)
local notation "ι" => map F M G (l ≫ p)
local notation "ι∞" => M.affinePointsTarget (l ≫ p) R∞
local notation "ιfin" => M.affinePointsTarget (l ≫ p) Rfin
local notation "R" => translatedLeviRestriction (q := p) l

private theorem translatedLeviRestriction_pair (k : Gₐ) (x : InfiniteAdelicGroupPoints F M)
    (b : FiniteAdelicGroupPoints F M) :
    ι (pair F M x b) * k = pair F G (ι∞ x * infinite F G k) (ιfin b * finite F G k) := by
  apply (split F G).injective
  simp only [split_apply, map_mul, infinite_map', finite_map, infinite_pair, finite_pair]
  rfl

/-- Right translation followed by restriction to the actual Levi preserves adelic smoothness. -/
theorem isAdelicSmoothFunction_translatedLeviRestriction
    {φ : Gₐ → ℂ} (hφ : IsAdelicSmoothFunction F G φ) (k : Gₐ) :
    IsAdelicSmoothFunction F M (R k φ) := by
  refine ⟨hφ.1.comp ((ι).continuous.mul_const k), ?_, ?_⟩
  · intro b
    have h := (infiniteLeviRestriction (q := p) l (infinite F G k)
      ⟨functionInfiniteSlice F G φ (ιfin b * finite F G k), hφ.2.1 _⟩).property
    have hEq : functionInfiniteSlice F M (R k φ) b =
        (infiniteLeviRestriction (q := p) l (infinite F G k)
          ⟨functionInfiniteSlice F G φ (ιfin b * finite F G k), hφ.2.1 _⟩).val := by
      funext x
      change φ (ι (pair F M x b) * k) = φ (pair F G (ι∞ x * infinite F G k) (ιfin b * finite F G k))
      rw [translatedLeviRestriction_pair l]
    exact hEq ▸ h
  · obtain ⟨L, hL, hfix⟩ := hφ.2.2
    let bk := finite F G k
    let j := (MulAut.conj bk⁻¹).toMonoidHom.comp ιfin
    have hj : Continuous j :=
      (continuous_const.mul (M.continuous_affinePointsTarget Rfin (l ≫ p))).mul continuous_const
    refine ⟨L.comap j, hL.preimage hj, fun b hb m => ?_⟩
    have he : ι (ofFinite F M b) * k = k * ofFinite F G (j b) := by
      apply (split F G).injective
      simp only [split_apply, map_mul, infinite_map', finite_map, infinite_ofFinite,
        finite_ofFinite, map_one]
      apply Prod.ext
      · change 1 * infinite F G k = infinite F G k * 1
        rw [one_mul, mul_one]
      · change ιfin b * bk = bk * (bk⁻¹ * ιfin b * bk⁻¹⁻¹)
        rw [inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    change φ (ι (m * ofFinite F M b) * k) = φ (ι m * k)
    rw [map_mul, mul_assoc, he, ← mul_assoc, hfix _ hb]

set_option maxHeartbeats 1200000 in
/-- Parabolic restriction transfers one cofinite center annihilator to the actual Levi
and works for every finite slice of the fixed right translate. -/
theorem isCenterFiniteFunction_translatedLeviRestriction
    (hG : IsConnectedReductive G) (hp : IsParabolicSubgroup p)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hL : IsRationalLeviSubgroup l) (hmul : IsIso (subgroupMultiplication l iU))
    {d e : ℕ} (hsG : SmoothOfRelativeDimension d G.X.hom)
    (hsM : SmoothOfRelativeDimension e M.X.hom)
    (hcG : AdelicDifferentialCommutator F G hsG) (hcM : AdelicDifferentialCommutator F M hsM)
    {φ : Gₐ → ℂ} (hφ : IsAdelicSmoothFunction F G φ)
    (hInv : IsLeftInvariantUnder F G (parabolicUnipotentImage F p iU) φ)
    (hφZ : IsCenterFiniteFunction F G hsG hcG φ) (k : Gₐ) :
    IsCenterFiniteFunction F M hsM hcM (R k φ) := by
  let : IsClosedImmersion iU.hom.hom.left := hU.1.isClosedSubgroup
  let : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
  let : IsAffine P.X.left := isAffine_of_isAffineHom p.hom.hom.left
  let : IsAffine U.X.left := isAffine_of_isAffineHom iU.hom.hom.left
  obtain ⟨θ, hθ, hAct⟩ := parabolicLeviCenterRestriction F G P M U p iU l hG hp hU hL hmul
    hsG hsM hcG hcM (infinite F G k)
  obtain ⟨J, hJ, hann⟩ := hφZ
  obtain ⟨I, hI, hkill⟩ := exists_cofinite_center_ideal_of_leviRestriction l iU hcG hcM
    (infinite F G k) θ hθ hAct J hJ
  refine ⟨I, hI, fun z hz b hb => ?_⟩
  let c := ιfin b * finite F G k
  let f : InfinitePlotSmoothFunctions F G := ⟨functionInfiniteSlice F G φ c, hφ.2.1 c⟩
  have hfu (v : InfiniteAdelicGroupPoints F U) (x : InfiniteAdelicGroupPoints F G) :
      f.val (U.affinePointsTarget (iU ≫ p) R∞ v * x) = f.val x := by
    have he : pair F G (U.affinePointsTarget (iU ≫ p) R∞ v * x) c =
        map F U G (iU ≫ p) (ofInfinite F U v) * pair F G x c := by
      rw [map_ofInfinite, ofInfinite_eq_pair, pair_mul, one_mul]
    change φ (pair F G (U.affinePointsTarget (iU ≫ p) R∞ v * x) c) = φ (pair F G x c)
    rw [he]
    exact hInv _ ⟨ofInfinite F U v, rfl⟩ _
  have he : (⟨functionInfiniteSlice F M (R k φ) b, hb⟩ : InfinitePlotSmoothFunctions F M) =
      infiniteLeviRestriction (q := p) l (infinite F G k) f := by
    apply Subtype.ext
    funext x
    change φ (ι (pair F M x b) * k) = φ (pair F G (ι∞ x * infinite F G k) c)
    exact congrArg φ (translatedLeviRestriction_pair l k x b)
  exact he ▸ hkill f hfu (fun a ha => hann a ha c (hφ.2.1 c)) z hz

variable {K : Subgroup (AdelicGroupPoints F G)}

local notation "KM" => K.comap (ι).toMonoidHom
local notation "K∞" => K.comap (ofInfinite F G).toMonoidHom
local notation "KM∞" => (KM).comap (ofInfinite F M).toMonoidHom

set_option maxHeartbeats 750000 in
/-- Levi restriction at a compact translate preserves finiteness under the infinite compact. -/
theorem compactFinite_translatedLeviRestriction
    (hK : IsMaximalCompactSubgroup F G K) {φ : Gₐ → ℂ}
    (hφ : IsInfiniteSubgroupFiniteFunction F G K∞ φ) (k : K) :
    IsInfiniteSubgroupFiniteFunction F M KM∞ (R k.val φ) := by
  let V := Submodule.span ℂ (range fun t : K∞ => fun g : Gₐ => φ (g * ofInfinite F G t.val))
  let : FiniteDimensional ℂ V := hφ
  unfold IsInfiniteSubgroupFiniteFunction
  refine Submodule.finiteDimensional_of_le (show _ ≤ V.map (R k.val) from ?_)
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  let a := infinite F G k.val
  let s := a⁻¹ * ι∞ t.val * a
  have ha : a ∈ K∞ := ((hK.mem_iff k.val).mp k.property).1
  have ht : ι∞ t.val ∈ K∞ := by
    change ofInfinite F G (ι∞ t.val) ∈ K
    rw [← map_ofInfinite]
    exact t.property
  have hs : s ∈ K∞ := (K∞).mul_mem ((K∞).mul_mem ((K∞).inv_mem ha) ht) ha
  refine ⟨fun g => φ (g * ofInfinite F G s), Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩, ?_⟩
  funext m
  have he : ι (ofInfinite F M t.val) * k.val = k.val * ofInfinite F G s := by
    apply (split F G).injective
    rw [map_ofInfinite]
    simp only [split_apply, map_mul, infinite_ofInfinite, finite_ofInfinite]
    apply Prod.ext
    · change ι∞ t.val * a = a * (a⁻¹ * ι∞ t.val * a)
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    · change 1 * finite F G k.val = finite F G k.val * 1
      rw [one_mul, mul_one]
  change φ (ι m * k.val * ofInfinite F G s) = φ (ι (m * ofInfinite F M t.val) * k.val)
  rw [map_mul (ι) m (ofInfinite F M t.val), mul_assoc (ι m) (ι (ofInfinite F M t.val)), he, mul_assoc]

end Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} {N d e : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsG : SmoothOfRelativeDimension d G.X.hom) (hsM : SmoothOfRelativeDimension e (fam.M J).X.hom)
  (hcG : AdelicDifferentialCommutator F G hsG) (hcM : AdelicDifferentialCommutator F (fam.M J) hsM)

local notation "iM" => fam.l J ≫ fam.p J
local notation "KM" => K.comap (map F (fam.M J) G iM).toMonoidHom
local notation "K∞" => K.comap (ofInfinite F G).toMonoidHom
local notation "KM∞" => (KM).comap (ofInfinite F (fam.M J)).toMonoidHom

/-- Restriction of an automorphic parabolic form at a right compact translate gives an
automorphic function on the rational quotient of the actual Levi. -/
def AutomorphicLeviRestrictionStatement : Prop :=
  0 < N → IsMaximalCompactSubgroup F G K →
    ∀ φ : AdelicGroupPoints F G → ℂ,
      IsAutomorphicFunctionOn F G hsG hcG
        (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)) K∞ rho φ →
      ∀ k : K, IsAutomorphicFunctionOn F (fam.M J) hsM hcM (rationalSubgroup F (fam.M J))
        KM∞ (iM ≫ rho) (fam.leviFibre J φ k.val)

set_option maxHeartbeats 1100000 in
theorem automorphicLeviRestriction :
    fam.AutomorphicLeviRestrictionStatement (K := K) J rho hsG hsM hcG hcM := by
  intro hN hK φ hφ k
  let h := fam.isCompatible J
  let r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, h⟩
  have hmul := Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication r
    fam.connectedReductive (fam.isUnipotentRadical J)
  exact ⟨fam.isLeftInvariantUnder_leviFibre J hφ.1 k.val,
    isAdelicSmoothFunction_translatedLeviRestriction (fam.l J) hφ.2.1 k.val,
    compactFinite_translatedLeviRestriction (fam.l J) hK hφ.2.2.1 k,
    isCenterFiniteFunction_translatedLeviRestriction (fam.l J) (fam.iU J) fam.connectedReductive
      h.parabolic (fam.isUnipotentRadical J) h.levi hmul hsG hsM hcG hcM
      hφ.2.1 (fun x hx => hφ.1 x (Subgroup.mem_sup_left hx)) hφ.2.2.2.1 k.val,
    fam.hasModerateGrowthFunction_leviFibre hN J hφ.2.2.2.2 k.val⟩

end Langlands.Global.StandardParabolicFamily
