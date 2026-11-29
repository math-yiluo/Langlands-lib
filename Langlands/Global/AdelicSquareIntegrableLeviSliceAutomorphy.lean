import Langlands.Global.AdelicNormalizedLeviSliceL2
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction
import Langlands.Global.AdelicSquareIntegrableHeightExpansion
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.AdelicHeightMinimumLeviRestriction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Automorphic.GroupSchemeHarishChandraLeviRestriction

/-! # Automorphy of normalized Levi slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints
  Automorphic.GroupSchemeFunctions RestrictionSplitCentre RepresentationGrowth

section Restriction

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine U.X.left]
  {K : Subgroup (AdelicGroupPoints F G)}
  {N d e : ℕ} {rho : MatrixRepresentation G (Fin N)}
  {hsG : SmoothOfRelativeDimension d G.X.hom} {hsM : SmoothOfRelativeDimension e M.X.hom}
  {hcG : AdelicDifferentialCommutator F G hsG} {hcM : AdelicDifferentialCommutator F M hsM}
  {p : P ⟶ G} {iU : U ⟶ P} {l : M ⟶ P} {φ : AdelicGroupPoints F G → ℂ}

local notation "Gₐ" => AdelicGroupPoints F G
local notation "Mₐ" => AdelicGroupPoints F M
local notation "R∞" => CommAlgCat.of F (InfiniteAdeleRing F)
local notation "Rf" => CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (l ≫ p)).toMonoidHom

set_option maxHeartbeats 3500000 in
/-- Restriction of an automorphic inducing function to the Levi after a right compact
translate preserves automorphy for the pullback compact and matrix representation. -/
theorem isAutomorphicFunctionOn_translatedLeviRestriction
    (hG : IsConnectedReductive G) (hp : IsParabolicSubgroup p)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hl : IsRationalLeviSubgroup l)
    (hK : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (hφ : IsAutomorphicFunctionOn F G hsG hcG (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ) (k : K) :
    IsAutomorphicFunctionOn F M hsM hcM (AdelicGroupPoints.rationalSubgroup F M)
      ((KM).comap (ofInfinite F M).toMonoidHom) (rho.restrict (l ≫ p))
      (translatedLeviRestriction (q := p) l k.val φ) := by
  classical
  let j := map F M G (l ≫ p)
  let jInf := M.affinePointsTarget (l ≫ p) R∞
  let jf := M.affinePointsTarget (l ≫ p) Rf
  let a := infinite F G k.val
  let b := finite F G k.val
  let f := translatedLeviRestriction (q := p) l k.val φ
  obtain ⟨hleft, hsm, hKfinite, hCtr, hgr⟩ := hφ
  have hpair (x : InfiniteAdelicGroupPoints F M) (y : FiniteAdelicGroupPoints F M) :
      j (pair F M x y) = pair F G (jInf x) (jf y) := by
    have hInf (g : Mₐ) : infinite F G (j g) = jInf (infinite F M g) :=
      DFunLike.congr_fun (M.affinePointsTarget_naturality (l ≫ p) (CommAlgCat.ofHom
        (AlgHom.fst F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))) g
    apply (split F G).injective
    simp only [j, jf, split_apply, show ∀ g : Mₐ,
      infinite F G (map F M G (l ≫ p) g) = jInf (infinite F M g) from hInf,
      finite_map, infinite_pair, finite_pair]
  let v (y : FiniteAdelicGroupPoints F M) : InfinitePlotSmoothFunctions F G :=
    ⟨functionInfiniteSlice F G φ (jf y * b), hsm.2.1 (jf y * b)⟩
  have hSlice (y : FiniteAdelicGroupPoints F M) :
      functionInfiniteSlice F M f y = (infiniteLeviRestriction (q := p) l a (v y)).val := by
    funext x
    change φ (j (pair F M x y) * k.val) = φ (pair F G (jInf x * a) (jf y * b))
    rw [hpair]
    conv_lhs => rw [← pair_projections F G k.val]
    rw [pair_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩ m
    change φ (j (rational F M q * m) * k.val) = φ (j m * k.val)
    rw [map_mul, mul_assoc]
    exact hleft _ (Subgroup.mem_sup_right ⟨q, rfl⟩) _
  · obtain ⟨L, hLo, hL⟩ := hsm.2.2
    let c := (MulAut.conj b⁻¹).toMonoidHom.comp jf
    have hc : Continuous c :=
      (IsTopologicalGroup.continuous_conj b⁻¹).comp (M.continuous_affinePointsTarget Rf (l ≫ p))
    refine ⟨hsm.1.comp (j.continuous.mul continuous_const),
      fun y => (hSlice y).symm ▸ (infiniteLeviRestriction (q := p) l a (v y)).property,
      L.comap c, hLo.preimage hc, fun y hy m => ?_⟩
    have hy' : c y ∈ L := hy
    have hmap : j (ofFinite F M y) = ofFinite F G (jf y) := by
      rw [ofFinite_eq_pair, hpair, map_one, ofFinite_eq_pair]
    have hconj : jf y * b = b * c y := by
      change jf y * b = b * (b⁻¹ * jf y * (b⁻¹)⁻¹)
      group
    change φ (j (m * ofFinite F M y) * k.val) = φ (j m * k.val)
    rw [map_mul, hmap, mul_assoc]
    have he : ofFinite F G (jf y) * k.val = k.val * ofFinite F G (c y) := by
      rw [← pair_projections F G k.val, ofFinite_eq_pair, ofFinite_eq_pair,
        pair_mul, pair_mul, one_mul, mul_one, hconj]
    rw [he, ← mul_assoc, hL _ hy']
  · let W := Submodule.span ℂ (Set.range fun s : K => fun g : Gₐ => φ (g * s.val))
    let : FiniteDimensional ℂ W :=
      finiteDimensional_compactRightTranslateSpan_of_adelicSmooth hK hsm hKfinite
    let R := translatedLeviRestriction (q := p) l (1 : Gₐ)
    apply Submodule.finiteDimensional_of_le (S₂ := W.map R)
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let t : K := ⟨j (ofInfinite F M s.val), s.property⟩
    refine ⟨_, Submodule.subset_span ⟨t * k, rfl⟩, funext fun m => ?_⟩
    change φ (j m * 1 * (j (ofInfinite F M s.val) * k.val)) =
      φ (j (m * ofInfinite F M s.val) * k.val)
    rw [mul_one, map_mul, mul_assoc]
  · obtain ⟨J, hJ, hAnn⟩ := hCtr
    obtain ⟨Pz, hPz, hAction⟩ := parabolicLeviCenterRestriction F G P M U p iU l
      hG hp hU hl (hl.isIso_subgroupMultiplication_of_radical hU) hsG hsM hcG hcM a
    obtain ⟨I, hI, hKill⟩ := exists_cofinite_center_ideal_of_leviRestriction (q := p) l iU
      hcG hcM a Pz hPz hAction J hJ
    refine ⟨I, hI, fun z hz y hy => ?_⟩
    rw [show (⟨functionInfiniteSlice F M f y, hy⟩ : InfinitePlotSmoothFunctions F M) =
      infiniteLeviRestriction (q := p) l a (v y) from Subtype.ext (hSlice y)]
    exact hKill (v y)
      (functionInfiniteSlice_unipotent_mul iU (fun x hx => hleft x (Subgroup.mem_sup_left hx)) _)
      (fun w hw => hAnn w hw _ _) z hz
  · change HasModerateGrowthFunction F M (rho.restrict (l ≫ p)) f
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have : Subsingleton Gₐ :=
        ⟨fun _ _ => (isClosedEmbedding_adelicMatrix F G rho hrho).injective
          (Units.ext (Matrix.ext fun i => Fin.elim0 i))⟩
      refine ⟨‖φ 1‖ + 1, by positivity, 0, fun m => ?_⟩
      change ‖φ (j m * k.val)‖ ≤ _
      rw [Subsingleton.elim (j m * k.val) (1 : Gₐ), Real.rpow_zero, mul_one]
      linarith
    · obtain ⟨r, -, hg⟩ := HasModerateGrowthFunction.exists_compact_mul_le_height hgr
      obtain ⟨C, hC, hbound⟩ := hg {k.val} isCompact_singleton
      let B : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
      have hB : 0 < B := pow_pos (Nat.cast_pos.mpr hN) _
      refine ⟨C * B ^ r, mul_pos hC (Real.rpow_pos_of_pos hB _), r, fun m => ?_⟩
      calc
        ‖f m‖ ≤ C * adelicHeightAtLeastOne (rho.restrict (l ≫ p)) m ^ r := by
          simpa only [f, translatedLeviRestriction_apply, adelicHeightAtLeastOne, adelicHeight,
            adelicMatrix_restrict] using hbound (j m) k.val rfl
        _ = _ := by
          rw [adelicHeightAtLeastOne_eq hN, adelicHeight_eq_scalar_mul_sourceNorm,
            Real.mul_rpow hB.le (adelicSourceNorm_pos F M _ hN m).le, mul_assoc]

end Restriction

/-- Each normalized slice at a point of the Iwasawa compact is automorphic on the rational
Levi quotient for the inherited compact and the restricted matrix embedding. -/
def SquareIntegrableLeviSliceAutomorphyStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (K : Subgroup (AdelicGroupPoints F G))
    (h₀ : IsIwasawaCompact (fam.p fam.bot) K),
    IsMaximalCompactSubgroup F G K →
    (∀ J : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M J)
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsG : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
      ∀ (I : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
        IsSquareIntegrableInducedForm K h₀.isCompact rho hsG
          (adelicDifferentialCommutator_of_smooth F G hsG) (fam.p I) (fam.iU I) (fam.l I) φ →
        ∀ k : K,
          IsAutomorphicFunctionOn F (fam.M I) (fam.leviSmooth I)
            (adelicDifferentialCommutator_of_smooth F (fam.M I) (fam.leviSmooth I))
            (AdelicGroupPoints.rationalSubgroup F (fam.M I))
            ((K.comap (map F (fam.M I) G (fam.l I ≫ fam.p I)).toMonoidHom).comap
              (ofInfinite F (fam.M I)).toMonoidHom)
            (rho.restrict (fam.l I ≫ fam.p I))
            (fun m => normalizedLeviValue (fam.p I) (fam.l I) φ m k.val)

set_option maxHeartbeats 1300000 in
theorem squareIntegrableLeviSliceAutomorphy : SquareIntegrableLeviSliceAutomorphyStatement := by
  intro F _ _ G _ _ _ fam K h₀ hMax hLevi N d rho hsG hrho I φ hφ k
  let : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I
  let hK := fam.isIwasawaCompact_of_bot h₀ I
  let lam := -halfModulusParameter F (fam.P I)
  have ht := (parameterTwistAutomorphyReduction
    (parameterTwistCenterFiniteReduction parabolicLeviCenterRestriction))
    F G fam I K hK hMax h₀ hLevi rho hsG hrho φ hφ.1 lam
  have hR := isAutomorphicFunctionOn_translatedLeviRestriction
    (hsM := fam.leviSmooth I)
    (hcM := adelicDifferentialCommutator_of_smooth F (fam.M I) (fam.leviSmooth I))
    fam.connectedReductive (fam.isCompatible I).parabolic (fam.isUnipotentRadical I)
    (fam.isCompatible I).levi hMax hrho ht k
  have heq : translatedLeviRestriction (q := fam.p I) (fam.l I) k.val
      (hK.parameterTwist φ lam) = fun m => normalizedLeviValue (fam.p I) (fam.l I) φ m k.val := by
    funext m
    rw [translatedLeviRestriction_apply, map_comp_apply_of_hom, IsIwasawaCompact.parameterTwist,
      hK.heightPower_map_mul, IsIwasawaCompact.heightPower, hK.height_of_mem k.property,
      map_zero, Complex.exp_zero, mul_one, normalizedLeviValue, mul_comm]
  rwa [heq] at hR

end Langlands.Global
