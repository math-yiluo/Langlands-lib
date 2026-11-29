import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicHeightMinimumLeviRestriction
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction
import Langlands.Global.AdelicEisensteinGrowthBound

/-! # Automorphy of translated Levi restrictions -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.AdelicGroupPoints

open GroupScheme Automorphic.GroupSchemeFunctions InfiniteAdelicGroupPoints RepresentationGrowth

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left]
  {p : P ⟶ G} (l : M ⟶ P) (iU : U ⟶ P)

local notation "j" => l ≫ p
local notation "jA" => map F M G j
local notation "j∞" => M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))
local notation "jf" => M.affinePointsTarget j (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F))
local notation "GA" => AdelicGroupPoints F G
local notation "MA" => AdelicGroupPoints F M

private theorem map_leviPair (a : InfiniteAdelicGroupPoints F M) (b : FiniteAdelicGroupPoints F M) :
    jA (pair F M a b) = pair F G (j∞ a) (jf b) := by
  apply (split F G).injective
  have hInf (a : MA) : infinite F G (jA a) = j∞ (infinite F M a) :=
    DFunLike.congr_fun (M.affinePointsTarget_naturality j
      (CommAlgCat.ofHom (AlgHom.fst F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))) a
  simp only [split_apply, hInf, finite_map, infinite_pair, finite_pair]

private theorem map_finiteLevi (b : FiniteAdelicGroupPoints F M) :
    jA (ofFinite F M b) = ofFinite F G (jf b) := by
  simp only [ofFinite_eq_pair, map_leviPair, map_one]

omit [IsAffine G.X.left] [IsAffine M.X.left] in
private theorem hasModerateGrowthFunction_leviPullback {N : ℕ}
    {rho : MatrixRepresentation G (Fin N)} {f : GA → ℂ}
    (hf : HasModerateGrowthFunction F G rho f) (k : GA) :
    HasModerateGrowthFunction F M (rho.restrict j) (fun m => f (jA m * k)) := by
  obtain ⟨r, _, h⟩ := HasModerateGrowthFunction.exists_compact_mul_le_height hf
  obtain ⟨C, hC, hbound⟩ := h {k} isCompact_singleton
  have hb (m : MA) :
      ‖f (jA m * k)‖ ≤ C * adelicHeightAtLeastOne (rho.restrict j) m ^ r := by
    simpa only [adelicHeightAtLeastOne, adelicHeight, adelicMatrix_restrict] using
      hbound (jA m) k rfl
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hm (x : MA) : adelicMatrix F M (rho.restrict j) x = 1 := by
      apply Units.ext
      ext a b
      exact Fin.elim0 a
    let B := max 1 (AdelicMatrixHeight.height F 0 1)
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨C * B ^ r, mul_pos hC (Real.rpow_pos_of_pos hB _), 0, fun m => ?_⟩
    simpa only [Real.rpow_zero, mul_one, adelicHeightAtLeastOne, adelicHeight, hm, B] using hb m
  · let D : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
    have hD : 0 < D := pow_pos (Nat.cast_pos.mpr hN) _
    refine ⟨C * D ^ r, mul_pos hC (Real.rpow_pos_of_pos hD _), r, fun m => ?_⟩
    calc
      _ ≤ C * adelicHeightAtLeastOne (rho.restrict j) m ^ r := hb m
      _ = _ := by
        rw [adelicHeightAtLeastOne_eq hN, adelicHeight_eq_scalar_mul_sourceNorm,
          Real.mul_rpow hD.le (adelicSourceNorm_pos F M (rho.restrict j) hN m).le, mul_assoc]

variable {d e N : ℕ}
  (hsG : SmoothOfRelativeDimension d G.X.hom) (hcG : AdelicDifferentialCommutator F G hsG)
  (hsM : SmoothOfRelativeDimension e M.X.hom) (hcM : AdelicDifferentialCommutator F M hsM)
  (rho : MatrixRepresentation G (Fin N))

/-- Restricting a compact translate to the Levi preserves the automorphic conditions.
The ambient left-invariance subgroup must contain the radical and the image of the
inner left-invariance subgroup. The infinite Levi compact must map into the ambient one. -/
def AutomorphicLeviPullbackStatement : Prop :=
  IsConnectedReductive G → IsParabolicSubgroup p →
  LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l →
  IsIso (subgroupMultiplication l iU) →
  ∀ (ΓG : Subgroup GA) (ΓM : Subgroup MA)
    (KG : Subgroup (InfiniteAdelicGroupPoints F G))
    (KM : Subgroup (InfiniteAdelicGroupPoints F M)),
    parabolicUnipotentImage F p iU ≤ ΓG →
    (∀ a ∈ ΓM, jA a ∈ ΓG) →
    (∀ a ∈ KM, j∞ a ∈ KG) →
    ∀ (k : GA), infinite F G k ∈ KG →
    ∀ (f : GA → ℂ), IsAutomorphicFunctionOn F G hsG hcG ΓG KG rho f →
      IsAutomorphicFunctionOn F M hsM hcM ΓM KM (rho.restrict j) (fun m => f (jA m * k))

set_option maxHeartbeats 2600000 in
theorem automorphicLeviPullback : AutomorphicLeviPullbackStatement (p := p) l iU hsG hcG hsM hcM rho := by
  intro hG hp hU hl hsplit ΓG ΓM KG KM hrad hΓ hKM k hk f hf
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffineHom P.X.hom := hp.isClosedSubgroup.isAffineHom
  let : IsAffineHom U.X.hom := hU.1.isClosedSubgroup.isAffineHom
  let : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  let g : MA → ℂ := fun m => f (jA m * k)
  let a := infinite F G k
  let b := finite F G k
  let Lvl (bM : FiniteAdelicGroupPoints F M) := jf bM * b
  let fSlice (bM : FiniteAdelicGroupPoints F M) : InfinitePlotSmoothFunctions F G :=
    ⟨functionInfiniteSlice F G f (Lvl bM), hf.2.1.2.1 (Lvl bM)⟩
  have hs (bM : FiniteAdelicGroupPoints F M) : functionInfiniteSlice F M g bM =
      (infiniteLeviRestriction (q := p) l a (fSlice bM)).val := by
    funext x
    change f (jA (pair F M x bM) * k) = f (pair F G (j∞ x * a) (Lvl bM))
    rw [map_leviPair, pair_mul_right]
  refine ⟨?_, ?_, ?_, ?_, hasModerateGrowthFunction_leviPullback (p := p) l hf.2.2.2.2 k⟩
  · intro x hx m
    dsimp only [g]
    rw [map_mul, mul_assoc]
    exact hf.1 _ (hΓ x hx) _
  · obtain ⟨hc, _, V, hVo, hV⟩ := hf.2.1
    let σ := (MulAut.conj b⁻¹).toMonoidHom.comp jf
    refine ⟨hc.comp ((jA).continuous.mul continuous_const), fun bM =>
      (hs bM).symm ▸ (infiniteLeviRestriction (q := p) l a (fSlice bM)).property,
      V.comap σ, hVo.preimage ?_, ?_⟩
    · exact (IsTopologicalGroup.continuous_conj b⁻¹).comp (M.continuous_affinePointsTarget _ j)
    · intro x hx m
      have hmem : σ x ∈ V := hx
      have hconj : jA (ofFinite F M x) * k = k * ofFinite F G (σ x) := by
        rw [map_finiteLevi]
        have hK : k = pair F G a b := (pair_projections F G k).symm
        rw [hK, ofFinite_eq_pair, ofFinite_eq_pair, pair_mul, pair_mul, one_mul, mul_one]
        simp only [σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
        change pair F G a (jf x * b) = pair F G a (b * (b⁻¹ * jf x * b))
        congr 1
        group
      change f (jA (m * ofFinite F M x) * k) = f (jA m * k)
      rw [map_mul, mul_assoc, hconj, ← mul_assoc]
      exact hV _ hmem _
  · let T : (GA → ℂ) →ₗ[ℂ] (MA → ℂ) := LinearMap.funLeft ℂ ℂ (fun m => jA m * k)
    let W := Submodule.span ℂ (Set.range fun x : KG => fun y : GA => f (y * ofInfinite F G x))
    let : FiniteDimensional ℂ W := hf.2.2.1
    apply Submodule.finiteDimensional_of_le (S₂ := W.map T)
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    let c : KG := ⟨a⁻¹ * j∞ x.val * a, KG.mul_mem (KG.mul_mem (KG.inv_mem hk) (hKM _ x.property)) hk⟩
    refine ⟨_, Submodule.subset_span ⟨c, rfl⟩, funext fun m => ?_⟩
    change f ((jA m * k) * ofInfinite F G c.val) = f (jA (m * ofInfinite F M x.val) * k)
    have he : k * ofInfinite F G c.val = jA (ofInfinite F M x.val) * k := by
      have hK : k = pair F G a b := (pair_projections F G k).symm
      rw [hK, map_ofInfinite, ofInfinite_eq_pair, ofInfinite_eq_pair, pair_mul, pair_mul,
        mul_one, one_mul]
      change pair F G (a * (a⁻¹ * j∞ x.val * a)) b = pair F G (j∞ x.val * a) b
      congr 1
      group
    rw [mul_assoc, he, map_mul, mul_assoc]
  · obtain ⟨Z, hZ, hann⟩ := hf.2.2.2.1
    obtain ⟨pz, hpz, hAct⟩ :=
      parabolicLeviCenterRestriction F G P M U p iU l hG hp hU hl hsplit hsG hsM hcG hcM a
    obtain ⟨I, hI, hAnn⟩ := exists_cofinite_center_ideal_of_leviRestriction l iU hcG hcM a pz hpz hAct Z hZ
    refine ⟨I, hI, fun z hz bM hp => ?_⟩
    have hfib : (⟨functionInfiniteSlice F M g bM, hp⟩ : InfinitePlotSmoothFunctions F M) =
        infiniteLeviRestriction (q := p) l a (fSlice bM) := Subtype.ext (hs bM)
    rw [hfib]
    apply hAnn (fSlice bM) (fun v x => ?_) (fun y hy => hann y hy (Lvl bM) _) z hz
    exact functionInfiniteSlice_unipotent_mul iU (fun u hu y => hf.1 u (hrad hu) y) (Lvl bM) v x

end Langlands.Global.AdelicGroupPoints
