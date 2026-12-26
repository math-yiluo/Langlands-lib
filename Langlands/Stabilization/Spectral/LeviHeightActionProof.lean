import Langlands.Stabilization.Spectral.LeviHeightAction
import Langlands.Global.AdelicInducedInnerProductGramCoordinateProof
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicIntertwiningNormalizedLevi
import Langlands.Global.AdelicSplitCentreUnitaryCharacter
import Langlands.Global.AdelicRankOneGaloisOrbitHeight
import Langlands.Global.AdelicProperParabolicCentralRay
import Langlands.Global.AdelicGroupParabolicSpectrumReduction
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Reductive.RationalPointDensityProof
import Langlands.Global.AdelicRelativeAmbientParameterProduct
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralProduct
import Langlands.GroupScheme.Rational.MaximalLeviDynamicReduction
import Langlands.GroupScheme.Lie.AdjointDeterminantReductiveStatement

/-! # Rational twisted normalizers on the height coordinates of a Levi subgroup -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.Global.RestrictionSplitCentre GaloisPointComparison

namespace LeviHeight

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (X : InducingParabolic D M)

local notation "V" => Fin X.n → ℝ
local notation "j" => X.l ≫ X.p
local notation "jA" => AdelicGroupPoints.map F M G j

/-- The Levi projection and the parabolic parameter chart identify the full dual
of the rational characters of `M` with the height coordinates. -/
private def chart : RealCharacterDual F M ≃ₗ[ℝ] (V) :=
  LinearEquiv.ofBijective ((coordinates X).comp (realCharacterDualMap F M X.P X.l))
    ⟨(InducedInnerProductSesquilinear.coordinateMap_injective X.e).comp
      (InducedInnerProductSesquilinear.realCharacterDualMap_injective X.l X.hπ),
     (InducedInnerProductGram.coordinateMap_surjective X.e).comp
      (InducedInnerProductGram.realCharacterDualMap_surjective_of_levi X.r.isCompatible.levi)⟩

private theorem height_eq (m : AdelicGroupPoints F M) :
    height X m = chart X (characterLog F M m) := by
  rw [height, characterLog_map]
  rfl

private theorem height_onto (v : V) :
    ∃ m ∈ canonicalSubgroup F M, height X m = v := by
  obtain ⟨z, hz⟩ := (positiveCentreLogEquiv F M X.r.isCompatible.levi.isConnectedReductive).surjective
    (Multiplicative.ofAdd ((chart X).symm v))
  rw [positiveCentreLogEquiv_apply] at hz
  change characterLog F M z.val = (chart X).symm v at hz
  exact ⟨z.val, z.property, by rw [height_eq, hz, LinearEquiv.apply_symm_apply]⟩

private theorem closed : IsClosedSubgroup (j) :=
  X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup

private theorem injective : Function.Injective (jA) := by
  let := (closed X).mono
  let : Mono (j).hom.hom := Over.mono_of_mono_left _
  intro m n h
  exact (cancel_mono ((j).hom.hom)).mp h

private theorem rational_map {L : GroupScheme (Spec (CommRingCat.of F))} (f : L ⟶ G)
    (x : rationalPoints L) :
    rational F G (rationalCoeffEquiv F G (rationalPoints.map f x)) =
      map F L G f (rational F L (rationalCoeffEquiv F L x)) := by
  rw [rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (rational_naturality F L f) _

private theorem range_le {L : GroupScheme (Spec (CommRingCat.of F))}
    (hL : IsConnectedReductive L) (f : L ⟶ G) {K : GroupScheme (Spec (CommRingCat.of F))}
    (g : K ⟶ G) (hg : IsClosedSubgroup g)
    (h : ∀ x, ∃ y, map F K G g (rational F K y) = map F L G f (rational F L x)) :
    SubgroupFunctor.range f ≤ SubgroupFunctor.range g := by
  let := hL.smooth
  let := Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ L.X.hom
  apply SubgroupFunctor.range_le_of_dense_rationalPoints (reductiveRationalPointDensity F L hL) hg
  rintro _ ⟨x, rfl⟩
  change rationalPoints L at x
  obtain ⟨y, hy⟩ := h (rationalCoeffEquiv F L x)
  obtain ⟨y, rfl⟩ := (rationalCoeffEquiv F K).surjective y
  rw [← rational_map, ← rational_map] at hy
  exact ⟨y, (rationalCoeffEquiv F G).injective (rational_injective F G hy)⟩

private theorem map_id_apply {L : GroupScheme (Spec (CommRingCat.of F))}
    (m : AdelicGroupPoints F L) : map F L L (𝟙 L) m = m := by
  simp only [map_apply, affinePointsTarget_apply, Grp.id_hom_hom, Category.comp_id]

private theorem mf_full_iff :
    parabolicLeviRationalImage F X.p X.l = AdelicGroupPoints.rationalSubgroup F G ↔
      SubgroupFunctor.range X.p = ⊤ := by
  constructor
  · intro h
    have hle : SubgroupFunctor.range (𝟙 G) ≤ SubgroupFunctor.range (j) := by
      apply range_le D.hG _ _ (closed X)
      intro x
      rw [map_id_apply]
      have hx : rational F G x ∈ parabolicLeviRationalImage F X.p X.l := by
        rw [h]
        exact ⟨x, rfl⟩
      exact hx
    rw [SubgroupFunctor.range_id] at hle
    exact le_antisymm (fun _ => le_top) (hle.trans (SubgroupFunctor.range_le_of_factor X.l rfl))
  · intro hp
    let := isIso_of_full_range X.p (Over.mono_of_mono_left _) hp
    let := X.r.isCompatible.levi.isIso_of_isIso_parabolic (p := X.p) D.hG
    refine le_antisymm (parabolicLeviRationalImage_le X) ?_
    rintro _ ⟨x, rfl⟩
    let u := inv (j)
    refine ⟨G.affinePointsTarget u (CommAlgCat.of F F) x, ?_⟩
    change (jA) (rational F M (G.affinePointsTarget u (CommAlgCat.of F F) x)) = rational F G x
    have he : rational F M (G.affinePointsTarget u (CommAlgCat.of F F) x) =
        map F G M u (rational F G x) := DFunLike.congr_fun (rational_naturality F G u) _
    rw [he, ← map_comp_apply_of_hom, show u ≫ (j) = 𝟙 G from IsIso.inv_hom_id _, map_id_apply]

/-- The logarithmic modulus kills the ambient central heights. -/
private theorem central_modulus (m : AdelicGroupPoints F M) (hm : (jA) m ∈ canonicalSubgroup F G) :
    characterLog F X.P (map F M X.P X.l m) (Lie.adjointDeterminantCharacter X.P) = 0 := by
  let k := splitCentreParabolicLift X.r
  have hk : k ≫ X.p = canonicalComponent F G := splitCentreParabolicLift_comp X.r
  let : Mono X.p.hom.hom := Over.mono_of_mono_left _
  let : IsAffineHom (canonicalTorus F G).X.hom :=
    (isSplitComponent_canonicalComponent F G).1.1.1.isAffineHom
  let : IsAffine (canonicalTorus F G).X.left := isAffine_of_isAffineHom (canonicalTorus F G).X.hom
  have hkc : IsCentral k := CoverPreimage.isCentral_of_comp_mono
    (isSplitComponent_canonicalComponent F G).isCentralSplitTorus.isCentral X.p k hk
  rw [canonicalSubgroup_eq_imageSubgroup] at hm
  obtain ⟨t, _, ht⟩ := hm
  change map F (canonicalTorus F G).toGrp G (canonicalComponent F G) t = (jA) m at ht
  rw [← hk, map_comp_apply_of_hom, map_comp_apply_of_hom] at ht
  have ht' : map F (canonicalTorus F G).toGrp X.P k t = map F M X.P X.l m :=
    (cancel_mono X.p.hom.hom).mp ht
  rw [← ht', characterLog_map]
  change characterLog F _ t (characterRestrict k (Lie.adjointDeterminantCharacter X.P)) = 0
  rw [Lie.adjointDeterminantCharacter_restrict_eq_zero_of_isCentral _ _ hkc]
  exact AddMonoidHom.map_zero (characterLog F (canonicalTorus F G).toGrp t)

private theorem heights_full_iff :
    centralHeights X = ⊤ ↔ SubgroupFunctor.range X.p = ⊤ := by
  constructor
  · intro ht
    by_contra hp
    let χ := Lie.adjointDeterminantCharacter X.P
    let E : RealCharacterDual F X.P ≃ₗ[ℝ] (V) := LinearEquiv.ofBijective (coordinates X)
      ⟨InducedInnerProductSesquilinear.coordinateMap_injective X.e,
       InducedInnerProductGram.coordinateMap_surjective X.e⟩
    let L := (dualEval F X.P χ).comp E.symm.toLinearMap
    have hle : centralHeights X ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m, hm, rfl⟩
      apply LinearMap.mem_ker.mpr
      change E.symm (E (characterLog F X.P (map F M X.P X.l m))) χ = 0
      rw [LinearEquiv.symm_apply_apply]
      exact central_modulus X m hm
    let pairing := (latticePairing X.A).flip X.r.splitComponentCocharacter
    let restriction := (rationalCharacters.equivCharacterLattice X.A).toAddMonoidHom.comp
      (characterRestrict (X.a ≫ X.l))
    let v : RealCharacterDual F X.P :=
      (Int.castAddHom ℝ).comp (pairing.toAddMonoidHom.comp restriction)
    have hv : 0 < v χ := by
      change 0 < (pairing (rationalCharacters.equivCharacterLattice X.A
        (characterRestrict (X.a ≫ X.l) χ)) : ℝ)
      exact_mod_cast parabolicModulus_positive_on_definingCocharacter X.r D.hG hp
    have hz := LinearMap.mem_ker.mp (hle (show E v ∈ centralHeights X by rw [ht]; trivial))
    change E.symm (E v) χ = 0 at hz
    rw [LinearEquiv.symm_apply_apply] at hz
    exact hv.ne' hz
  · intro hp
    let := isIso_of_full_range X.p (Over.mono_of_mono_left _) hp
    let := X.r.isCompatible.levi.isIso_of_isIso_parabolic (p := X.p) D.hG
    apply top_unique
    intro v _
    obtain ⟨m, hm, rfl⟩ := height_onto X v
    exact Submodule.subset_span ⟨m, map_mem_canonicalSubgroup (asIso (j)) hm, rfl⟩

variable {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G} {d : AdelicGroupPoints F G}

/-- Rational normalization determines a scheme isomorphism of the Levi, by density
in both of the closed subgroup images being compared. -/
private theorem lift_normalizer (hθ : IsGeometricTwist (F := F) (G := G) θ)
    (hd : d ∈ twistedNormalizer (AdelicGroupPoints.rationalSubgroup F G) (parabolicLeviRationalImage F X.p X.l) θ) :
    ∃ e : M ≅ M, ∀ m, (jA) (map F M M e.hom m) = adjoint θ d ((jA) m) := by
  obtain ⟨t, ht⟩ := hθ.1
  have hnorm := hd.2
  obtain ⟨δ, hδ⟩ : ∃ x, rational F G x = d := hd.1
  subst d
  obtain ⟨δ, rfl⟩ := (rationalCoeffEquiv F G).surjective δ
  let d₀ := rational F G (rationalCoeffEquiv F G δ)
  let u := t ≪≫ G.innerIso δ
  let f := (j) ≫ u.hom
  have hf : IsClosedSubgroup f := (closed X).comp_iso u
  have hact (m : AdelicGroupPoints F M) : map F M G f m = adjoint θ d₀ ((jA) m) := by
    change map F M G ((j) ≫ t.hom ≫ (G.innerIso δ).hom) m = _
    rw [map_comp_apply_of_hom (j), map_comp_apply_of_hom t.hom, map_innerIso_hom, adjoint_apply, ht]
  have hr : SubgroupFunctor.range f = SubgroupFunctor.range (j) := by
    apply le_antisymm
    · apply range_le X.r.isCompatible.levi.isConnectedReductive _ _ (closed X)
      intro x
      rw [hact]
      have hx : adjoint θ d₀ ((jA) (rational F M x)) ∈ parabolicLeviRationalImage F X.p X.l := by
        apply le_of_eq hnorm
        exact ⟨_, ⟨x, rfl⟩, rfl⟩
      exact hx
    · apply range_le X.r.isCompatible.levi.isConnectedReductive _ _ hf
      intro x
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := le_of_eq hnorm.symm
        (show (jA) (rational F M x) ∈ parabolicLeviRationalImage F X.p X.l from ⟨x, rfl⟩)
      exact ⟨y, (hact _).trans hy⟩
  let e := hf.sourceIsoOfRangeEq (closed X) hr
  have he : e.hom ≫ (j) = f := hf.sourceIsoOfRangeEq_hom_comp (closed X) hr
  refine ⟨e, fun m => ?_⟩
  rw [← map_comp_apply_of_hom, he]
  exact hact _

private theorem twist_mem (hθ : IsGeometricTwist (F := F) (G := G) θ)
    {z : AdelicGroupPoints F G} (hz : z ∈ canonicalSubgroup F G) : θ z ∈ canonicalSubgroup F G := by
  obtain ⟨t, ht⟩ := hθ.1
  rw [ht]
  exact map_mem_canonicalSubgroup t hz

private theorem twist_central (hθ : IsGeometricTwist (F := F) (G := G) θ)
    {z : AdelicGroupPoints F G} (hz : z ∈ canonicalSubgroup F G) : adjoint θ d z = θ z := by
  have hc := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G (twist_mem hθ hz)) d
  rw [adjoint_apply, hc, mul_inv_cancel_right]

private theorem transport (hθ : IsGeometricTwist (F := F) (G := G) θ)
    (e : M ≅ M) (he : ∀ m, (jA) (map F M M e.hom m) = adjoint θ d ((jA) m)) :
    (∃! B, IsAction X θ d B) ∧ Function.Bijective (action X θ d) := by
  let B := (chart X).toLinearMap.comp
    ((realCharacterDualMap F M M e.hom).comp (chart X).symm.toLinearMap)
  have hB (m) : B (height X m) = height X (map F M M e.hom m) := by
    simp only [B, height_eq, characterLog_map, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  have hact : IsAction X θ d B := by
    constructor
    · apply Submodule.span_le.mpr
      rintro _ ⟨m, hm, rfl⟩
      change B (height X m) ∈ centralHeights X
      rw [hB]
      apply Submodule.subset_span
      refine ⟨_, ?_, rfl⟩
      change (jA) (map F M M e.hom m) ∈ canonicalSubgroup F G
      rw [he, twist_central hθ hm]
      exact twist_mem hθ hm
    · intro m m' hm
      rw [hB, injective X ((he m).trans hm.symm)]
  have huniq (C) (hC : IsAction X θ d C) : C = B := by
    apply LinearMap.ext
    intro v
    obtain ⟨m, _, rfl⟩ := height_onto X v
    exact (hC.2 _ _ (he m)).trans (hB m).symm
  refine ⟨⟨B, hact, huniq⟩, ?_⟩
  rw [action_eq_of_unique X hact huniq]
  have hsurj : Function.Surjective B := by
    intro v
    obtain ⟨m, _, rfl⟩ := height_onto X v
    refine ⟨height X (map F M M e.inv m), ?_⟩
    rw [hB, ← map_comp_apply_of_hom, e.inv_hom_id, map_id_apply]
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

section Linear

variable {E : Type} [AddCommGroup E] [Module ℝ E] (B : E →ₗ[ℝ] E)

/-- The unnormalized sum over the first `k` iterates. -/
private def orbitSum : ℕ → E →ₗ[ℝ] E
  | 0 => 0
  | k + 1 => B.comp (orbitSum k) + LinearMap.id

private theorem orbitSum_succ (k : ℕ) (x : E) :
    orbitSum B (k+1) x = B (orbitSum B k x) + x := by
  rw [orbitSum]
  rfl

private theorem orbitSum_fixed (k : ℕ) {x : E} (hx : B x = x) :
    orbitSum B k x = k • x := by
  induction k with
  | zero => simp [orbitSum]
  | succ k ih => rw [orbitSum_succ, ih, map_nsmul, hx, succ_nsmul]

private theorem orbitSum_sub (k : ℕ) (x : E) :
    orbitSum B k (B x - x) = B (orbitSum B k x) - orbitSum B k x := by
  induction k with
  | zero => simp [orbitSum]
  | succ k ih => rw [orbitSum_succ, ih, map_sub, orbitSum_succ, map_add]; abel

private theorem of_nsmul_mem {S : Submodule ℝ E} {k : ℕ} (hk : 0 < k) {x : E}
    (hx : k • x ∈ S) : x ∈ S := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp := S.smul_mem (k : ℝ)⁻¹ hx
  rwa [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ h] at hp

private theorem quotient_regular [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    (hw : W ≤ W.comap (B - 1)) :
    quotientDet W (B - 1) hw ≠ 0 ↔ ∀ x, B x - x ∈ W → x ∈ W := by
  rw [quotientDet_ne_zero_iff_ker, LinearMap.ker_eq_bot']
  constructor
  · intro h x hx
    exact (Submodule.Quotient.mk_eq_zero W).mp (h (W.mkQ x)
      ((Submodule.Quotient.mk_eq_zero W).mpr hx))
  · intro h q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      intro hx
      exact (Submodule.Quotient.mk_eq_zero W).mpr (h x
        ((Submodule.Quotient.mk_eq_zero W).mp hx))

/-- If the orbit sum carries `W` into a subspace `Z` of fixed vectors in `W`,
then testing regularity modulo `Z` is equivalent to testing it modulo `W`. -/
private theorem regular [FiniteDimensional ℝ E] (W Z : Submodule ℝ E)
    (hw : W ≤ W.comap B) (hw' : W ≤ W.comap (B - 1))
    (hz : Z ≤ W ⊓ LinearMap.ker (B - 1)) (n : ℕ) (hn : 0 < n)
    (hs : W ≤ Z.comap (orbitSum B n)) :
    (∀ x, B x - x ∈ Z → x ∈ Z) ↔ quotientDet W (B - 1) hw' ≠ 0 := by
  have fixed {z} (h : z ∈ Z) : B z = z := sub_eq_zero.mp ((hz h).2)
  rw [quotient_regular B W hw']
  constructor
  · intro h x hx
    have hsum : orbitSum B n x ∈ Z := h _ (by rw [← orbitSum_sub]; exact hs hx)
    have hdiff (k : ℕ) : orbitSum B k x - k • x ∈ W := by
      induction k with
      | zero => simp [orbitSum]
      | succ k ih =>
        have hm : B (orbitSum B k x - k • x) + k • (B x - x) ∈ W :=
          W.add_mem (hw ih) (W.nsmul_mem hx k)
        rw [map_sub, map_nsmul, nsmul_sub] at hm
        rw [orbitSum_succ, succ_nsmul]
        convert hm using 1
        abel
    exact of_nsmul_mem hn ((W.sub_mem_iff_right (hz hsum).1).mp (hdiff n))
  · intro h x hx
    have hxW := h x (hz hx).1
    have hfix := fixed (hs hxW)
    have hzero : n • (B x - x) = 0 := by
      rw [← orbitSum_fixed B n (fixed hx), orbitSum_sub, hfix, sub_self]
    have hfix' : B x = x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at hzero
      exact sub_eq_zero.mp (hzero.resolve_left (by exact_mod_cast hn.ne'))
    exact of_nsmul_mem hn (by rw [← orbitSum_fixed B n hfix']; exact hs hxW)

end Linear

private theorem twisted_le (hθ : IsGeometricTwist (F := F) (G := G) θ)
    (hB : IsAction X θ d (action X θ d)) :
    twistedCentralHeights X θ ≤ centralHeights X ⊓ LinearMap.ker (action X θ d - 1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m, hm, rfl⟩
  refine ⟨Submodule.subset_span ⟨m, hm.1, rfl⟩, ?_⟩
  change action X θ d (height X m) - height X m = 0
  apply sub_eq_zero.mpr (hB.2 m m _)
  exact ((twist_central (d := d) hθ hm.1).trans hm.2).symm

/-- On central generators the sum of the iterated heights is the height of the
product of the corresponding points. The product is fixed after a full period. -/
private theorem orbit_lift (hθ : IsGeometricTwist (F := F) (G := G) θ)
    (e : M ≅ M) (he : ∀ m, (jA) (map F M M e.hom m) = adjoint θ d ((jA) m))
    (hB : IsAction X θ d (action X θ d)) (m : AdelicGroupPoints F M)
    (hm : (jA) m ∈ canonicalSubgroup F G) (k : ℕ) :
    ∃ u : AdelicGroupPoints F M, (jA) u ∈ canonicalSubgroup F G ∧
      θ ((jA) u) * (jA) m = θ^[k] ((jA) m) * (jA) u ∧
      height X u = orbitSum (action X θ d) k (height X m) := by
  induction k with
  | zero => exact ⟨1, by rw [map_one]; exact Subgroup.one_mem _,
      by simp, by simp [orbitSum, height_one]⟩
  | succ k ih =>
    obtain ⟨u, hu, hprod, hsum⟩ := ih
    have hu' := (he u).trans (twist_central hθ hu)
    refine ⟨map F M M e.hom u * m, ?_, ?_, ?_⟩
    · rw [map_mul, hu']
      exact Subgroup.mul_mem _ (twist_mem hθ hu) hm
    · rw [map_mul (jA), hu', hprod, map_mul θ, mul_assoc, Function.iterate_succ_apply', hprod]
    · rw [height_mul, ← hB.2 u _ (he u), hsum, orbitSum_succ]

private theorem fixed_and_regular (hθ : IsGeometricTwist (F := F) (G := G) θ)
    (e : M ≅ M) (he : ∀ m, (jA) (map F M M e.hom m) = adjoint θ d ((jA) m))
    (hB : IsAction X θ d (action X θ d)) :
    twistedCentralHeights X θ = centralHeights X ⊓ LinearMap.ker (action X θ d - 1) ∧
      (IsMWRegular X θ d ↔ (leviDatum X θ).det d ≠ 0) := by
  obtain ⟨n, hn, hperiod⟩ := hθ.2
  have hs : centralHeights X ≤ (twistedCentralHeights X θ).comap (orbitSum (action X θ d) n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨u, hu, hprod, hsum⟩ := orbit_lift X hθ e he hB m hm n
    have hc := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G hm) ((jA) u)
    rw [hperiod _ hm, ← hc] at hprod
    exact Submodule.subset_span ⟨u, ⟨hu, mul_right_cancel hprod⟩, hsum⟩
  have hz := twisted_le X hθ hB
  refine ⟨le_antisymm hz ?_, regular (action X θ d) _ _ hB.1
    (le_comap_action_sub_one X θ d) hz n hn hs⟩
  intro x hx
  have hfix : action X θ d x = x := sub_eq_zero.mp hx.2
  exact of_nsmul_mem hn (by rw [← orbitSum_fixed (action X θ d) n hfix]; exact hs hx.1)

end LeviHeight

open LeviHeight

/-- Rational Levi images, the action on heights and MW regularity. -/
theorem leviHeightAction : LeviHeightActionStatement := by
  intro F _ _ G _ _ _ D M _ _ X θ hθ
  refine ⟨not_congr ((heights_full_iff X).trans (mf_full_iff X).symm), ?_⟩
  intro d hd
  obtain ⟨e, he⟩ := lift_normalizer X hθ hd
  obtain ⟨huniq, hbij⟩ := transport X hθ e he
  exact ⟨huniq, hbij, fixed_and_regular X hθ e he (action_spec X huniq)⟩

end Langlands.Stabilization.Spectral
