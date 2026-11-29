import Langlands.Global.AdelicLeviSiegelDecay
import Langlands.Global.AdelicSiegelSplitRays
import Langlands.Global.AdelicCuspidalExponentAscentReduction
import Langlands.GroupScheme.Rational.StandardLeviCentralDirectionsProof
import Langlands.Global.AdelicWeakConstantTermLeviSiegelBound
import Langlands.Global.AdelicSiegelConstantTermGrowth

/-! # Ambient Siegel chamber growth from a Levi Siegel bound

For a standard parabolic `P_J = M_J U_J` of a family, `exists_leviSplitDecomposition` writes
every point `a_G(a)` of the positive Siegel torus of `G` as `a_G(s) ι(b_M(b))`, with `a_G(s)` in
the positive split component of `P_J` and `b` in the positive Siegel torus of `M_J`, norm one in
`M_J`. The simple-root logarithms in `J` are preserved and the Siegel moduli multiply. As a
consequence, `hasSiegelChamberGrowth_of_leviSiegelBound` derives the Siegel chamber growth
`HasSiegelChamberGrowth` of a function `f` on `G(𝔸)` from two facts: `f` transforms by
`δ_P^{1/2}` under the positive split component, and `f(ι(b_M(b)) w) = O(δ_M(b)^{1/2})` on the
Levi chambers, uniformly for `w` in compact sets. `LeviSiegelBoundChamberGrowthStatement` is
the statement form. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus RealTorusSpace

section Lift

variable {F : Type} [Field F] [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [IsAffine H.X.left]

/-- For any algebraic Siegel setup of a connected reductive group, every intrinsic positive
point of the maximal split torus whose ambient value has norm one comes from the positive part
of the derived factor. -/
theorem exists_siegelTorus_lift_of_characterLog_eq_zero_of_setup (hH : IsConnectedReductive H)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ H}
    {ν : cocharacterLattice T} {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {j : T₀ ⟶ T}
    (hsetup : IsSiegelAlgebraicSetup F H T i ν T₀ j) (t : intrinsicSubgroup F T)
    (ht : characterLog F H (map F T.toGrp H i t.val) = 0) :
    ∃ a : intrinsicSubgroup F T₀,
      map F T₀.toGrp T.toGrp (CommGroupScheme.groupHom j) a.val = t.val := by
  have hNorm := hsetup.positiveMap_mem_normOne F H T i ν T₀ j
  have hmax : IsMaximalSplitTorus i := hsetup.1
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, hT₀, _⟩, Z, z, hz, hprod⟩ := hsetup
  obtain ⟨a, b, hab⟩ := hasPositiveProductFactorization_of_surjective_product F T T₀ Z j z
    hmax.isSplitSubtorus.1 hT₀.isSplitSubtorus.1 hz.1.1.1 hprod t
  let c := CommGroupScheme.groupHom z ≫ i
  let x := map F Z.toGrp H c b.val
  have hx : positiveMap F H T i T₀ j a * x = map F T.toGrp H i t.val := by
    rw [← hab, map_mul]
    congr 1
  have hOne : x ∈ normOneSubgroup F H := by
    have he : x = (positiveMap F H T i T₀ j a)⁻¹ * (map F T.toGrp H i t.val) := by
      rw [← hx, inv_mul_cancel_left]
    rw [he]
    exact (normOneSubgroup F H).mul_mem
      ((normOneSubgroup F H).inv_mem (hNorm a))
      ((characterLog_eq_zero_iff F H _).mp ht)
  let E := splitComponentNormOneDecomposition centralSplitTorusCharacter F H hH Z c hz
  have he : E (b, 1) = E (1, ⟨x, hOne⟩) := by
    simp only [E, splitComponentNormOneDecomposition_apply, positivePointMap_apply,
      map_one, OneMemClass.coe_one, mul_one, one_mul]
    rfl
  have hx1 : x = 1 := (congrArg (fun v => (v.2 : AdelicGroupPoints F H)) (E.injective he)).symm
  rw [hx1, mul_one] at hx
  have : IsAffineHom T.X.hom := hmax.isSplitSubtorus.1.isAffineHom
  have : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  exact ⟨a, (isClosedEmbedding_map_of_isClosedSubgroup F i hmax.isSplitSubtorus.2).injective hx⟩

end Lift

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))
  (J : StandardIndex F G fam.i fam.ν)

local notation "M" => fam.M J
local notation "lG" => fam.l J ≫ fam.p J
local notation "A" => AdelicGroupPoints F G
local notation "A_M" => AdelicGroupPoints F M
local notation "mG" => map F M G lG
local notation "Torus" => intrinsicSubgroup F T₀
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "δ" => siegelModulus F G fam.T fam.i fam.ν T₀ j
local notation "chamber" => weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν
local notation "rootLog" => (fun (a : Torus) (β : characterLattice fam.T) =>
  characterLog F T₀.toGrp a.val (j ≫ β))

omit [NumberField F] in
/-- The simple roots of the Levi `M_J` for its torus `fam.torus J` are exactly `J`. -/
theorem simpleRelativeRoots_torus_eq :
    letI := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
    simpleRelativeRoots (fam.torus J) fam.ν = J.val := by
  let hM := (fam.isCompatible J).levi.isConnectedReductive
  let hClosed := (fam.isCompatible J).levi.isClosedSubgroup.comp
    (fam.isCompatible J).parabolic.isClosedSubgroup
  let : IsAffineHom (fam.M J).X.hom := hM.isAffineHom
  let : Mono (lG : M ⟶ G).hom.hom.left := hClosed.mono
  let : Mono (lG : M ⟶ G).hom.hom := Over.mono_of_mono_left _
  have hRep : (standardLevi fam.i fam.ν J.val).IsRepresentedBy lG :=
    ⟨inferInstance, (fam.isCompatible J).levi_eq⟩
  have hTorus : standardLeviTorusFactor fam.i fam.ν J.val hRep = fam.torus J := by
    apply Grp.hom_ext
    apply (cancel_mono (lG : M ⟶ G).hom.hom).mp
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, standardLeviTorusFactor_comp,
      fam.torus_comp J]
  obtain ⟨hRoots, -, -⟩ := standardLeviStandardFamilies dynamicLie standardCocharacter
    F G fam.connectedReductive fam.T fam.i fam.maximalSplit fam.ν fam.generic
    J.val J.property M hM lG hRep hClosed
  rw [hTorus] at hRoots
  exact hRoots

section LeviChamber

variable {T₁ : CommGroupScheme (Spec (CommRingCat.of F))} (k : T₁ ⟶ fam.T)

local notation "TorusM" => intrinsicSubgroup F T₁
local notation "bM" => positiveMap F M fam.T (fam.torus J) T₁ k
local notation "δM" => siegelModulus F M fam.T (fam.torus J) fam.ν T₁ k
local notation "chamberM" => weakSimpleRootChamber F T₁ fam.T k M (fam.torus J) fam.ν
local notation "rootLogM" => (fun (b : TorusM) (β : characterLattice fam.T) =>
  characterLog F T₁.toGrp (Subtype.val b) (k ≫ β))

set_option maxHeartbeats 1000000 in
/-- Every point `a` of the positive Siegel torus of `G` is a product `a_G(a) = a_G(s) ι(b_M(b))`
of a point `a_G(s)` of the positive split component of `P_J` and the image of a point `b` of the
positive Siegel torus of `M_J` with norm one in `M_J`. The simple-root logarithms in `J` of `b`
are those of `a`, and the Siegel moduli multiply. -/
theorem exists_leviSplitDecomposition
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j)
    (hsetupM : IsSiegelAlgebraicSetup F M fam.T (fam.torus J) fam.ν T₁ k) (a : Torus) :
    ∃ (s : Torus) (u : fam.positiveSplitComponent J) (b : TorusM),
      map F (fam.P J) G (fam.p J) u.val = aG s ∧ aG a = aG s * mG (bM b) ∧
      (∀ α ∈ J.val, rootLogM b α = rootLog a α) ∧ δ a = δ s * δM b := by
  classical
  have hM : IsConnectedReductive M := (fam.isCompatible J).levi.isConnectedReductive
  let : IsAffineHom (fam.M J).X.hom := hM.isAffineHom
  have hs : IsSplitComponent (fam.a J) := (fam.isCompatible J).splitComponent
  have hinj : Function.Injective (characterRestrict (fam.a J)) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hM hs
  let : (characterRestrict (fam.a J)).range.FiniteIndex :=
    characterRestrictionFiniteIndexStatement F (fam.M J) hM (fam.A J) (fam.a J) hs
  let I : Type := hs.1.1.1.choose
  let : Finite I := hs.1.1.1.choose_spec.choose
  let : Fintype I := Fintype.ofFinite I
  let e : (fam.A J).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I :=
    hs.1.1.1.choose_spec.choose_spec.some
  have hA : IsSplitTorus (fam.A J).toGrp := hs.1.1.1
  -- the split component inside the maximal split torus
  have hjc : IsClosedSubgroup (fam.l J ≫ fam.p J) := fam.isClosedSubgroup_levi J
  let : IsClosedImmersion (fam.l J ≫ fam.p J).hom.hom.left := hjc
  have hrep : (standardLevi fam.i fam.ν J.1).IsRepresentedBy (fam.l J ≫ fam.p J) :=
    ⟨Over.mono_of_mono_left _, (fam.isCompatible J).levi_eq⟩
  obtain ⟨_, f, hf, _, _, hrange, _⟩ :=
    (standardLeviCentralDirections.2 F G fam.connectedReductive fam.T fam.i fam.maximalSplit
      fam.ν fam.generic J.1 J.2 (fam.M J) (fam.l J ≫ fam.p J) hjc hrep).2 (fam.A J) (fam.a J) hs
  have hιinj : Function.Injective mG := (isClosedEmbedding_map_of_isClosedSubgroup F lG hjc).injective
  -- the torus point of `a` and its Levi decomposition
  let tT : intrinsicSubgroup F fam.T :=
    ⟨map F T₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) a.val,
      map_intrinsicSubgroup_le F T₀ fam.T j ⟨a.val, a.property, rfl⟩⟩
  let mT : AdelicGroupPoints F fam.T.toGrp →* A_M :=
    (map F fam.T.toGrp (fam.M J) (fam.torus J)).toMonoidHom
  have hmTG : ∀ x, mG (mT x) = map F fam.T.toGrp G fam.i x := by
    intro x
    change map F (fam.M J) G lG (map F fam.T.toGrp (fam.M J) (fam.torus J) x) = _
    rw [← map_comp_apply_of_hom, fam.torus_comp J]
  let m' : A_M := mT tT.val
  have hm' : mG m' = aG a := by
    rw [hmTG]
    change _ = map F T₀.toGrp G (CommGroupScheme.groupHom j ≫ fam.i) a.val
    rw [map_comp_apply_of_hom]
  let z₀ := positiveFactor F (fam.M J) (fam.A J) (fam.a J) hinj I e m'
  let n := normOneFactor F (fam.M J) (fam.A J) (fam.a J) hinj I e m'
  have hdec : positivePointMap F (fam.M J) (fam.A J) (fam.a J) z₀ * (n : A_M) = m' :=
    positivePointMap_mul_normOneFactor F (fam.M J) (fam.A J) (fam.a J) hinj I e m'
  let zA : A_M := positivePointMap F (fam.M J) (fam.A J) (fam.a J) z₀
  -- the torus point of the split part
  let sT : intrinsicSubgroup F fam.T :=
    ⟨map F (fam.A J).toGrp fam.T.toGrp (CommGroupScheme.groupHom f) z₀.val,
      map_intrinsicSubgroup_le F (fam.A J) fam.T f ⟨z₀.val, z₀.property, rfl⟩⟩
  have hsTG : map F fam.T.toGrp G fam.i sT.val = mG zA := by
    change map F fam.T.toGrp G fam.i
        (map F (fam.A J).toGrp fam.T.toGrp (CommGroupScheme.groupHom f) z₀.val) =
      map F (fam.M J) G lG (map F (fam.A J).toGrp (fam.M J) (fam.a J) z₀.val)
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, hf]
  have hsTM : mT sT.val = zA := hιinj ((hmTG _).trans hsTG)
  have hsT1 : characterLog F G (map F fam.T.toGrp G fam.i sT.val) = 0 := by
    rw [hsTG]
    apply (characterLog_eq_zero_iff F G _).mpr
    have h1 : mG zA = aG a * (mG n)⁻¹ := by
      rw [← hm', ← hdec, map_mul, mul_inv_cancel_right]
    rw [h1]
    exact (normOneSubgroup F G).mul_mem
      (hsetup.positiveMap_mem_normOne F G fam.T fam.i fam.ν T₀ j a)
      ((normOneSubgroup F G).inv_mem (map_normOneSubgroup_le F (fam.M J) G lG ⟨n, n.property, rfl⟩))
  obtain ⟨s, hs'⟩ := fam.exists_siegelTorus_lift_of_characterLog_eq_zero j hsetup sT hsT1
  have haGs : aG s = mG zA := by
    change map F T₀.toGrp G (CommGroupScheme.groupHom j ≫ fam.i) s.val = _
    rw [map_comp_apply_of_hom, hs']
    exact hsTG
  let u : fam.positiveSplitComponent J :=
    ⟨map F (fam.A J).toGrp (fam.P J) (fam.a J ≫ fam.l J) z₀.val, z₀.val, z₀.property, rfl⟩
  have hu : map F (fam.P J) G (fam.p J) u.val = aG s := by
    rw [haGs]
    change map F (fam.P J) G (fam.p J) (map F (fam.A J).toGrp (fam.P J) (fam.a J ≫ fam.l J) z₀.val) =
      map F (fam.M J) G lG (map F (fam.A J).toGrp (fam.M J) (fam.a J) z₀.val)
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, Category.assoc]
  -- the norm-one torus point
  let nT : intrinsicSubgroup F fam.T := sT⁻¹ * tT
  have hnT : mT nT.val = n := by
    change mT ((sT.val)⁻¹ * tT.val) = n
    rw [map_mul, map_inv, hsTM]
    change zA⁻¹ * m' = n
    rw [← hdec, inv_mul_cancel_left]
  have hn1 : characterLog F (fam.M J) (map F fam.T.toGrp (fam.M J) (fam.torus J) nT.val) = 0 :=
    (characterLog_eq_zero_iff F (fam.M J) _).mpr (hnT ▸ n.property)
  obtain ⟨b, hb⟩ := exists_siegelTorus_lift_of_characterLog_eq_zero_of_setup hM hsetupM nT hn1
  have hbM : bM b = n := by
    change map F T₁.toGrp (fam.M J) (CommGroupScheme.groupHom k ≫ fam.torus J) b.val = n
    rw [map_comp_apply_of_hom, hb]
    exact hnT
  -- the simple roots of `J` vanish on the split part
  have hsTroot : ∀ α ∈ J.val, characterLog F fam.T.toGrp sT.val α = 0 := by
    intro α hα
    obtain ⟨w, hw⟩ := exists_cocharacterFunctional_eq hA
      (characterLog F (fam.A J).toGrp z₀.val)
    have hv : cocharacterMapReal f w ∈ rootAnnihilator fam.T J.val := hrange ▸ ⟨w, rfl⟩
    have h0 := (mem_rootAnnihilator J.val _).mp hv α hα
    rw [eval_eq_pair] at h0
    change characterLog F fam.T.toGrp
      (map F (fam.A J).toGrp fam.T.toGrp (CommGroupScheme.groupHom f) z₀.val) α = 0
    rw [characterLog_map, ← hw, ← cocharacterFunctional_cocharacterMapReal,
      cocharacterFunctional_apply]
    exact h0
  have hab : map F T₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) (s⁻¹ * a).val =
      map F T₁.toGrp fam.T.toGrp (CommGroupScheme.groupHom k) b.val := by
    rw [hb, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hs']
    rfl
  refine ⟨s, u, b, hu, ?_, ?_, ?_⟩
  · rw [hbM, haGs, ← map_mul, hdec, hm']
  · intro α hα
    have h : characterLog F fam.T.toGrp
        (map F T₁.toGrp fam.T.toGrp (CommGroupScheme.groupHom k) b.val) α =
        characterLog F fam.T.toGrp nT.val α := by rw [hb]
    rw [characterLog_map] at h
    have hinv : characterLog F fam.T.toGrp (sT.val)⁻¹ α = -characterLog F fam.T.toGrp sT.val α := by
      have h2 := characterLog_mul F fam.T.toGrp (sT.val)⁻¹ sT.val
      rw [inv_mul_cancel, characterLog_one] at h2
      have h3 := congrArg (fun ℓ : RealCharacterDual F fam.T.toGrp => ℓ α) h2
      change (0 : ℝ) = characterLog F fam.T.toGrp (sT.val)⁻¹ α + characterLog F fam.T.toGrp sT.val α
        at h3
      linarith
    have hn : characterLog F fam.T.toGrp nT.val α =
        characterLog F fam.T.toGrp tT.val α := by
      change characterLog F fam.T.toGrp ((sT.val)⁻¹ * tT.val) α = _
      rw [characterLog_mul]
      change characterLog F fam.T.toGrp (sT.val)⁻¹ α + characterLog F fam.T.toGrp tT.val α = _
      rw [hinv, hsTroot α hα, neg_zero, zero_add]
    have ht : characterLog F fam.T.toGrp tT.val α = characterLog F T₀.toGrp a.val (j ≫ α) := by
      change characterLog F fam.T.toGrp
        (map F T₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) a.val) α = _
      rw [characterLog_map]
      rfl
    exact h.trans (hn.trans ht)
  · have hRep : (standardLevi fam.i fam.ν J.val).IsRepresentedBy lG := hrep
    have hδM := siegelModulus_eq_levi_of_normOne fam.i fam.ν fam.connectedReductive
      fam.maximalSplit fam.generic J.val J.property hRep (fam.torus J) (fam.torus_comp J) j k
      (s⁻¹ * a) b hab (hbM ▸ n.property)
    have hPositiveRoots := (fam.maximalSplit.isSplitSubtorus.1.finite_relativeRoots fam.i).subset
      (positiveRelativeRoots_subset_relativeRoots fam.i fam.ν)
    have hmul : δ (s * (s⁻¹ * a)) = δ s * δ (s⁻¹ * a) := by
      simp only [siegelModulus, finprod_mem_eq_finite_toFinset_prod _ hPositiveRoots,
        Subgroup.coe_mul, map_mul, Units.val_mul, NNReal.coe_mul, mul_pow,
        Finset.prod_mul_distrib]
    rw [mul_inv_cancel_left] at hmul
    rw [hmul, hδM]

/-- **Ambient chamber growth from a Levi Siegel bound.** Let `f : G(𝔸) → ℂ` satisfy
`f(p(u) g) = δ_P^{1/2}(u) f(g)` on the positive split component of `P_J`, and assume that for
every threshold and compact set of right factors `f(ι(b_M(b)) w) = O(δ_M(b)^{1/2})` on the
positive chamber of the Levi. Then `f` has Siegel chamber growth on `G`. -/
theorem hasSiegelChamberGrowth_of_leviSiegelBound
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j)
    (hsetupM : IsSiegelAlgebraicSetup F M fam.T (fam.torus J) fam.ν T₁ k) {f : A → ℂ}
    (hEq : ∀ u ∈ fam.positiveSplitComponent J, ∀ g : A,
      f (map F (fam.P J) G (fam.p J) u * g) = fam.halfModulus J u * f g)
    (hL : ∀ (t : ℝ≥0ˣ) (Ω : Set A), IsCompact Ω → ∃ C : ℝ, ∀ b ∈ chamberM t, ∀ w ∈ Ω,
      ‖f (mG (bM b) * w)‖ ≤ C * Real.sqrt (δM b)) :
    fam.HasSiegelChamberGrowth j rho f := by
  have hM : IsConnectedReductive M := (fam.isCompatible J).levi.isConnectedReductive
  let : IsAffineHom (fam.M J).X.hom := hM.isAffineHom
  have hRoots := fam.simpleRelativeRoots_torus_eq J
  intro t Ω hΩ
  obtain ⟨C, hC⟩ := hL t Ω hΩ
  refine ⟨0, max C 0, le_max_right _ _, fun a ha w hw => ?_⟩
  obtain ⟨s, u, b, hu, hab, hroots, hδ⟩ := fam.exists_leviSplitDecomposition j J k hsetup hsetupM a
  have hb : b ∈ chamberM t := by
    apply (mem_weakSimpleRootChamber_iff_log F T₁ fam.T k M (fam.torus J) fam.ν t b).mpr
    intro α hα
    have hαJ : α ∈ J.val := hRoots ▸ hα
    exact ((mem_weakSimpleRootChamber_iff_log F T₀ fam.T j G fam.i fam.ν t a).mp ha α
      (J.property hαJ)).trans_eq (hroots α hαJ).symm
  have hhalf := fam.halfModulus_eq_siegelSqrt_of_positiveSplitComponent
    standardNestedHalfModulusCompatibility hsetup J s u hu
  have hval : f (aG a * w) = fam.halfModulus J u.val * f (mG (bM b) * w) := by
    rw [hab, ← hu, mul_assoc]
    exact hEq u.val u.property _
  have hδs : 0 ≤ δ s := by
    unfold siegelModulus
    exact finprod_mem_induction (fun x : ℝ => 0 ≤ x) zero_le_one (fun _ _ => mul_nonneg)
      fun β _ => pow_nonneg (NNReal.coe_nonneg _) _
  rw [hval, norm_mul, hhalf, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), pow_zero,
    mul_one, hδ, Real.sqrt_mul hδs]
  calc Real.sqrt (δ s) * ‖f (mG (bM b) * w)‖
      ≤ Real.sqrt (δ s) * (max C 0 * Real.sqrt (δM b)) :=
        mul_le_mul_of_nonneg_left ((hC b hb w hw).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)
    _ = _ := by ring

end LeviChamber

end StandardParabolicFamily

/-- **Ambient chamber growth from a Levi Siegel bound.** For a compatible standard parabolic
family of `G` over a number field, an algebraic Siegel setup `(fam.T, fam.i, fam.ν, T₀, j)` of `G`,
a standard index `J` and an algebraic Siegel setup `(fam.T, fam.torus J, fam.ν, T₁, k)` of
`M = M_J`, let `f : G(𝔸) → ℂ` satisfy `f(p(u) g) = δ_P^{1/2}(u) f(g)` for `u` in the positive split
component of `P_J`. Assume that for every threshold `t` and compact `Ω ⊆ G(𝔸)` there is `C` with
`‖f(ι(b_M(b)) w)‖ ≤ C δ_M(b)^{1/2}` for `b` in the weak simple-root chamber of `M` of threshold
`t` and `w ∈ Ω`. Then `f` has Siegel chamber growth on `G` for every matrix embedding `rho`. -/
def LeviSiegelBoundChamberGrowthStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (T₀ : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : T₀ ⟶ fam.T), IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
    ∀ {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (J : StandardIndex F G fam.i fam.ν)
      (T₁ : CommGroupScheme (Spec (CommRingCat.of F))) (k : T₁ ⟶ fam.T),
      IsSiegelAlgebraicSetup F (fam.M J) fam.T (fam.torus J) fam.ν T₁ k →
    ∀ f : AdelicGroupPoints F G → ℂ,
      (∀ u ∈ fam.positiveSplitComponent J, ∀ g : AdelicGroupPoints F G,
        f (map F (fam.P J) G (fam.p J) u * g) = fam.halfModulus J u * f g) →
      (∀ (t : ℝ≥0ˣ) (Ω : Set (AdelicGroupPoints F G)), IsCompact Ω → ∃ C : ℝ,
        ∀ b ∈ weakSimpleRootChamber F T₁ fam.T k (fam.M J) (fam.torus J) fam.ν t,
        ∀ w ∈ Ω, ‖f (map F (fam.M J) G (fam.l J ≫ fam.p J)
            (positiveMap F (fam.M J) fam.T (fam.torus J) T₁ k b) * w)‖ ≤
          C * Real.sqrt (siegelModulus F (fam.M J) fam.T (fam.torus J) fam.ν T₁ k b)) →
      fam.HasSiegelChamberGrowth j rho f

theorem leviSiegelBoundChamberGrowth : LeviSiegelBoundChamberGrowthStatement := by
  intro F _ _ G _ _ _ fam T₀ j hsetup N rho J T₁ k hsetupM f hEq hL
  exact fam.hasSiegelChamberGrowth_of_leviSiegelBound j rho J k hsetup hsetupM hEq hL

end Langlands.Global
