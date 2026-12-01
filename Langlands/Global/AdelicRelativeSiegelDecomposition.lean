import Langlands.Global.AdelicRelativeTruncationSliceBounds
import Langlands.Global.AdelicIntrinsicSiegelCovering
import Langlands.Global.AdelicLeviSiegelChamberGrowth
import Langlands.Global.ArthurTruncationCentralTranslation
import Langlands.Global.ArthurSiegelNormMinimality
import Langlands.Global.ArthurNormOneTruncation
import Langlands.Global.ArthurTruncationRadicalInvariance

/-! # Points of a relative Siegel set as translated Levi Siegel points -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors
  ArthurTruncation ArthurParabolicSpaces PositiveRealTorus AdelicGroupPoints.ParabolicIwasawaMeasure

section Heights

variable {F : Type} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ H} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) {K : Subgroup (AdelicGroupPoints F H)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

omit [Mono i.hom.hom.left] in
/-- Simple-root evaluations of the minimal height are additive under left translation by the
minimal parabolic. -/
theorem eval_height_parabolic_mul (α : characterLattice T)
    (q : AdelicGroupPoints F (Standard.parabolicScheme i ν ∅)) (g : AdelicGroupPoints F H) :
    eval T α (height hi hK hρ (map F _ H (Standard.parabolicHom i ν ∅) q * g)) =
      eval T α (height hi hK hρ (map F _ H (Standard.parabolicHom i ν ∅) q)) +
        eval T α (height hi hK hρ g) := by
  obtain ⟨m, hm⟩ := hρ.surjective ((1 : ℝ) ⊗ₜ[ℤ] α)
  simp only [height, hK.height_map_mul, hK.height_map, eval_eq_pair, ← hm, pair_toA0, map_add]

omit [Mono i.hom.hom.left] in
/-- Simple-root evaluations of the minimal height are additive under left translation by the
maximal split torus. -/
theorem eval_height_torus_mul (α : characterLattice T) (t : AdelicGroupPoints F T.toGrp)
    (g : AdelicGroupPoints F H) :
    eval T α (height hi hK hρ (map F T.toGrp H i t * g)) =
      characterLog F T.toGrp t α + eval T α (height hi hK hρ g) := by
  have hp : map F _ H (Standard.parabolicHom i ν ∅)
      (map F T.toGrp _ (torusToParabolic F i ν ∅) t) = map F T.toGrp H i t := by
    rw [← map_comp_apply_of_hom, torusToParabolic_comp]
  rw [← hp, eval_height_parabolic_mul hi hK hρ, hp, eval_height_torus, realParameterPairing_tmul,
    one_mul]

end Heights

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "M" => fam.M J
local notation "j" => fam.l J ≫ fam.p J
local notation "tL" => fam.torus J
local notation "hL" => (fam.isCompatible J).levi.isConnectedReductive
local notation "hiL" => (fam.intrinsicStandardRootData J).1
local notation "hνL" => (fam.intrinsicStandardRootData J).2.1
local notation "AG" => AdelicGroupPoints F G
local notation "AM" => AdelicGroupPoints F M
local notation "jA" => map F M G j
local notation "ret" => leviRetraction (fam.l J) (fam.iU J) (fam.isUnipotentRadical J).1.isNormal
local notation "πL" => fam.leviProjection J
local notation "U[" I "]" =>
  AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU I ≫ fam.p I))
local notation "zM" => positivePointMap F M (fam.A J) (fam.a J)

omit [NumberField F] in
local instance : IsAffineHom (M).X.hom := (hL).isAffineHom
omit [NumberField F] in
local instance : Mono (tL).hom.hom.left := (hiL).isSplitSubtorus.mono
omit [NumberField F] in
local instance : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J

omit [NumberField F] in
/-- The split component of `M_J` factors through the maximal split torus of `M_J`, with real
cocharacter image the annihilator of `J`. -/
theorem exists_splitComponent_torusFactor :
    ∃ f : fam.A J ⟶ fam.T, CommGroupScheme.groupHom f ≫ tL = fam.a J ∧
      (cocharacterMapReal f).range = rootAnnihilator fam.T J.val := by
  have hs : IsSplitComponent (fam.a J) := (fam.isCompatible J).splitComponent
  obtain ⟨_, f, hf, _, _, hrange, _⟩ :=
    (standardLeviCentralDirections.2 F G fam.connectedReductive fam.T fam.i fam.maximalSplit
      fam.ν fam.generic J.1 J.2 M j (fam.isClosedSubgroup_levi J)
      (fam.isRepresentedBy_standardLevi J)).2 (fam.A J) (fam.a J) hs
  exact ⟨f, (fam.isRepresentedBy_standardLevi J).hom_ext (by
    rw [Category.assoc, fam.torus_comp J, hf]), hrange⟩

/-- The image in `G(𝔸)` of a positive point of the split component of `M_J` lies in the positive
central torus of `M_J`. -/
theorem map_positivePointMap_mem_positiveCentralTorusPoints (w : intrinsicSubgroup F (fam.A J)) :
    jA (zM w) ∈ positiveCentralTorusPoints fam.T fam.i j := by
  obtain ⟨f, hf, -⟩ := fam.exists_splitComponent_torusFactor J
  have hc : IsCentral (fam.a J) := (fam.isCompatible J).splitComponent.isCentralSplitTorus.isCentral
  refine ⟨⟨map F (fam.A J).toGrp fam.T.toGrp (CommGroupScheme.groupHom f) w.val,
    map_intrinsicSubgroup_le F (fam.A J) fam.T f ⟨w.val, w.property, rfl⟩, ?_⟩, ?_⟩
  · change map F fam.T.toGrp G fam.i
        (map F (fam.A J).toGrp fam.T.toGrp (CommGroupScheme.groupHom f) w.val) =
      map F M G j (map F (fam.A J).toGrp M (fam.a J) w.val)
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, ← fam.torus_comp J, ← Category.assoc,
      hf]
  · rintro _ ⟨v, rfl⟩
    rw [← map_mul, ← map_mul, (positivePointMap_commute F M (fam.A J) (fam.a J) hc w v).eq]

set_option maxHeartbeats 4000000 in
/-- **Relative Siegel decomposition.** Fix compact factors `C` of `G` with compact subgroup `K`.
There are compact factors of `M_J` with the projected compact subgroup and a compact subset `Ω`
of `G(𝔸)` such that every point `x` of a Siegel set `S^{P_J}(T₁, ω)` of `G` is
`x = u ι(z y) k` with `u ∈ U_J(𝔸)`, `z` a positive point of the split component of `M_J`, `y` a
norm-one point of the Siegel set of `M_J` at the same `T₁`, and `k ∈ K`. Moreover
`ι(z n₁) = g x k⁻¹` for some norm-one `n₁` and `g ∈ Ω`, and the simple roots of `J` take the same
values on the heights of `x` and `y`. -/
theorem exists_relativeSiegel_decomposition
    {K : Subgroup AG} (hK : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F fam.i fam.ν ∅))
    (hρL : Function.Bijective (restrictToTorus F tL fam.ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅)) (hC : C.compactSubgroup = K) :
    ∃ CM : CompactFactors F M (Standard.unipotentScheme tL fam.ν ∅)
        (Standard.leviScheme tL fam.ν ∅),
      CM.compactSubgroup = fam.projectedLeviCompact J K ∧
      ∃ Ω : Set AG, IsCompact Ω ∧
      ∀ (SR : Finset (characterLattice fam.T)), (SR : Set (characterLattice fam.T)) = J.val →
      ∀ (T₁ : V fam.T), ∀ x ∈ siegelSet fam.maximalSplit hK hρ C SR T₁,
        ∃ (u : U[J]) (w : intrinsicSubgroup F (fam.A J)) (y : AM) (k : K) (g : AG)
          (n₁ : normOneSubgroup F M),
          g ∈ Ω ∧ x = u.val * jA (zM w * y) * k.val ∧
          y ∈ siegelSet hiL (fam.projectedLevi_isIwasawaCompact J hK) hρL CM
            (simpleFinset fam.ν hL hiL) T₁ ∧
          y ∈ normOneSubgroup F M ∧
          jA (zM w * n₁) = g * x * k.val⁻¹ ∧
          ∀ β ∈ SR, eval fam.T β (height fam.maximalSplit hK hρ x) =
            eval fam.T β (height hiL (fam.projectedLevi_isIwasawaCompact J hK) hρL y) := by
  classical
  let : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
    fam.isIso_subgroupMultiplication_levi_radical J
  have hM : IsConnectedReductive M := hL
  have hs : IsSplitComponent (fam.a J) := (fam.isCompatible J).splitComponent
  have hc : IsCentral (fam.a J) := hs.isCentralSplitTorus.isCentral
  have hinj : Function.Injective (characterRestrict (fam.a J)) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hM hs
  let : (characterRestrict (fam.a J)).range.FiniteIndex :=
    characterRestrictionFiniteIndexStatement F M hM (fam.A J) (fam.a J) hs
  let I : Type := hs.1.1.1.choose
  let : Finite I := hs.1.1.1.choose_spec.choose
  let : Fintype I := Fintype.ofFinite I
  let e : (fam.A J).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I :=
    hs.1.1.1.choose_spec.choose_spec.some
  have hA : IsSplitTorus (fam.A J).toGrp := hs.1.1.1
  obtain ⟨f, hf, hrange⟩ := fam.exists_splitComponent_torusFactor J
  have hstd : ∀ S : Set (characterLattice fam.T), S ⊆ J.val →
      standardParabolic tL fam.ν S = (standardParabolic fam.i fam.ν S).comap j ∧
      standardLevi tL fam.ν S = (standardLevi fam.i fam.ν S).comap j ∧
      standardUnipotent tL fam.ν S = (standardUnipotent fam.i fam.ν S).comap j :=
    (fam.intrinsicStandardRootData J).2.2.2
  have hroots : simpleRelativeRoots tL fam.ν = J.val := (fam.intrinsicStandardRootData J).2.2.1
  have : Mono (Standard.unipotentHom tL fam.ν ∅).hom.hom.left :=
    (Standard.isClosedSubgroup_unipotentHom tL fam.ν ∅).mono
  have : Mono (Standard.unipotentHom fam.i fam.ν ∅).hom.hom.left :=
    (Standard.isClosedSubgroup_unipotentHom fam.i fam.ν ∅).mono
  have : Mono (Standard.leviHom fam.i fam.ν ∅).hom.hom.left :=
    (Standard.isClosedSubgroup_leviHom fam.i fam.ν ∅).mono
  have : Mono (fam.p J).hom.hom.left := (fam.isCompatible J).parabolic.isClosedSubgroup.mono
  have hjc : IsClosedSubgroup (Standard.leviHom tL fam.ν ∅ ≫ (j)) :=
    (Standard.isClosedSubgroup_leviHom tL fam.ν ∅).comp (fam.isClosedSubgroup_levi J)
  have : Mono (Standard.leviHom tL fam.ν ∅ ≫ (j)).hom.hom.left := hjc.mono
  -- the unipotent factor: `N₀ → P_J → M_J` lands in `N₀ ∩ M_J`
  let incN := SubgroupFunctor.rangeFactor _ _ (fam.range_standardUnipotent_le_parabolic J)
  have hincN : incN ≫ fam.p J = Standard.unipotentHom fam.i fam.ν ∅ :=
    SubgroupFunctor.rangeFactor_comp _ _ _
  have hNL : SubgroupFunctor.range (incN ≫ ret) ≤
      SubgroupFunctor.range (Standard.unipotentHom tL fam.ν ∅) := by
    rw [(Standard.isRepresentedBy_unipotentHom tL fam.ν ∅).2, (hstd ∅ (empty_subset _)).2.2]
    refine fam.range_comp_leviRetraction_le J incN
      (fam.range_radical_le_standardUnipotent J (empty_subset _)) ?_
    rw [hincN]
    exact (Standard.isRepresentedBy_unipotentHom fam.i fam.ν ∅).2.le
  let πN := SubgroupFunctor.rangeFactor _ _ hNL
  have hπN : πN ≫ Standard.unipotentHom tL fam.ν ∅ = incN ≫ ret :=
    SubgroupFunctor.rangeFactor_comp _ _ _
  -- the Levi factor: `M₀` is the minimal Levi of `G` and of `M_J`
  have hML : SubgroupFunctor.range (Standard.leviHom fam.i fam.ν ∅) ≤
      SubgroupFunctor.range (Standard.leviHom tL fam.ν ∅ ≫ (j)) := by
    intro X x hx
    have hxL : x ∈ (standardLevi fam.i fam.ν ∅).carrier X := by
      rwa [(Standard.isRepresentedBy_leviHom fam.i fam.ν ∅).2] at hx
    have hxQ : x ∈ (SubgroupFunctor.range (j)).carrier X := by
      rw [(fam.isCompatible J).levi_eq]
      exact (((standardParabolicOrder F G fam.connectedReductive fam.T fam.i fam.maximalSplit
        fam.ν fam.generic).1 ∅ J.val (empty_subset _) J.property).2 (empty_subset _)).1 X hxL
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hxQ
    have hy : y ∈ (standardLevi tL fam.ν ∅).carrier X := by
      rw [(hstd ∅ (empty_subset _)).2.1, SubgroupFunctor.mem_comap]
      exact hxL
    rw [← (Standard.isRepresentedBy_leviHom tL fam.ν ∅).2] at hy
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    exact SubgroupFunctor.mem_range.mpr ⟨z, by simp only [Grp.comp_hom_hom, Category.assoc]⟩
  let eL := SubgroupFunctor.rangeFactor _ _ hML
  have heL : eL ≫ Standard.leviHom tL fam.ν ∅ ≫ (j) = Standard.leviHom fam.i fam.ν ∅ :=
    SubgroupFunctor.rangeFactor_comp _ _ _
  -- the compact factors of the Levi
  have hKR := fam.projectedLevi_isIwasawaCompact J hK
  let CM : CompactFactors F M (Standard.unipotentScheme tL fam.ν ∅)
      (Standard.leviScheme tL fam.ν ∅) :=
    { omegaN := map F _ _ πN '' C.omegaN
      omegaM := mapNormOne F _ _ eL '' C.omegaM
      compact_omegaN := C.compact_omegaN.image (map F _ _ πN).continuous
      compact_omegaM := C.compact_omegaM.image (mapNormOne F _ _ eL).continuous
      compactSubgroup := fam.projectedLeviCompact J K
      compact_compactSubgroup := hKR.isCompact }
  let nG (n : AdelicGroupPoints F (Standard.unipotentScheme fam.i fam.ν ∅)) : AG :=
    map F _ G (Standard.unipotentHom fam.i fam.ν ∅) n
  let mG (m : normOneSubgroup F (Standard.leviScheme fam.i fam.ν ∅)) : AG :=
    map F _ G (Standard.leviHom fam.i fam.ν ∅) m.val
  let Ω : Set AG := (fun q => (nG q.1 * mG q.2)⁻¹) '' (C.omegaN ×ˢ C.omegaM)
  have hΩ : IsCompact Ω := (C.compact_omegaN.prod C.compact_omegaM).image
    ((((map F _ G _).continuous.comp continuous_fst).mul
      ((map F _ G _).continuous.comp (continuous_subtype_val.comp continuous_snd))).inv)
  refine ⟨CM, rfl, Ω, hΩ, fun SR hSR T₁ x hx => ?_⟩
  obtain ⟨n, hn, m, hm, a, ha, k, hk, hprod⟩ :=
    (mem_siegelSet_iff fam.maximalSplit hK hρ C SR T₁ x).mp hx
  have hkK : k ∈ K := hC ▸ hk
  -- the torus point inside `M_J` and its split decomposition
  let m' : AM := map F fam.T.toGrp M tL a.val
  have hm'G : jA m' = positiveTorusMap F fam.i a := by
    change map F M G j (map F fam.T.toGrp M tL a.val) = _
    rw [← map_comp_apply_of_hom, fam.torus_comp J, positiveTorusMap_apply]
  let z₀ := positiveFactor F M (fam.A J) (fam.a J) hinj I e m'
  let n₁ := normOneFactor F M (fam.A J) (fam.a J) hinj I e m'
  have hdec : zM z₀ * (n₁ : AM) = m' :=
    positivePointMap_mul_normOneFactor F M (fam.A J) (fam.a J) hinj I e m'
  let sT : intrinsicSubgroup F fam.T :=
    ⟨map F (fam.A J).toGrp fam.T.toGrp (CommGroupScheme.groupHom f) z₀.val,
      map_intrinsicSubgroup_le F (fam.A J) fam.T f ⟨z₀.val, z₀.property, rfl⟩⟩
  have hsTM : map F fam.T.toGrp M tL sT.val = zM z₀ := by
    change map F fam.T.toGrp M tL
        (map F (fam.A J).toGrp fam.T.toGrp (CommGroupScheme.groupHom f) z₀.val) =
      map F (fam.A J).toGrp M (fam.a J) z₀.val
    rw [← map_comp_apply_of_hom, hf]
  let nT : intrinsicSubgroup F fam.T := sT⁻¹ * a
  have hnT : positiveTorusMap F tL nT = n₁ := by
    rw [positiveTorusMap_apply]
    change map F fam.T.toGrp M tL ((sT.val)⁻¹ * a.val) = n₁
    rw [map_mul, map_inv, hsTM]
    change (zM z₀)⁻¹ * m' = n₁
    rw [← hdec, inv_mul_cancel_left]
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
  have hnTroot : ∀ α ∈ J.val,
      characterLog F fam.T.toGrp nT.val α = characterLog F fam.T.toGrp a.val α := by
    intro α hα
    have hmul := characterLog_mul F fam.T.toGrp (sT.val)⁻¹ sT.val
    rw [inv_mul_cancel, characterLog_one] at hmul
    have h3 : characterLog F fam.T.toGrp (sT.val)⁻¹ α + characterLog F fam.T.toGrp sT.val α = 0 :=
      (DFunLike.congr_fun hmul α).symm
    have h4 : characterLog F fam.T.toGrp ((sT.val)⁻¹ * a.val) α =
        characterLog F fam.T.toGrp (sT.val)⁻¹ α + characterLog F fam.T.toGrp a.val α :=
      DFunLike.congr_fun (characterLog_mul F fam.T.toGrp (sT.val)⁻¹ a.val) α
    change characterLog F fam.T.toGrp ((sT.val)⁻¹ * a.val) α = _
    rw [h4]
    linarith [hsTroot α hα]
  -- lifts to `P_J(𝔸)`
  let nP := map F _ (fam.P J) incN n
  let mL : AM := map F _ M (eL ≫ Standard.leviHom tL fam.ν ∅) m.val
  have hnP : map F _ G (fam.p J) nP = nG n := by
    change map F _ G (fam.p J) (map F _ (fam.P J) incN n) = _
    rw [← map_comp_apply_of_hom, hincN]
  have hmL : jA mL = mG m := by
    change map F M G j (map F _ M (eL ≫ Standard.leviHom tL fam.ν ∅) m.val) = _
    rw [← map_comp_apply_of_hom, Category.assoc, heL]
  have hnL : πL nP = map F _ M (Standard.unipotentHom tL fam.ν ∅) (map F _ _ πN n) := by
    change map F (fam.P J) M ret (map F _ (fam.P J) incN n) = _
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, hπN]
  have hmL' : mL = map F _ M (Standard.leviHom tL fam.ν ∅) (mapNormOne F _ _ eL m).val := by
    rw [mapNormOne_val]
    exact map_comp_apply_of_hom _ _
  let r := nP * map F M (fam.P J) (fam.l J) (mL * m')
  have hr : map F _ G (fam.p J) r = nG n * mG m * positiveTorusMap F fam.i a := by
    change map F _ G (fam.p J) (nP * map F M (fam.P J) (fam.l J) (mL * m')) = _
    rw [map_mul, hnP, ← map_comp_apply_of_hom, map_mul, hmL, hm'G, mul_assoc]
  let E := coordinates (fam.p J) (fam.iU J) (fam.l J) (fam.isUnipotentRadical J)
  let zc := E.symm r
  have hz : E zc = r := E.apply_symm_apply r
  have hπ : πL r = zc.2 := by
    rw [← hz]
    exact proj_coordinates (fam.p J) (fam.iU J) (fam.l J) (fam.isUnipotentRadical J) zc
  have hrprod : zc.1.val * jA zc.2 = map F _ G (fam.p J) r := by
    rw [← hz]
    exact (map_coordinates (fam.p J) (fam.iU J) (fam.l J) (fam.isUnipotentRadical J) zc).symm
  have hπr : πL r = πL nP * (mL * m') := by
    change πL (nP * map F M (fam.P J) (fam.l J) (mL * m')) = _
    rw [map_mul, leviProjection_levi]
  -- the Levi Siegel point
  let y : AM := πL nP * mL * positiveTorusMap F tL nT
  have hzy : zc.2 = zM z₀ * y := by
    rw [← hπ, hπr, ← hdec]
    have hcomm := (positivePointMap_commute F M (fam.A J) (fam.a J) hc z₀ (πL nP * mL)).eq
    change πL nP * (mL * (zM z₀ * n₁)) = zM z₀ * (πL nP * mL * positiveTorusMap F tL nT)
    rw [hnT, ← mul_assoc (zM z₀), hcomm]
    group
  have hx' : x = zc.1.val * jA (zM z₀ * y) * k := by
    rw [← hzy, hrprod, hr, ← hprod]
  have hyS : y ∈ siegelSet hiL hKR hρL CM (simpleFinset fam.ν hL hiL) T₁ := by
    refine (mem_siegelSet_iff hiL hKR hρL CM (simpleFinset fam.ν hL hiL) T₁ y).mpr
      ⟨map F _ _ πN n, ⟨n, hn, rfl⟩, mapNormOne F _ _ eL m, ⟨m, hm, rfl⟩, nT, ?_, 1,
        (fam.projectedLeviCompact J K).one_mem, ?_⟩
    · intro β hβ
      have hβJ : β ∈ J.val := by
        rw [mem_simpleFinset, hroots] at hβ
        exact hβ
      have hβS : β ∈ SR := by
        rw [← Finset.mem_coe, hSR]
        exact hβJ
      have h0 := ha β hβS
      rw [map_sub, positiveTorusMap_apply, eval_height_torus, realParameterPairing_tmul,
        one_mul] at h0
      rw [map_sub, positiveTorusMap_apply, eval_height_torus, realParameterPairing_tmul, one_mul,
        hnTroot β hβJ]
      exact h0
    · rw [mul_one, ← hnL, ← hmL']
  have hy1 : y ∈ normOneSubgroup F M := by
    refine (normOneSubgroup F M).mul_mem ((normOneSubgroup F M).mul_mem ?_ ?_) ?_
    · rw [hnL]
      exact unipotentPoints_le_normOne hL hiL hνL (empty_subset _) ⟨map F _ _ πN n, rfl⟩
    · rw [hmL']
      exact map_normOneSubgroup_le F _ M _ ⟨_, (mapNormOne F _ _ eL m).property, rfl⟩
    · rw [hnT]
      exact n₁.property
  refine ⟨zc.1, z₀, y, ⟨k, hkK⟩, (nG n * mG m)⁻¹, n₁, ⟨(n, m), ⟨hn, hm⟩, rfl⟩, hx', hyS, hy1,
    ?_, ?_⟩
  · rw [hdec, hm'G, ← hprod]
    change positiveTorusMap F fam.i a =
      (nG n * mG m)⁻¹ * (nG n * mG m * positiveTorusMap F fam.i a * k) * k⁻¹
    group
  · intro β hβ
    have hβJ : β ∈ J.val := by
      rw [← hSR]
      exact hβ
    have hU : zc.1.val ∈ AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range (Standard.unipotentHom fam.i fam.ν J.val)) := by
      rw [(Standard.isRepresentedBy_unipotentHom fam.i fam.ν J.val).2,
        ← fam.range_radical_eq_standardUnipotent J]
      exact zc.1.property
    have hsTG : jA (zM z₀) = map F fam.T.toGrp G fam.i sT.val := by
      rw [← hsTM, ← map_comp_apply_of_hom, fam.torus_comp J]
    rw [hx', show height fam.maximalSplit hK hρ (zc.1.val * jA (zM z₀ * y) * k) =
        height fam.maximalSplit hK hρ (zc.1.val * jA (zM z₀ * y)) from
      congrArg (toA0 fam.maximalSplit.isSplitSubtorus.1 hρ) (hK.height_mul_right _ hkK),
      Idempotence.height_radical_mul fam.connectedReductive fam.maximalSplit fam.generic hK hρ
        J.property ⟨zc.1.val, hU⟩, map_mul, hsTG, eval_height_torus_mul, hsTroot β hβJ, zero_add,
      fam.height_map_levi_eq_projected J hK hρ hiL hρL y]

end Langlands.Global.StandardParabolicFamily
