import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInducedJacquetExponentGapProof
import Langlands.Representation.Exponents.GeometricLemmaTemperedExponentBound

/-! # Tempered central exponents of induced discrete series along semistandard Levis

Let `p` and `q` be semistandard spectral indices, `π` a discrete series of `levi p` (square
integrable modulo the split component of its Levi model), and `z = λ(t)` the value of a
cocharacter `λ` presenting `q` at a unit `t` with `tⁿ → 0`. Every central exponent `χ` of
the normalized Jacquet module along `radical q` of the normalized induction of a member of
the unitary unramified orbit of `π`, or of its contragredient, satisfies `|χ(z)| ≤ 1`, and
the values `|χ(z)| < 1` are bounded by a fixed `r < 1` over the whole orbit. No hypothesis on
the ranks or on the conjugacy of `levi p` and `levi q` is made.
-/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open GroupScheme Aubert.General Plancherel Aubert.General.RepresentedParabolic

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

private local instance temperedExponentLeviAffine (p : SemistandardSpectralIndex i) :
    IsAffineHom (chosenLeviModel p).scheme.X.hom := (chosenLeviModel p).reductive.isAffineHom

section Comparison

variable (p q : SemistandardSpectralIndex i)
  {P N Q V : GroupScheme (Spec (CommRingCat.of F))}
  (pp : P ⟶ G) (l : (chosenLeviModel p).scheme ⟶ P) (r : N ⟶ P)
  (hp : IsParabolicSubgroup pp) (hl : IsRationalLeviSubgroup l)
  (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r))
  (qq : Q ⟶ G) (lQ : (chosenLeviModel q).scheme ⟶ Q) (rQ : V ⟶ Q)
  (hq : IsParabolicSubgroup qq) (hlQ : IsRationalLeviSubgroup lQ)
  (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
  (hmulQ : IsIso (subgroupMultiplication lQ rQ))
  (eP : pointImage pp = parabolic p) (eM : pointImage (l ≫ pp) = levi p)
  (eU : pointImage (r ≫ pp) = radical p)
  (eMQ : pointImage (lQ ≫ qq) = levi q) (eUQ : pointImage (rQ ≫ qq) = radical q)
  {AL : CommGroupScheme (Spec (CommRingCat.of F))} (aL : AL.toGrp ⟶ (chosenLeviModel q).scheme)

set_option maxHeartbeats 1600000 in
include r hp hl hr hmul hq hlQ hrQ hmulQ eP eM eU eUQ in
/-- **Non-strict bound for one representation.** Let `B'` be a representation of `levi p`
square integrable modulo the split component of the Levi model of `p`. Let `levi q` be
presented by `Q = LU`, with `L` the Levi model of `q`, `Q` the parabolic of a cocharacter
`λ` of `G`, and `λ = mu_L` through a split component `A_L` of `L`. Then every generalized
eigencharacter `χ` of `A_L(F)` on the normalized Jacquet module of the induced
representation satisfies `|χ(mu_L(t))| ≤ 1` whenever `t^n → 0`. -/
theorem norm_cocharacterPoints_le_one_of_inducedJacquet
    (hG : IsConnectedReductive G)
    (hle : l ≫ pp = (chosenLeviModel p).inclusion)
    {lam : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (hlamL : SubgroupFunctor.range (lQ ≫ qq) = Dynamic.centralizer lam)
    (hlamU : SubgroupFunctor.range (rQ ≫ qq) = Dynamic.unipotent lam)
    (haL : IsSplitComponent aL) (muL : cocharacterLattice AL)
    (hmuL : CommGroupScheme.groupHom muL ≫ aL ≫ lQ ≫ qq = lam)
    {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (a : A.toGrp ⟶ (chosenLeviModel p).scheme) (ha : IsSplitComponent a)
    [((chosenLeviModel p).splitCenter a).Normal]
    [MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
    [BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
    (mu : Measure (levi p ⧸ (chosenLeviModel p).splitCenter a)) [mu.IsHaarMeasure]
    (B' : SmoothRep.{0, u, uV} ℂ (levi p))
    (hB' : IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter a)
      ((chosenLeviModel p).splitCenter_le_center a ha) B'.representation mu)
    (χ : rationalPoints AL.toGrp →* ℂˣ)
    (hχ : IsGeneralizedEigencharacter
      (((inducedJacquetModule p q B').representation).comp
        (componentLeviMap q qq lQ eMQ aL)) χ)
    (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0)) :
    ‖(χ (CocharacterUniformizer.cocharacterPoints F AL muL t) : ℂ)‖ ≤ 1 := by
  have := hl.isConnectedReductive.isAffineHom
  have : IsAffine (chosenLeviModel p).scheme.X.left :=
    isAffine_of_isAffineHom (chosenLeviModel p).scheme.X.hom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace pp l hp hl
  have := leviPoints_nonarchimedeanGroup pp l hp hl
  let mP := chosenLeviModel p
  let eTot : rationalPoints mP.scheme ≃ₜ* levi p :=
    (leviPointsEquiv pp l hp hl).trans (subgroupCongrContinuous eM)
  let σ := SmoothRep.pullback (leviPointsEquiv pp l hp hl)
    (SmoothRep.pullback (subgroupCongrContinuous eM.symm).symm B')
  -- the split component of the Levi model of `p`, inside its rational points
  let B : Subgroup (rationalPoints mP.scheme) := (rationalPoints.map a).range
  have hB : B ≤ Subgroup.center (rationalPoints mP.scheme) :=
    ha.isCentralSplitTorus.isCentral.range_le_center
  have : B.Normal := B.normal_of_le_center hB
  have hAB : B.map eTot.toMulEquiv.toMonoidHom = mP.splitCenter a := by
    have he : eTot.toMulEquiv.toMonoidHom = mP.pointHomeomorph.toMulEquiv.toMonoidHom := by
      apply MonoidHom.ext
      intro m
      apply Subtype.ext
      change rationalPoints.map (l ≫ pp) m = rationalPoints.map mP.inclusion m
      rw [hle]
    rw [he]
    rfl
  let φ := quotientContinuousMulEquiv eTot (mP.splitCenter a) B hAB
  let : MeasurableSpace (rationalPoints mP.scheme ⧸ B) := borel _
  have : BorelSpace (rationalPoints mP.scheme ⧸ B) := ⟨rfl⟩
  let μH : Measure (rationalPoints mP.scheme ⧸ B) := mu.map φ.symm
  have hμ : μH.map φ = mu := by
    simp only [μH]
    rw [Measure.map_map (map_continuous φ).measurable (map_continuous φ.symm).measurable]
    have hid : (φ ∘ φ.symm : _ → _) = id := funext fun x => φ.apply_symm_apply x
    rw [hid, Measure.map_id]
  have hSI₁ : IsSquareIntegrableModCentralSubgroup B hB
      (B'.representation.comp eTot.toMonoidHom) μH :=
    (isSquareIntegrableModCentralSubgroup_comp_iff eTot (mP.splitCenter a)
      (mP.splitCenter_le_center a ha) B hB hAB mu μH hμ B'.representation).mpr hB'
  have : T2Space (rationalPoints mP.scheme) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space F mP.scheme
  have : SecondCountableTopology (rationalPoints mP.scheme) :=
    RationalPointFamily.reductiveRationalPoint_secondCountable F mP.scheme mP.reductive
  have hclosed : IsClosed (B : Set (rationalPoints mP.scheme)) := by
    have h := RepresentedParabolic.isClosed_pointImage a ha.1.1.2
    convert h using 1
  have : CompactSpace (Subgroup.center (rationalPoints mP.scheme) ⧸
      B.subgroupOf (Subgroup.center (rationalPoints mP.scheme))) :=
    compactSpace_center_quotient_splitComponent mP.reductive ha
  let : MeasurableSpace (rationalPoints mP.scheme ⧸
    Subgroup.center (rationalPoints mP.scheme)) := borel _
  have : BorelSpace (rationalPoints mP.scheme ⧸
    Subgroup.center (rationalPoints mP.scheme)) := ⟨rfl⟩
  let haar : Measure (rationalPoints mP.scheme ⧸ Subgroup.center (rationalPoints mP.scheme)) :=
    Measure.haar
  have hσ : IsSquareIntegrableModCenter σ.representation haar :=
    ((centralSubgroupCoefficientLpComparison (rationalPoints mP.scheme) B hB hclosed μH haar _
      (B'.representation.comp eTot.toMonoidHom)).2).mp hSI₁
  have hχ' := (isGeneralizedEigencharacter_iff_of_equiv
    (inducedJacquetComponentEquiv p q pp l r hp hl hr hmul qq lQ rQ hq hlQ hrQ hmulQ eP eM eU
      eMQ eUQ aL B') χ).mpr hχ
  obtain ⟨n, _, zs, _, D, hD⟩ := representedGeometricLemma.{u, uV} F G hG _ _ _ _ _ _
    pp l r hp hl hr hmul qq lQ rQ hq hlQ hrQ hmulQ
  exact norm_cocharacterPoints_le_one_of_isGluedFrom D hD hlamL hlamU haL muL hmuL
    haar σ hσ χ hχ' t ht

end Comparison

section Main

open Langlands.AlgebraicGeometry.PointTopology

local instance temperedExponentModelFiniteType (p : SemistandardSpectralIndex i) :
    LocallyOfFiniteType (chosenLeviModel p).scheme.X.hom := by
  let := (chosenLeviModel p).reductive.smooth
  infer_instance

set_option maxHeartbeats 4000000 in
/-- **Tempered central exponents over a unitary orbit.** Let `π` be an irreducible admissible
representation of `levi p` square integrable modulo the split component of the Levi model of
`p`, let `rq` present `q` by a cocharacter `λ`, and let `z` be the central point `λ(t)` of
`levi q` for a unit `t` with `tⁿ → 0`. There is `r < 1` such that for every member `B` of the
unitary unramified orbit of `π` and every central exponent `χ` of the normalized Jacquet
module along `radical q` of the normalized induction of `B` or of its contragredient,
`|χ(z)| ≤ 1`, and `|χ(z)| ≤ r` whenever `|χ(z)| < 1`. -/
theorem inducedJacquetTemperedExponentBound (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (p q : SemistandardSpectralIndex i)
    (rq : CocharacterPresentation hG q)
    {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (a : A.toGrp ⟶ (chosenLeviModel p).scheme) (ha : IsSplitComponent a)
    [((chosenLeviModel p).splitCenter a).Normal]
    [MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
    [BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
    (mu : Measure (levi p ⧸ (chosenLeviModel p).splitCenter a)) [mu.IsHaarMeasure]
    (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
    (hπ : IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter a)
      ((chosenLeviModel p).splitCenter_le_center a ha) π.obj.representation mu)
    (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
    (z : Subgroup.center (levi q))
    (hz : ((z : levi q) : rationalPoints G) =
      BruhatTits.DynamicUnipotentContainment.cocharPoint rq.hom t) :
    ∃ r : ℝ, r < 1 ∧
      ∀ (B : UnitaryOrbitRepresentative (chosenLeviModel p).normCharacters π)
        (χ : Subgroup.center (levi q) →* ℂˣ),
        (IsCentralExponent (inducedJacquetModule p q B.val.obj).representation χ ∨
          IsCentralExponent (inducedJacquetModule p q B.val.obj.contragredient).representation
            χ) →
        ‖(χ z : ℂ)‖ ≤ 1 ∧ (‖(χ z : ℂ)‖ < 1 → ‖(χ z : ℂ)‖ ≤ r) := by
  let mP := chosenLeviModel p
  let mQ := chosenLeviModel q
  -- parabolic data: `p` from one defining cocharacter, `q` from `rq`
  let rp := CocharacterPresentation.ofCoverage hG semistandardSpectralDynamicCoverage hi p
  obtain ⟨P, N, pp, l, r, hp, hl, hr, hmul, hle, hPp, hPr⟩ :=
    exists_parabolicDatum_of_centralizer_eq hG rp.hom mP.inclusion mP.closed
      (mP.represents.2.trans rp.levi_eq.symm)
  obtain ⟨Q, V, qq, lQ, rQ, hq, hlQ, hrQ, hmulQ, hleQ, _, hQr⟩ :=
    exists_parabolicDatum_of_centralizer_eq hG rq.hom mQ.inclusion mQ.closed
      (mQ.represents.2.trans rq.levi_eq.symm)
  have eP : pointImage pp = parabolic p := by
    rw [pointImage_eq_range_carrier, hPp, rp.parabolic_eq]
  have eM : pointImage (l ≫ pp) = levi p := by
    rw [hle, pointImage_eq_range_carrier, mP.represents.2]
  have eU : pointImage (r ≫ pp) = radical p := by
    rw [pointImage_eq_range_carrier, hPr, rp.radical_eq]
  have eMQ : pointImage (lQ ≫ qq) = levi q := by
    rw [hleQ, pointImage_eq_range_carrier, mQ.represents.2]
  have eUQ : pointImage (rQ ≫ qq) = radical q := by
    rw [pointImage_eq_range_carrier, hQr, rq.radical_eq]
  have hlamL : SubgroupFunctor.range (lQ ≫ qq) = Dynamic.centralizer rq.hom := by
    rw [hleQ]
    exact mQ.represents.2.trans rq.levi_eq.symm
  have hrepQ : (Dynamic.centralizer rq.hom).IsRepresentedBy (lQ ≫ qq) := by
    rw [hleQ, rq.levi_eq]
    exact mQ.represents
  -- a split component of the Levi model of `q`, through which `rq` factors
  obtain ⟨AL, aL, haL⟩ := exists_isSplitComponent mQ.scheme
  obtain ⟨muL, hmuL⟩ := haL.exists_cocharacter_factor_of_dynamicCentralizer rq.hom hrepQ
  -- the point `z` is the image of `muL(t)` in the center of `levi q`
  have hcent : ∀ x, componentLeviMap q qq lQ eMQ aL x ∈ Subgroup.center (levi q) := by
    intro x
    have h0 := splitComponentPointsMap_mem_center (lQ ≫ qq) haL x
    rw [Subgroup.mem_center_iff] at h0 ⊢
    intro g
    obtain ⟨g', rfl⟩ := (MulEquiv.subgroupCongr eMQ).surjective g
    change (MulEquiv.subgroupCongr eMQ) g' * (MulEquiv.subgroupCongr eMQ)
        (splitComponentPointsMap (lQ ≫ qq) aL x) =
      (MulEquiv.subgroupCongr eMQ) (splitComponentPointsMap (lQ ≫ qq) aL x) *
        (MulEquiv.subgroupCongr eMQ) g'
    rw [← map_mul, ← map_mul, h0 g']
  let jC : rationalPoints AL.toGrp →* Subgroup.center (levi q) :=
    (componentLeviMap q qq lQ eMQ aL).codRestrict _ hcent
  let t0 := CocharacterUniformizer.cocharacterPoints F AL muL t
  have hjz : jC t0 = z := by
    apply Subtype.ext
    apply Subtype.ext
    change rationalPoints.map (lQ ≫ qq) (rationalPoints.map aL t0) =
      ((z : levi q) : rationalPoints G)
    rw [hz]
    have h1 := splitComponentPointsMap_cocharacterPoints qq lQ aL muL t
    rw [splitComponentPointsMap_val, hmuL] at h1
    exact h1
  have hχz : ∀ χ : Subgroup.center (levi q) →* ℂˣ, (χ.comp jC) t0 = χ z := by
    intro χ
    rw [MonoidHom.comp_apply, hjz]
  have hred : ∀ (B'' : SmoothRep.{0, u, uV} ℂ (levi p)) (χ : Subgroup.center (levi q) →* ℂˣ),
      IsCentralExponent (inducedJacquetModule p q B'').representation χ →
      IsGeneralizedEigencharacter
        (((inducedJacquetModule p q B'').representation).comp
          (componentLeviMap q qq lQ eMQ aL)) (χ.comp jC) := by
    intro B'' χ hχ
    exact isGeneralizedEigencharacter_comp_of_isCentralExponent
      (inducedJacquetModule p q B'').representation (componentLeviMap q qq lQ eMQ aL) hcent χ hχ
  -- the bound by one, for every square-integrable inducing representation
  have hC := mP.splitCenter_le_center a ha
  have hle1 : ∀ B'' : SmoothRep.{0, u, uV} ℂ (levi p),
      IsSquareIntegrableModCentralSubgroup (mP.splitCenter a) hC B''.representation mu →
      ∀ χ : Subgroup.center (levi q) →* ℂˣ,
        IsCentralExponent (inducedJacquetModule p q B'').representation χ →
        ‖(χ z : ℂ)‖ ≤ 1 := by
    intro B'' hB'' χ hχ
    have h := norm_cocharacterPoints_le_one_of_inducedJacquet p q pp l r hp hl hr hmul qq lQ rQ
      hq hlQ hrQ hmulQ eP eM eU eMQ eUQ aL hG hle hlamL hQr haL muL hmuL a ha
      mu B'' hB'' (χ.comp jC) (hred B'' χ hχ) t ht
    rwa [hχz] at h
  -- finiteness, over the orbit of `π` and over the orbit of its contragredient
  have hcof : CompactOpenCofinal (levi p) :=
    compactOpenCofinal_of_isClosed
      (isClosed_rationalPoint_subgroup F p.levi mP.inclusion mP.represents mP.closed)
  have : mu.IsInvInvariant := isInvInvariant_splitCenterHaar p a ha mu
  let πc := IrreducibleAdmissibleRep.contragredient hcof π
  obtain ⟨R1, hR1, hmem1⟩ := exists_finite_inducedJacquet_exponentNorms p q pp l r hp hl hr hmul
    qq lQ rQ hq hlQ hrQ hmulQ eP eM eU eMQ eUQ aL hG hle haL π.obj π.property.1 π.property.2 t0
  obtain ⟨R2, hR2, hmem2⟩ := exists_finite_inducedJacquet_exponentNorms p q pp l r hp hl hr hmul
    qq lQ rQ hq hlQ hrQ hmulQ eP eM eU eMQ eUQ aL hG hle haL πc.obj πc.property.1 πc.property.2
    t0
  let S : Set ℝ≥0 := {x | x ∈ R1 ∪ R2 ∧ (x : ℝ) < 1}
  have hS : S.Finite := (hR1.union hR2).subset fun x hx => hx.1
  have : Finite S := hS.to_subtype
  obtain ⟨r0, _, hr0, hr0S⟩ :=
    exists_lt_one_forall_le (fun x : S => ((x : ℝ≥0) : ℝ)) (fun x => x.2.2)
  have hfinal : ∀ χ : Subgroup.center (levi q) →* ℂˣ, ‖(χ z : ℂ)‖₊ ∈ R1 ∪ R2 →
      ‖(χ z : ℂ)‖ < 1 → ‖(χ z : ℂ)‖ ≤ r0 := by
    intro χ hmem hlt
    exact hr0S ⟨‖(χ z : ℂ)‖₊, hmem, hlt⟩
  refine ⟨r0, hr0, ?_⟩
  intro B χ hχ
  obtain ⟨ψ0, hψ0⟩ := B.property
  let φ := (unitaryUnramifiedInclusion mP.normCharacters ψ0).val.toMonoidHom
  have hφo : IsOpen (φ.ker : Set (levi p)) :=
    unramifiedCharacter_isOpen_ker mP.normCharacters
      (unitaryUnramifiedInclusion mP.normCharacters ψ0)
  have hcl : (Quotient.mk _ (IrreducibleAdmissibleRep.twist φ hφo π) :
      SmoothDualClass.{0, u, uV} (k := ℂ) (G := levi p)) = Quotient.mk _ B.val := hψ0
  let iB := (irreducibleAdmissibleProperty (k := ℂ) (G := levi p)).ι.mapIso
    (Classical.choice (Quotient.exact hcl))
  have hSI : IsSquareIntegrableModCentralSubgroup (mP.splitCenter a) hC
      B.val.obj.representation mu :=
    unitaryOrbitRepresentative_isDiscreteSeries mP.normCharacters π (mP.splitCenter a) hC mu
      hπ B
  rcases hχ with hχ | hχ
  · have h1 := hmem1 ψ0 φ (fun _ => rfl) B.val.obj (SmoothRep.equivOfIso iB).symm (χ.comp jC)
      (hred _ χ hχ)
    rw [hχz] at h1
    exact ⟨hle1 _ hSI χ hχ, hfinal χ (Or.inl h1)⟩
  · have hSIc : IsSquareIntegrableModCentralSubgroup (mP.splitCenter a) hC
        B.val.obj.contragredient.representation mu :=
      IsSquareIntegrableModCentralSubgroup.smoothContragredient (mP.splitCenter a) hC mu hcof
        hSI
    let e2 := SmoothRep.equivOfIso (SmoothRep.contragredientIso iB ≪≫
      SmoothRep.contragredientTwistIso φ hφo π.obj)
    have h2 := hmem2 ψ0⁻¹ φ⁻¹ (fun _ => rfl) B.val.obj.contragredient e2 (χ.comp jC)
      (hred _ χ hχ)
    rw [hχz] at h2
    exact ⟨hle1 _ hSIc χ hχ, hfinal χ (Or.inr h2)⟩

end Main

end Langlands.HarishChandraSchwartz.RationalSemistandard
