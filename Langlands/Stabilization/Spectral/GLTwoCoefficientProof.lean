import Langlands.Stabilization.Spectral.GLTwoCoefficient
import Langlands.Stabilization.Spectral.PinnedDatum
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoBorelsProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoTransferProof
import Langlands.GroupScheme.Rational.GeneralLinearCentralizer
import Langlands.GroupScheme.Torus.ExponentCocharacters
import Langlands.Global.PositiveRealTorusLog
import Langlands.Global.AdelicInducedInnerProductGramCoordinateProof
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicIntertwiningNormalizedLevi
import Langlands.Global.AdelicSplitCentreUnitaryCharacter
import Langlands.Global.AdelicRankOneGaloisOrbitHeight
import Langlands.Global.AdelicProperParabolicCentralRay
import Langlands.Global.AdelicGroupParabolicSpectrumReduction
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Reductive.RationalPointDensityProof

/-! # Height coordinates and the two rational normalizer classes -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.Global.RestrictionSplitCentre GaloisPointComparison
  Langlands.GroupScheme.GeneralLinear LeviHeight

namespace MeasuredTwo

local notation "k" => CommRingCat.of ℚ
local notation "S₀" => Spec (CommRingCat.of ℚ)
local notation "H" => AdelicGroupPoints ℚ GLTwo.G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup ℚ GLTwo.G
local notation "w" => GLTwoTransfer.exchange
private abbrev Idx := ULift.{0} (Fin 2)
local notation "I" => Idx
local notation "T" => splitTorus.commGroupScheme S₀ I
local notation "δ" => diagonalTorus (Fin 2) k
local notation "U" => CommGroupScheme.toGrp (Gm S₀)

section Density
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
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

end Density

variable {b : GLTwoBorels} {M : GroupScheme S₀} [IsAffine M.X.left]
  [LocallyOfFiniteType M.X.hom] (X : InducingParabolic b.D M)

local notation "V" => (Fin X.n → ℝ)
local notation "j" => X.l ≫ X.p
local notation "jA" => AdelicGroupPoints.map ℚ M GLTwo.G j

private theorem diag_eq (b : GLTwoBorels) :
    SubgroupFunctor.range (δ) = SubgroupFunctor.range (b.X.l ≫ b.X.p) := by
  have hi : Function.Injective (blockShapeWeight GLTwo.blocks) := by
    intro i l
    fin_cases i <;> fin_cases l <;> simp [GLTwoBorelsProof.wt_zero, GLTwoBorelsProof.wt_one]
  rw [b.diagonal, (isRepresentedBy_blockLevi (Fin 2) k (blockShapeWeight GLTwo.blocks)).2]
  ext Z g
  rw [mem_blockLevi_iff_isDiag_of_injective hi, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact isDiagonalGL_diagonalTorus (Fin 2) k z
  · intro h
    change IsDiagonalGL (pointsEquiv (Fin 2) k Z g) at h
    refine ⟨(splitTorus.pointsEquiv I Z).symm (diagUnits h), ?_⟩
    apply (pointsEquiv (Fin 2) k Z).injective
    rw [pointsEquiv_diagonalTorus, MulEquiv.apply_symm_apply, diagonalTorusUnits_diagUnits]

private theorem iso (h : parabolicLeviRationalImage ℚ X.p X.l =
    parabolicLeviRationalImage ℚ b.X.p b.X.l) :
    ∃ e : (T).toGrp ≅ M, e.hom ≫ j = δ := by
  have hj := X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup
  have hb := b.X.r.isCompatible.levi.isClosedSubgroup.comp b.X.r.isCompatible.parabolic.isClosedSubgroup
  have hd := isClosedSubgroup_diagonalTorus (Fin 2) k
  have hr : SubgroupFunctor.range (δ) = SubgroupFunctor.range (j) := by
    rw [diag_eq b]
    apply le_antisymm
    · apply range_le b.X.r.isCompatible.levi.isConnectedReductive _ _ hj
      exact fun x => le_of_eq h.symm (show map ℚ GLTwo.M GLTwo.G (b.X.l ≫ b.X.p)
        (rational ℚ GLTwo.M x) ∈ parabolicLeviRationalImage ℚ b.X.p b.X.l from ⟨x, rfl⟩)
    · apply range_le X.r.isCompatible.levi.isConnectedReductive _ _ hb
      exact fun x => le_of_eq h (show (jA) (rational ℚ M x) ∈
        parabolicLeviRationalImage ℚ X.p X.l from ⟨x, rfl⟩)
  exact ⟨hd.sourceIsoOfRangeEq hj hr, hd.sourceIsoOfRangeEq_hom_comp hj hr⟩

private def chart : RealCharacterDual ℚ M ≃ₗ[ℝ] (V) :=
  LinearEquiv.ofBijective ((coordinates X).comp (realCharacterDualMap ℚ M X.P X.l))
    ⟨(InducedInnerProductSesquilinear.coordinateMap_injective X.e).comp
      (InducedInnerProductSesquilinear.realCharacterDualMap_injective X.l X.hπ),
     (InducedInnerProductGram.coordinateMap_surjective X.e).comp
      (InducedInnerProductGram.realCharacterDualMap_surjective_of_levi X.r.isCompatible.levi)⟩

private theorem height_eq (m : AdelicGroupPoints ℚ M) :
    height X m = chart X (characterLog ℚ M m) := by
  rw [height, characterLog_map]
  rfl

private def dual (e : (T).toGrp ≅ M) : RealCharacterDual ℚ (T).toGrp ≃ₗ[ℝ]
    RealCharacterDual ℚ M where
  toLinearMap := realCharacterDualMap ℚ (T).toGrp M e.hom
  invFun := realCharacterDualMap ℚ M (T).toGrp e.inv
  left_inv v := by
    change realCharacterDualMap ℚ _ _ e.inv (realCharacterDualMap ℚ _ _ e.hom v) = _
    rw [realCharacterDualMap_comp_apply, e.hom_inv_id, realCharacterDualMap_id_apply]
  right_inv v := by
    change realCharacterDualMap ℚ _ _ e.hom (realCharacterDualMap ℚ _ _ e.inv v) = _
    rw [realCharacterDualMap_comp_apply, e.inv_hom_id, realCharacterDualMap_id_apply]

private def coords (e : (T).toGrp ≅ M) : V ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  (chart X).symm.trans ((dual e).symm.trans
    ((PositiveRealTorus.dualCoordinatesEquiv ℚ T I (Iso.refl _)).trans
      (LinearEquiv.funCongrLeft ℝ ℝ Equiv.ulift.symm)))

private def ν (v : Fin 2 → ℤ) := splitTorus.exponentCocharacter S₀ I (fun i => v i.down)

private theorem ν_diag (v : Fin 2 → ℤ) :
    CommGroupScheme.groupHom (ν v) ≫ δ = diagonalCocharacter (Fin 2) k v :=
  comp_diagonalTorus_eq_diagonalCocharacter _ v fun _ x i =>
    congrFun (splitTorus.pointsEquiv_exponentCocharacter S₀ I (fun l => v l.down) x) ⟨i⟩

private def pt (e : (T).toGrp ≅ M) (t : AdelicGroupPoints ℚ U) (v : Fin 2 → ℤ) :=
  map ℚ (T).toGrp M e.hom (map ℚ U (T).toGrp (CommGroupScheme.groupHom (ν v)) t)

private theorem pt_map {e : (T).toGrp ≅ M} (he : e.hom ≫ j = δ)
    (t : AdelicGroupPoints ℚ U) (v : Fin 2 → ℤ) : (jA) (pt e t v) =
      map ℚ U GLTwo.G (diagonalCocharacter (Fin 2) k v) t := by
  rw [pt, ← map_comp_apply_of_hom, he, ← map_comp_apply_of_hom, ν_diag]

private def scale (t : AdelicGroupPoints ℚ U) : ℝ :=
  characterLog ℚ U t ((rationalCharacters.equivCharacterLattice _).symm (𝟙 (Gm S₀)))

private theorem pt_height (e : (T).toGrp ≅ M) (t : AdelicGroupPoints ℚ U) (v : Fin 2 → ℤ) :
    coords X e (height X (pt e t v)) = scale t • (fun i => (v i : ℝ)) := by
  rw [height_eq, pt, characterLog_map]
  change coords X e (chart X (dual e _)) = _
  simp only [coords, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  funext i
  rw [characterLog_map]
  change characterLog ℚ U t (characterRestrict (CommGroupScheme.groupHom (ν v))
    (PositiveRealTorus.coordinateCharacter ℚ I T (Iso.refl _) ⟨i⟩)) = scale t * (v i : ℝ)
  have h : characterRestrict (CommGroupScheme.groupHom (ν v))
      (PositiveRealTorus.coordinateCharacter ℚ I T (Iso.refl _) ⟨i⟩) =
      (rationalCharacters.equivCharacterLattice _).symm (Gm.powerHom S₀ (v i)) := by
    rw [PositiveRealTorus.coordinateCharacter, Iso.refl_hom, Category.id_comp]
    change (rationalCharacters.equivCharacterLattice _).symm (ν v ≫ splitTorus.proj S₀ I ⟨i⟩) = _
    rw [ν, splitTorus.exponentCocharacter_comp_proj]
  rw [h, Gm.powerHom_apply, map_zsmul, mul_comm, ← zsmul_eq_mul]
  exact AddMonoidHom.map_zsmul (characterLog ℚ U t) (v i) _

private theorem scalar_map {e : (T).toGrp ≅ M} (he : e.hom ≫ j = δ) (t : AdelicGroupPoints ℚ U) :
    (jA) (pt e t 1) = map ℚ U GLTwo.G (scalarTorus (Fin 2) k) t := by
  rw [pt_map X he, scalarTorus_eq_diagonalCocharacter]
  rfl

private theorem scalar_height (e : (T).toGrp ≅ M) (t : AdelicGroupPoints ℚ U) :
    coords X e (height X (pt e t 1)) = scale t • ![1, 1] := by
  rw [pt_height]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem centre {e : (T).toGrp ≅ M} (he : e.hom ≫ j = δ) :
    (centralHeights X).map (coords X e).toLinearMap = diagonalLine ∧
    ∃ t, scale t ≠ 0 := by
  have him := imageSubgroup_eq_canonicalSubgroup (scalarTorus_isSplitComponent (n := Fin 2) ℚ)
  have hinj : Function.Injective (jA) := by
    have hc := X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup
    let := hc.mono
    let : Mono (j).hom.hom := Over.mono_of_mono_left _
    intro m n h
    exact (cancel_mono ((j).hom.hom)).mp h
  have hle : (centralHeights X).map (coords X e).toLinearMap ≤ diagonalLine := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    change (jA) m ∈ canonicalSubgroup ℚ GLTwo.G at hm
    rw [← him] at hm
    obtain ⟨t, _, ht⟩ := hm
    have hh : pt e t 1 = m := hinj ((scalar_map X he t).trans ht)
    change coords X e (height X m) ∈ diagonalLine
    rw [← hh, scalar_height]
    exact diagonalLine.smul_mem _ (mem_diagonalLine 1)
  let f := Pinned.determinantLine ℚ 2 (by decide)
  obtain ⟨z, hz⟩ := (positiveCentreLogEquiv ℚ GLTwo.G b.D.hG).surjective
    (Multiplicative.ofAdd (f.symm 1))
  rw [positiveCentreLogEquiv_apply] at hz
  change characterLog ℚ GLTwo.G z.val = f.symm 1 at hz
  obtain ⟨t, _, ht⟩ := le_of_eq him.symm z.property
  have ht' : (jA) (pt e t 1) = z.val := (scalar_map X he t).trans ht
  have hn : scale t ≠ 0 := by
    intro h
    have h0 : height X (pt e t 1) = 0 := (coords X e).injective (by
      rw [scalar_height, h, zero_smul, map_zero])
    rw [height_eq] at h0
    have hm := (chart X).injective (h0.trans (map_zero (chart X)).symm)
    rw [← ht', characterLog_map, hm, map_zero] at hz
    have heq := congrArg f hz
    rw [map_zero, LinearEquiv.apply_symm_apply] at heq
    exact zero_ne_one heq
  refine ⟨le_antisymm hle ?_, t, hn⟩
  apply Submodule.span_le.mpr
  rw [Set.singleton_subset_iff]
  apply (Submodule.smul_mem_iff _ hn).mp
  exact ⟨height X (pt e t 1), Submodule.subset_span ⟨pt e t 1, by
      change (jA) (pt e t 1) ∈ canonicalSubgroup ℚ GLTwo.G
      rw [ht']
      exact z.property, rfl⟩,
    scalar_height X e t⟩

private theorem det {e : (T).toGrp ≅ M} (he : e.hom ≫ j = δ)
    (θ : H ≃* H) (d : H) (ha : ∃! B, IsAction X θ d B)
    (σ : GLTwo.G ≅ GLTwo.G) (hσ : ∀ g, map ℚ GLTwo.G GLTwo.G σ.hom g = adjoint θ d g)
    (B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (c : ℝ) (hB : HasDiagonalDet σ B c) :
    (leviDatum X θ).det d = c := by
  obtain ⟨hc, t, ht⟩ := centre X he
  let E := coords X e
  have hv (v : Fin 2 → ℤ) : E (action X θ d (E.symm fun i => (v i : ℝ))) =
      B (fun i => (v i : ℝ)) := by
    obtain ⟨v', hcomp, hBv⟩ := hB.cocharacters v
    have hpt : (jA) (pt e t v') = adjoint θ d ((jA) (pt e t v)) := by
      rw [pt_map X he, pt_map X he, ← hσ, ← map_comp_apply_of_hom, hcomp]
    have h := congrArg E ((action_spec X ha).2 _ _ hpt)
    have hm : height X (pt e t v) = E.symm (scale t • fun i => (v i : ℝ)) :=
      E.eq_symm_apply.mpr (pt_height X e t v)
    rw [hm, map_smul, map_smul, map_smul, show E (height X (pt e t v')) = _ from
      pt_height X e t v', ← hBv] at h
    exact smul_right_injective (Fin 2 → ℝ) ht h
  have hconj : E.conj (action X θ d) = B := by
    apply (Pi.basisFun ℝ (Fin 2)).ext
    intro i
    have hh : (fun l => (((Pi.single i 1 : Fin 2 → ℤ) l) : ℝ)) = (Pi.single i 1 : Fin 2 → ℝ) := by
      ext l
      simp [Pi.single_apply]
    rw [Pi.basisFun_apply, ← hh]
    exact hv (Pi.single i 1)
  have hcomm (x : V) : E ((action X θ d - 1) x) = (B - 1) (E x) := by
    rw [← hconj, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
      LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Module.End.one_apply, Module.End.one_apply]
  let Q := Submodule.Quotient.equiv _ _ E hc
  rw [← hB.det, LeviDatum.det, quotientDet, quotientDet]
  erw [← LinearMap.det_conj _ Q]
  congr 1
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Q.surjective y
  erw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  refine Submodule.Quotient.induction_on _ x (fun z => ?_)
  exact congrArg diagonalLine.mkQ (hcomm z)

private theorem exchange_mem (b : GLTwoBorels) (θ : H ≃* H) (σ : GLTwo.G ≅ GLTwo.G)
    (hσ : ∀ g, map ℚ GLTwo.G GLTwo.G σ.hom g = adjoint θ w g)
    (r : GLTwo.Exchange b.X b.Y σ) :
    w ∈ twistedNormalizer Γ (parabolicLeviRationalImage ℚ b.X.p b.X.l) θ := by
  have he : (b.X.l ≫ b.X.p) ≫ σ.hom = r.levi.hom ≫ b.X.l ≫ b.X.p := by
    rw [Category.assoc, r.embedding, ← Category.assoc, r.onLevi, Category.assoc, b.compatible.levi]
  let f := map ℚ GLTwo.M GLTwo.G (b.X.l ≫ b.X.p)
  have h (x) : adjoint θ w (f (rational ℚ GLTwo.M x)) =
      f (rational ℚ GLTwo.M (GLTwo.M.affinePointsTarget r.levi.hom (CommAlgCat.of ℚ ℚ) x)) := by
    dsimp only [f]
    rw [← hσ, ← map_comp_apply_of_hom, he, map_comp_apply_of_hom]
    exact congrArg _ (DFunLike.congr_fun (rational_naturality ℚ GLTwo.M r.levi.hom) x).symm
  refine ⟨⟨_, rfl⟩, le_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (h x).symm⟩
  · rintro _ ⟨x, rfl⟩
    let y := GLTwo.M.affinePointsTarget r.levi.inv (CommAlgCat.of ℚ ℚ) x
    have hy : GLTwo.M.affinePointsTarget r.levi.hom (CommAlgCat.of ℚ ℚ) y = x := by
      simp only [y, affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom,
        r.levi.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    exact ⟨_, ⟨y, rfl⟩, (h y).trans (congrArg (fun a => f (rational ℚ GLTwo.M a)) hy)⟩

private theorem norms (b : GLTwoBorels) (θ : H ≃* H)
    (hθ : θ = MulEquiv.refl _ ∨ θ = GLTwoTransfer.pinned) :
    let L := parabolicLeviRationalImage ℚ b.X.p b.X.l
    1 ∈ twistedNormalizer Γ L θ ∧ w ∈ twistedNormalizer Γ L θ := by
  let L := parabolicLeviRationalImage ℚ b.X.p b.X.l
  have ho := exchange_mem b _ _ glTwoTransfer.2.1.2.1 b.ordinary
  have hw : w ∈ twistedNormalizer Γ L θ := by
    rcases hθ with rfl | rfl
    · exact ho
    · exact exchange_mem b _ _ glTwoTransfer.2.2.2.1 b.pinned
  have h1 : 1 ∈ twistedNormalizer Γ L (MulEquiv.refl _) :=
    mem_twistedNormalizer_iff.mpr ⟨(Γ).one_mem, fun x => by simp⟩
  have hn := mul_inv_mem_rationalNormalizer h1 ho
  rw [inv_one, mul_one] at hn
  have hh := mul_mem_twistedNormalizer ((rationalNormalizer Γ L).inv_mem hn) hw
  rw [inv_mul_cancel] at hh
  exact ⟨hh, hw⟩

private theorem determinants (ha : LeviHeightActionStatement) (θ : H ≃* H)
    (hθ : IsGeometricTwist θ) (ht : θ = MulEquiv.refl _ ∨ θ = GLTwoTransfer.pinned)
    (he : parabolicLeviRationalImage ℚ X.p X.l = parabolicLeviRationalImage ℚ b.X.p b.X.l)
    (h1 : 1 ∈ twistedNormalizer Γ (leviDatum X θ).MF θ)
    (hw : w ∈ twistedNormalizer Γ (leviDatum X θ).MF θ) :
    (leviDatum X θ).det 1 = 0 ∧ (leviDatum X θ).det w = -2 := by
  obtain ⟨e, he'⟩ := iso X he
  have hu := (ha X θ hθ).2
  constructor
  · rcases ht with rfl | rfl
    · refine det X he' _ _ (hu _ h1).1 (Iso.refl _) ?_ 1 _ ?_
      · intro g
        rw [adjoint_apply, MulEquiv.refl_apply, one_mul, inv_one, mul_one]
        change g ≫ 𝟙 GLTwo.G.X = g
        exact Category.comp_id _
      · have hs : diagonalLine ≤ diagonalLine.comap ((1 : Module.End ℝ (Fin 2 → ℝ)) - 1) := by simp
        refine ⟨fun v => ⟨v, Category.comp_id _, rfl⟩, hs, quotientDet_one_sub_one hs⟩
    · refine det X he' _ _ (hu _ h1).1 GLTwo.θ ?_ _ _ (glTwoRegularity k).2.1
      intro g
      rw [adjoint_apply, one_mul, inv_one, mul_one]
      rfl
  · rcases ht with rfl | rfl
    · exact det X he' _ _ (hu _ hw).1 _ glTwoTransfer.2.1.2.1 _ _ glTwoTransfer.2.1.1
    · exact det X he' _ _ (hu _ hw).1 _ glTwoTransfer.2.2.2.1 _ _ glTwoTransfer.2.2.1

private theorem result : GLTwoCoefficientStatement := by
  intro ha b M _ _ X θ hθ ht L hL hp hc
  obtain ⟨h1, hw⟩ : 1 ∈ twistedNormalizer Γ L.MF θ ∧ w ∈ twistedNormalizer Γ L.MF θ := by
    rw [hL]
    exact norms b θ ht
  obtain ⟨hd₁, hd₂⟩ := determinants X ha θ hθ ht hL h1 hw
  let p : TwistedClass Γ L.MF θ := ⟦⟨1, h1⟩⟧
  let q : TwistedClass Γ L.MF θ := ⟦⟨w, hw⟩⟧
  have dp : L.classDet p = 0 := hd₁
  have dq : L.classDet q = -2 := hd₂
  have hcases : ∀ x : TwistedClass Γ L.MF θ, x = p ∨ x = q := by
    intro x
    refine Quotient.inductionOn x ?_
    intro d
    have hr : d.val ∈ rationalNormalizer Γ L.MF := by
      simpa using mul_inv_mem_rationalNormalizer h1 d.property
    rcases hc _ hr with h | h
    · left
      symm
      apply Quotient.sound
      change d.val * (1 : H)⁻¹ ∈ L.MF
      simpa using h
    · exact Or.inr (Quotient.sound h).symm
  have horder : weylOrder Γ L.MF = 2 := by
    let _ : Nonempty (TwistedClass Γ L.MF θ) := ⟨p⟩
    rw [← nat_card_twistedClass (θ := θ), Nat.card_eq_two_iff]
    refine ⟨p, q, ?_, ?_⟩
    · intro h
      rw [h, dq] at dp
      norm_num at dp
    · ext x
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true] using hcases x
  refine ⟨(ha X θ hθ).1.mpr hp, horder, h1, hd₁, hw, dq, ?_, ?_⟩
  · intro r
    exact (hcases r.val).resolve_left fun h => r.property (h ▸ dp)
  · change L.coefficient q = _
    rw [LeviDatum.coefficient, horder, dq]
    norm_num

end MeasuredTwo

theorem glTwoCoefficient : GLTwoCoefficientStatement := MeasuredTwo.result

end Langlands.Stabilization.Spectral
