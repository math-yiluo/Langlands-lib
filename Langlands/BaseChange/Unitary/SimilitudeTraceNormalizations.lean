import Langlands.BaseChange.Unitary.SimilitudeConnectedReductivity
import Langlands.BaseChange.Unitary.SimilitudeDiagonalHaarComparisonProof
import Langlands.BaseChange.Unitary.SimilitudeTraceNormalizationsStatement
import Langlands.Global.CompactDiscreteQuotientUnimodularityProof
import Langlands.GroupScheme.AffinePointComparison
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndex
import Langlands.GroupScheme.Reductive.ArtinianCentrality
import Langlands.TraceFormula.PositiveQuotientTwistedTraceComparisonProof

/-! # Trace normalizations for the definite similitude groups -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

section CompactQuotient

variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "T" => Gm (Spec (CommRingCat.of k))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- On a compact positive rational quotient of a connected reductive group, every algebraic
character is detected on the scalar torus. -/
theorem scalarRestriction_injective_of_compactPositiveQuotient
    (i : (T).toGrp ⟶ G) (hG : IsConnectedReductive G)
    (hcompact : CompactSpace (PositiveRationalQuotient k G T i)) :
    Function.Injective (characterRestrict i) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro χ hχ
  by_contra hn
  let Q := positiveRationalSubgroup k G T i
  let F : AdelicGroupPoints k G → ℝ := fun x => characterLog k G x χ
  let f : AdelicGroupPoints k G →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (F x)
      map_one' := by simp [F]
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (characterLog k G (x * y) χ) = _
        rw [characterLog_mul]
        rfl }
  have hQ : Q ≤ f.ker := by
    apply sup_le
    · rintro _ ⟨x, _, rfl⟩
      change characterLog k G (AdelicGroupPoints.map k (T).toGrp G i x) χ = 0
      rw [characterLog_map]
      change characterLog k (T).toGrp x (characterRestrict i χ) = 0
      rw [hχ]
      exact (show GroupScheme.rationalCharacters (T).toGrp →+ ℝ from
        characterLog k (T).toGrp x).map_zero
    · rintro _ ⟨x, rfl⟩
      change characterLog k G (rational k G x) χ = 0
      rw [characterLog_rational]
      rfl
  have hF (a : Q) (x : AdelicGroupPoints k G) : F (a * x) = F x := by
    have ha : F (a : AdelicGroupPoints k G) = 0 := hQ a.property
    change characterLog k G ((a : AdelicGroupPoints k G) * x) χ = _
    rw [characterLog_mul]
    change F a + F x = F x
    rw [ha, zero_add]
  let q := LeftCosetSpace.lift Q F hF
  have hq : Continuous q := LeftCosetSpace.continuous_lift Q F hF (continuous_characterLog_eval k G χ)
  obtain ⟨A, j, hj, hjχ⟩ := centralSplitTorusCharacter k G hG χ hn
  obtain ⟨J, hJ, ⟨e⟩⟩ := hj.1.1
  let := Fintype.ofFinite J
  let m := characterExponents k J A e (characterRestrict j χ)
  have hm : m ≠ 0 := by
    intro hm
    apply hjχ
    apply (characterCoordinates k A J e).injective
    simpa only [map_zero, characterCoordinates_apply] using hm
  obtain ⟨v, hv⟩ : ∃ v, m v ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  let c : ℝ := (Module.finrank ℚ k : ℝ) * (m v : ℝ)
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast Module.finrank_pos.ne')
    (by exact_mod_cast hv)
  have hs : Function.Surjective q := by
    intro y
    let t : J → ℝ := Pi.single v (y / c)
    let a := full k J A e (fun w => expUnit (t w))
    refine ⟨LeftCosetSpace.mk Q (AdelicGroupPoints.map k A.toGrp G j a), ?_⟩
    change characterLog k G (AdelicGroupPoints.map k A.toGrp G j a) χ = y
    rw [characterLog_map]
    change characterLog k A.toGrp a (characterRestrict j χ) = y
    rw [characterLog_full_eq_sum]
    simp only [log_expUnit, t, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    change (Module.finrank ℚ k : ℝ) * ((m v : ℝ) * (y / c)) = y
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ hc
  let : CompactSpace (LeftCosetSpace Q) := hcompact
  have h := isCompact_range hq
  rw [Set.range_eq_univ.mpr hs] at h
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) (isCompact_univ_iff.mp h)

/-- The scalar restriction hypotheses identify the norm-one quotient with the compact
positive quotient and give right invariance of norm-one Haar. -/
theorem similitudeTraceNormalization_of_scalarRestriction
    (i : (T).toGrp ⟶ G) (hi : Function.Injective (characterRestrict i))
    (hfi : (characterRestrict i).range.FiniteIndex) (hc : IsCentral i)
    (hcompact : CompactSpace (PositiveRationalQuotient k G T i)) :
    SimilitudeTraceNormalization k G i := by
  let := hfi
  let := hcompact
  have hN : CompactSpace (NormOneRationalQuotient k G) :=
    (positiveQuotientHomeomorph k G T i hi PUnit (splitTorus.gmIso _) hc).symm.compactSpace
  exact ⟨hi, hfi, hc, compactDiscreteQuotientHaarRightInvariant
    (normOneSubgroup k G) (rationalNormOneSubgroup k G)
    (isDiscrete_rationalNormOneSubgroup k G) hN, hcompact⟩

end CompactQuotient

section Similitude

variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator

private theorem baseScalarCentral : IsCentral iG :=
  Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus_isCentral _ _

set_option maxRecDepth 1500 in
private theorem restrictedScalarCentral : IsCentral iH := by
  apply ArtinianCentrality.isCentral_of_universal_commute
  let X := (T).toGrp.X ⊗ (H).X
  have hX : IsAffine X.left := by
    change IsAffine (Limits.pullback (T).toGrp.X.hom (H).X.hom)
    infer_instance
  obtain ⟨A', ⟨e⟩⟩ := (essImage_algSpec (R := CommRingCat.of k)).mpr hX
  apply (cancel_epi e.hom).mp
  let A := A'.unop
  let S : GroupScheme (Spec (CommRingCat.of k)) := (T).toGrp
  let x : S.affinePoints A := e.hom ≫ fst (T).toGrp.X (H).X
  let y : (H).affinePoints A := e.hom ≫ snd (T).toGrp.X (H).X
  have hxy : Commute (S.affinePointsTarget iH A x) y := by
    apply Corepresented.commute_of_mulEquiv (AffineWeil.unitGroundPointsEquiv k L G A)
    change Commute (AffineWeil.unitGroundPointsEquiv k L G A
      ((G).affinePointsTarget j A (S.affinePointsTarget iG A x))) _
    rw [AffineWeil.unitGroundPointsEquiv_unit]
    let b : A →ₐ[k] TensorProduct k L A := Algebra.TensorProduct.includeRight
    let u : S.affinePoints (CommAlgCat.of k (TensorProduct k L A)) :=
      S.affinePointMap (CommAlgCat.ofHom b) x
    change Commute ((G).affinePointMap (CommAlgCat.ofHom b)
      (S.affinePointsTarget iG A x)) _
    have h := DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality S iG
      (CommAlgCat.ofHom b)) x
    change (G).affinePointMap (CommAlgCat.ofHom b) (S.affinePointsTarget iG A x) =
      S.affinePointsTarget iG _ u at h
    rw [h]
    exact commute_of_mem_center (baseScalarCentral D _ u) _
  simpa only [GroupScheme.affinePointsTarget_apply, MonObj.comp_mul, ← Category.assoc, x, y]
    using hxy.eq

private theorem restrictedScalarFixed : iH ≫ (τ).asIso.hom = iH := by
  apply AffinePointComparison.hom_ext
  intro A p
  let S : GroupScheme (Spec (CommRingCat.of k)) := (T).toGrp
  let q := S.affinePointsTarget iG A p
  change (H).affinePointsTarget (AffineWeil.unitGaloisAction k L G D.generator) A
    ((G).affinePointsTarget j A q) = (G).affinePointsTarget j A q
  apply (AffineWeil.unitGroundPointsEquiv k L G A).injective
  rw [AffineWeil.unitGaloisAction_groundPoints, AffineWeil.unitGroundPointsEquiv_unit,
    TensorGaloisPoint.conjugate_extend]

private theorem baseScalarFiniteIndex : (characterRestrict iG).range.FiniteIndex := by
  have : Nontrivial B := nontrivial_of_ne _ _
    (D.basis.ne_zero ⟨0, by have := D.rank_pos; positivity⟩)
  have hc : IsCentralSplitTorus iG :=
    (Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus_isSplitComponent
      D.basis D.involution.involution D.division).isCentralSplitTorus
  exact CharacterRestrictionFiniteIndex.finiteIndex_range_characterRestrict iG hc

private theorem restrictedScalarFiniteIndex : (characterRestrict iH).range.FiniteIndex := by
  have : Nontrivial B := nontrivial_of_ne _ _
    (D.basis.ne_zero ⟨0, by have := D.rank_pos; positivity⟩)
  have hclosed : IsClosedSubgroup iH :=
    (Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus_isClosedSubgroup
      D.basis D.involution.involution).comp (AffineWeil.isClosedImmersion_unit_of_field _ _ G)
  exact CharacterRestrictionFiniteIndex.finiteIndex_range_characterRestrict iH
    ⟨⟨isSplitTorus_gm, hclosed⟩, restrictedScalarCentral D⟩

private theorem baseConnectedReductive : IsConnectedReductive G := by
  let a := (IsTotallyReal.complexEmbedding_isReal
    (IsAlgClosed.lift : k →ₐ[ℚ] ℂ).toRingHom).embedding
  exact connectedReductive_similitude_of_signature D.basis D.involution a (D.definite a)

/-- The compact positive base quotient supplies the trace normalization. -/
theorem similitudeBaseTraceNormalization : SimilitudeTraceNormalization k G iG :=
  similitudeTraceNormalization_of_scalarRestriction k G iG
    (scalarRestriction_injective_of_compactPositiveQuotient k G iG (baseConnectedReductive D)
      D.compactBase)
    (baseScalarFiniteIndex D) (baseScalarCentral D) D.compactBase

/-- The compact positive restricted quotient supplies the trace normalization. -/
theorem similitudeRestrictedTraceNormalization : SimilitudeTraceNormalization k H iH :=
  similitudeTraceNormalization_of_scalarRestriction k H iH
    (scalarRestriction_injective_of_compactPositiveQuotient k H iH
      (connectedReductive_unitWeil (L := L) G (baseConnectedReductive D)) D.compactExtension)
    (restrictedScalarFiniteIndex D) (restrictedScalarCentral D) D.compactExtension

/-- The finite-order coefficient twist induces a measure-preserving inverse map
on the actual positive scalar quotient. -/
theorem similitudeTwistNormalization_of_traceNormalization
    (d : SimilitudeTraceNormalization k H iH) : SimilitudeTwistNormalization k H iH τ := by
  let := d.finiteIndex
  let := d.rightInvariant
  have ho : IsOfFinOrder τ := isOfFinOrder_unitGaloisAut k L G D.generator
  have hf := restrictedScalarFixed D
  obtain ⟨hp, hm, _⟩ := positiveQuotientTwistedTraceComparison k H T iH
    d.injective PUnit (splitTorus.gmIso _) d.central τ ho hf
  exact ⟨ho, hf, hp, hm⟩

/-- The two trace normalizations, the twist, and the diagonal measure comparison. -/
theorem similitudeTraceNormalizations : SimilitudeTraceNormalizations D := by
  let d := similitudeBaseTraceNormalization D
  let d' := similitudeRestrictedTraceNormalization D
  exact ⟨d, d', similitudeTwistNormalization_of_traceNormalization D d',
    similitudeDiagonalHaarComparison D d d'⟩

end Similitude

end Langlands.BaseChange.Unitary
