import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponents
import Langlands.Shimura.Unitary.HarrisSimilitudeAdelicComparison
import Langlands.Shimura.Unitary.GaloisCocharacters
import Langlands.Shimura.Unitary.ComplexGroupSchemeSplitting
import Langlands.Shimura.Unitary.SimilitudeUnitsEmbedding
import Langlands.TraceFormula.DivisionAlgebraCompactQuotient
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicCentralPositiveHeightProof
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Reductive.FiniteProducts
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Adelic compactness for the complex Harris CM level -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField _root_.Algebra Set Topology
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Langlands.Shimura

namespace AlgebraInvolution.SchemeModel

variable {A : Type} [Ring A] [Algebra ℚ A] {m : ℕ}
  (b : Module.Basis (Fin m) ℚ A) (σ : AlgebraInvolution ℚ A)

private theorem toAlgebraUnits_points (T : Over (Spec (CommRingCat.of ℚ)))
    (x : T ⟶ (groupScheme b σ).X) :
    FiniteAlgebraUnits.pointsEquiv b T (x ≫ (toAlgebraUnits b σ).hom.hom) =
      (pointsEquiv b σ T x).val.1 :=
  Corepresented.groupSchemeMap_points _ _ _ x

/-- For a division algebra, every morphism from a split torus to the similitude group scheme is
central. -/
theorem isCentral_splitTorus_divisionSimilitudes [Nontrivial A]
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    {I : Type} [Fintype I] [DecidableEq I]
    (i : splitTorus (Spec (CommRingCat.of ℚ)) I ⟶ groupScheme b σ) : IsCentral i := by
  let : DivisionRing A := DivisionRing.ofIsUnitOrEqZero fun a => by
    by_cases h : a = 0
    · exact Or.inr h
    · exact Or.inl (hdiv a h)
  let f := toAlgebraUnits b σ
  have h := TraceFormula.isCentral_splitTorus_divisionAlgebraUnits (i ≫ f)
  intro T x T' a y
  let z := (a ≫ x) ≫ i.hom.hom
  change Commute z y
  have hs : Commute (z ≫ f.hom.hom) (y ≫ f.hom.hom) := by
    simpa only [z, Grp.comp_hom_hom, Category.assoc] using
      h T x T' a (y ≫ f.hom.hom)
  apply Corepresented.commute_of_mulEquiv (pointsEquiv b σ T')
  apply Subtype.ext
  apply Prod.ext
  · have hs' := hs.map (FiniteAlgebraUnits.pointsEquiv b T')
    change Commute (FiniteAlgebraUnits.pointsEquiv b T' (z ≫ f.hom.hom))
      (FiniteAlgebraUnits.pointsEquiv b T' (y ≫ f.hom.hom)) at hs'
    rw [toAlgebraUnits_points, toAlgebraUnits_points] at hs'
    exact hs'.eq
  · exact mul_comm _ _

end AlgebraInvolution.SchemeModel

namespace CentralSimpleUnitaryData

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

include C in
private theorem rationalSimilitudes_connectedReductive_of_tower [IsScalarTower E F A] :
    IsConnectedReductive D.rationalGroupScheme := by
  have hGL := isConnectedReductive_pi_of_isAlgClosed
    (fun _ : E →+* ℝ => GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ))
    (fun _ => isConnectedReductive_generalLinear ℂ (Fin n))
  have hGm : IsConnectedReductive (Gm (Spec (CommRingCat.of ℂ))).toGrp :=
    isSplitTorus_gm.isConnectedReductive
  have hs : IsConnectedReductive D.complexSplitGroupScheme :=
    DirectProduct.isConnectedReductive_tensor hGL hGm
  exact IsConnectedReductive.of_fieldExtension (K := ℂ)
    (IsConnectedReductive.of_iso (D.complexDirectGroupSchemeIso.symm ≪≫ D.complexGroupSchemeIso C) hs)

include C in
/-- The actual rational Harris group is connected reductive, by descent of its complex product
of general linear groups and a multiplicative group. -/
theorem rationalSimilitudes_connectedReductive : IsConnectedReductive D.rationalGroupScheme := by
  let : Algebra.IsCentral F A := D.central
  let : IsSimpleRing A := D.simple
  have hdegree : Module.finrank ℚ F = Module.finrank ℚ E * 2 := by
    rw [← Module.finrank_mul_finrank ℚ E F, IsQuadraticExtension.finrank_eq_two E F]
  have hlift (x : E) : ∃ y : F, algebraMap F A y = algebraMap E A x := by
    apply (Algebra.mem_bot (R := F)).mp
    apply Algebra.IsCentral.out
    exact Subalgebra.mem_center_iff.mpr (fun a => (Algebra.commutes x a).symm)
  choose f hf using hlift
  let e : E →+* F :=
    { toFun := f
      map_one' := (algebraMap F A).injective (by simp only [hf, map_one])
      map_mul' := fun x y => (algebraMap F A).injective (by simp only [map_mul, hf])
      map_zero' := (algebraMap F A).injective (by simp only [hf, map_zero])
      map_add' := fun x y => (algebraMap F A).injective (by simp only [map_add, hf]) }
  let involution := D.involution
  have onCenter := D.onCenter
  have rank_gt_one := D.rank_gt_one
  have central := D.central
  have simple := D.simple
  have finite := D.finite
  have dimension := D.dimension
  have chart_rank := C.rank_gt_one
  let distinguished := C.distinguished
  let equiv := C.equiv
  have compatible := C.compatible
  have center := C.center
  let : Algebra E F := e.toAlgebra
  let : IsScalarTower E F A := IsScalarTower.of_algebraMap_eq (fun x => (hf x).symm)
  let : IsQuadraticExtension E F :=
    { finrank_eq_two' := Nat.eq_of_mul_eq_mul_left
        (show 0 < Module.finrank ℚ E from Module.finrank_pos)
        ((Module.finrank_mul_finrank ℚ E F).trans hdegree) }
  let D' : CentralSimpleUnitaryData E F A n :=
    { involution := involution, onCenter := onCenter, rank_gt_one := rank_gt_one,
      central := central, simple := simple, finite := finite, dimension := dimension }
  let C' : HarrisSignatureCharts D'.toSecondKindInvolution n Φ :=
    { rank_gt_one := chart_rank, distinguished := distinguished, equiv := equiv,
      compatible := compatible, center := center }
  exact D'.rationalSimilitudes_connectedReductive_of_tower C'

/-- Springer's compact cover applies to the actual rational Harris group for a division algebra. -/
theorem hasCompactNormOneRationalCover (hG : IsConnectedReductive D.rationalGroupScheme)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    HasCompactNormOneRationalCover D.rationalGroupScheme := by
  let G := D.rationalGroupScheme
  let : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by
    rw [D.dimension]
    exact pow_pos (Nat.zero_lt_of_lt D.rank_gt_one) _)
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨T, i, hi⟩ := exists_maximalSplitTorus G
  obtain ⟨I, hI, ⟨e⟩⟩ := hi.isSplitSubtorus.1
  let : Fintype I := Fintype.ofFinite I
  have hc : IsCentral (e.inv ≫ i) :=
    AlgebraInvolution.SchemeModel.isCentral_splitTorus_divisionSimilitudes
      D.rationalBasis D.rationalInvolution hdiv (e.inv ≫ i)
  have hc' : IsCentral i := by simpa using hc.comp e.hom
  exact AdelicSiegelFactors.centralSplitCompactQuotient ℚ G hG T i hi hc'

end CentralSimpleUnitaryData

namespace PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A] (U : SmallCMLevel D)

local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "K∞" => harrisKInfinity n (E →+* ℝ) C.distinguished
local notation "Kf" => CompactOpenLevel.subgroup (CompactOpenLevel.inverseOpposite U.obj)

/-- The complex level is a continuous image of a compact set of norm-one adelic representatives. -/
theorem compactSpace_cmHarrisComplexPoints (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    CompactSpace (cmHarrisComplexPoints D C U) := by
  let : IsScalarTower ℚ F A := isScalarTower_rat F A
  let G := D.rationalGroupScheme
  have hG := D.rationalSimilitudes_connectedReductive C
  let : Smooth G.X.hom := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let e := D.harrisAdelicHomeomorph C
  let p (x : AdelicGroupPoints ℚ G) : cmHarrisComplexPoints D C U :=
    cmHarrisComplexProjection D C U (QuotientGroup.mk (e x).1, (e x).2)
  have hp : Continuous p := (continuous_cmHarrisComplexProjection D C U).comp
    ((QuotientGroup.continuous_mk.comp (continuous_fst.comp e.continuous)).prodMk
      (continuous_snd.comp e.continuous))
  let T := RestrictionSplitCentre.canonicalTorus ℚ G
  let i := RestrictionSplitCentre.canonicalComponent ℚ G
  have hi := RestrictionSplitCentre.isSplitComponent_canonicalComponent ℚ G
  let Z := PositiveRealTorus.positivePointMap ℚ G T i
  have hZ (a : PositiveRealTorus.intrinsicSubgroup ℚ T) (x : AdelicGroupPoints ℚ G) :
      p (Z a * x) = p x := by
    have hc (y : AdelicGroupPoints ℚ G) : Commute (Z a) y :=
      PositiveRealTorus.positivePointMap_commute ℚ G T i hi.1.2 a y
    have hk : (e (Z a)).1 ∈ K∞ := by
      rw [harrisKInfinity, ConjugationHom.stabilizer_eq_centralizer, Subgroup.mem_centralizer_iff]
      intro k _
      have h := congrArg (fun y : AdelicGroupPoints ℚ G => (e y).1) (hc (e.symm (k, 1))).eq
      simpa only [map_mul, Prod.fst_mul, ContinuousMulEquiv.apply_symm_apply] using h.symm
    have hf : (e (Z a)).2 = 1 := by
      change (D.harrisAdelicHomeomorph C (Z a)).2 = 1
      rw [D.harrisAdelicHomeomorph_snd]
      rw [RepresentationGrowth.finite_positivePointMap ℚ T i hi.1.1.1 a, map_one]
    rw [(hc x).eq]
    change cmHarrisComplexProjection D C U (QuotientGroup.mk (e (x * Z a)).1,
      (e (x * Z a)).2) = p x
    rw [map_mul, Prod.fst_mul, Prod.snd_mul, hf, mul_one, QuotientGroup.mk_mul_of_mem _ hk]
    rfl
  have hPrincipal (q : RationalGroupPoints ℚ G) (x : AdelicGroupPoints ℚ G) :
      p (rational ℚ G q * x) = p x := by
    obtain ⟨c, rfl⟩ := D.harrisRationalPointEquiv.surjective q
    symm
    apply (LevelSpace.mk_eq_mk (X := C.Domain) («ι» := D.rationalInvolution.finiteAdelicDiagonal) Kf _ _).mpr
    have he : e (rational ℚ G (D.harrisRationalPointEquiv c) * x) =
        (C.rationalMap c, D.rationalInvolution.finiteAdelicDiagonal c) * e x := by
      rw [map_mul]
      exact congrArg (· * e x) (D.harrisAdelicHomeomorph_rational C c)
    refine ⟨c, 1, (Kf).one_mem, ?_, ?_⟩
    · change QuotientGroup.mk (e (rational ℚ G (D.harrisRationalPointEquiv c) * x)).1 = _
      rw [he]
      rfl
    · change (e (rational ℚ G (D.harrisRationalPointEquiv c) * x)).2 = _
      rw [he, Prod.snd_mul, mul_one]
  obtain ⟨Ω, hΩ, hcover⟩ := D.hasCompactNormOneRationalCover hG hdiv
  let p₁ : normOneSubgroup ℚ G → cmHarrisComplexPoints D C U := fun x => p x.val
  have he : p₁ '' Ω = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨⟨x, g⟩, rfl⟩ := Quotient.exists_rep y
    induction x using QuotientGroup.induction_on with
    | H t =>
      let x := e.symm (t, g)
      have hx : p x = cmHarrisComplexProjection D C U (QuotientGroup.mk t, g) := by
        change cmHarrisComplexProjection D C U (QuotientGroup.mk (e (e.symm (t, g))).1,
          (e (e.symm (t, g))).2) = _
        rw [ContinuousMulEquiv.apply_symm_apply]
      obtain ⟨⟨a, z⟩, hz⟩ := (RestrictionSplitCentre.intrinsicNormOneDecomposition ℚ G hG).surjective x
      change Z a * z.val = x at hz
      obtain ⟨q, hq⟩ := hcover z
      refine ⟨rationalNormOne ℚ G q * z, hq, ?_⟩
      change p (rational ℚ G q * z.val) = _
      rw [hPrincipal]
      refine Eq.trans ?_ hx
      rw [← hz, hZ]
  exact isCompact_univ_iff.mp (he ▸ hΩ.image (hp.comp continuous_subtype_val))

end PEL.HarrisTaylorCMWeilLevel
end Langlands.Shimura
