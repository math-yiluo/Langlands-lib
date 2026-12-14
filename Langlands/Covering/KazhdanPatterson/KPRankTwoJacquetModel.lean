import Langlands.Covering.KazhdanPatterson.KPRankTwoJacquetValues
import Langlands.Covering.KazhdanPatterson.KPTorusModel
import Langlands.Covering.KazhdanPatterson.KPRankTwoParameterExistence
import Langlands.Covering.KazhdanPatterson.KPUnramifiedSphericalLine
import Langlands.Covering.KazhdanPatterson.KPRankTwoSpecialTransferStatement

/-! # Recognition of the genuine Jacquet module by central traces -/

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
  (P : KPPrincipalSeriesCharacter σ D ε)
  (L : KPGenuineSmoothRep.{0,0} σ D.topology ε)

/-- The normalized Jacquet module for the diagonal Levi has the specified inducing model. -/
def IsRankTwoJacquetModel : Prop :=
  IsKPTorusModel D ((kpNormalizedJacquet σ D hn ε (singletons 2)).obj L) P

private theorem trace_scalar {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (u : Module.End ℂ V) (a : ℂˣ) (hu : ∀ v, u v = (a : ℂ) • v) :
    LinearMap.trace ℂ V u = (a : ℂ) * Module.finrank ℂ V := by
  have he : u = (a : ℂ) • (1 : Module.End ℂ V) := LinearMap.ext hu
  rw [he, map_smul, LinearMap.trace_one, smul_eq_mul]

include hn hskew hrad in
private theorem model_of_surjection (τ : KPGenuineLeviSmoothRep.{0,0} σ D.topology ε (singletons 2))
    (hv : HasRankTwoTorusValues H hσ hA P τ)
    (Q : KPPrincipalSeriesCharacter σ D ε)
    (q : letI := D.topology; τ.obj.representation.IntertwiningMap Q.torusRepresentation.obj.representation)
    (hq : letI := D.topology; Function.Surjective q) : IsKPTorusModel D τ P := by
  let := D.topology
  obtain ⟨hf, ht⟩ := hv
  have := P.finiteDimensional_torusRepresentation hn
  have := Q.finiteDimensional_torusRepresentation hn
  have hi : P.torusRepresentation.obj.representation.IsIrreducible := P.isIrreducible_torusRepresentation hn
  have := CuspidalSupport.nontrivial_of_isIrreducible P.torusRepresentation.obj.representation
  have hd : Module.finrank ℂ τ.obj.obj = Module.finrank ℂ P.torusRepresentation.obj.obj := by
    have h := ht 1
    simp only [map_one, Subgroup.coe_one, LinearMap.trace_one] at h
    exact_mod_cast h
  have hd' := hd.trans ((P.rankTwo_torus_finrank H hσ hskew hrad hn).trans
    (Q.rankTwo_torus_finrank H hσ hskew hrad hn).symm)
  have hj : Function.Injective q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd' (f := q.toLinearMap)).mpr hq
  have he (z : Subgroup.center (leviPreimage (singletons 2) σ)) (v : τ.obj) :
      τ.obj.representation z.val v = (Q.centralCharacter z : ℂ) • v := by
    apply hj
    rw [q.isIntertwining, Q.torusRepresentation_apply_center, map_smul]
  have hc : Q.centralCharacter = P.centralCharacter := by
    apply MonoidHom.ext
    intro z
    obtain ⟨⟨a, d⟩, rfl⟩ := rankTwoTorusCentralLift_surjective H hσ hA hskew hrad z
    let s := kpTorusPowerSection σ H 0 n hA hσ d
    have ht' := ht d
    dsimp only at ht'
    rw [trace_scalar _ _ (he s), trace_scalar _ _ (P.torusRepresentation_apply_center s), hd] at ht'
    have hp : (Module.finrank ℂ P.torusRepresentation.obj.obj : ℂ) ≠ 0 := by
      exact_mod_cast (Module.finrank_pos (R := ℂ) (M := P.torusRepresentation.obj.obj)).ne'
    have hs : Q.centralCharacter s = P.centralCharacter s := Units.ext (mul_right_cancel₀ hp ht')
    let c : Subgroup.center (leviPreimage (singletons 2) σ) :=
      ⟨_, leviPreimageCoefficientInclusion_mem_center (singletons 2) σ a⟩
    change Q.centralCharacter (c * s) = P.centralCharacter (c * s)
    rw [map_mul, map_mul, hs, show Q.centralCharacter c = ε.val a from Q.coefficient a,
      show P.centralCharacter c = ε.val a from P.coefficient a]
  obtain ⟨e⟩ := Q.nonempty_torusRepresentation_equiv hn P hc
  exact ⟨(q.ofBijective ⟨hj, hq⟩).trans e⟩

include hskew hrad in
/-- The value at one fixes the dimension. Every irreducible quotient has this same
dimension, and the remaining central values determine its inducing model. -/
theorem isRankTwoJacquetModel_of_values (hi : letI := D.topology; L.obj.IsIrreducible)
    (hv : HasRankTwoTorusValues H hσ hA P ((kpNormalizedJacquet σ D hn ε (singletons 2)).obj L)) :
    IsRankTwoJacquetModel hn P L := by
  let := D.topology
  let J := (kpNormalizedJacquet σ D hn ε (singletons 2)).obj L
  have hj : Nontrivial J.obj := by
    have hiP : P.torusRepresentation.obj.representation.IsIrreducible := P.isIrreducible_torusRepresentation hn
    have := CuspidalSupport.nontrivial_of_isIrreducible P.torusRepresentation.obj.representation
    have := P.finiteDimensional_torusRepresentation hn
    have := hv.1
    have h := hv.2 1
    simp only [map_one, Subgroup.coe_one, LinearMap.trace_one] at h
    have hd : Module.finrank ℂ J.obj.obj = Module.finrank ℂ P.torusRepresentation.obj.obj := by exact_mod_cast h
    apply (Module.finrank_pos_iff (R := ℂ)).mp
    rw [hd]
    exact Module.finrank_pos
  obtain ⟨τ, hτ, q, hq⟩ := exists_kpGenuineInducingQuotient σ D hn (singletons 2) L hi hj
  obtain ⟨Q, ⟨e⟩⟩ := exists_kpTorusModel σ D hn τ hτ
  exact model_of_surjection hn H hσ hA hskew hrad P J hv Q
    (e.toIntertwiningMap.comp (SmoothRep.hom q)) (e.surjective.comp hq)

/-- First adjunction embeds the representation in the specified principal series. -/
theorem IsRankTwoJacquetModel.embedding (hi : letI := D.topology; L.obj.IsIrreducible)
    (h : IsRankTwoJacquetModel hn P L) :
    letI := D.topology
    SmoothRep.IsSubrepresentation L.obj (P.principalSeries hn).obj := by
  let := D.topology
  obtain ⟨e⟩ := h
  exact IsKPGenuineInducingQuotient.embedding σ D hn (singletons 2) L hi (τ := P.torusRepresentation)
    ⟨P.isIrreducible_torusRepresentation hn, SmoothRep.ofHom e.toIntertwiningMap, e.surjective⟩

open GeneralLinear (scalar)
open Classification (HasScalarCharacter)
open NormalizedTwoCocycle.Extension (inl)
open MeasureTheory KTheory

set_option maxHeartbeats 1500000 in
/-- The preimage of the ordinary special constituent under discrete correspondence
embeds in the genuine principal series and hence realizes its irreducible socle. -/
theorem rankTwoSpecialTransfer_of_metaplectic (hmet : KPMetaplecticCorrespondenceStatement) :
    KPRankTwoSpecialTransferStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH hc ψ hψ K G D ε P η χ _ _ h₀ h₁ Q S L X Z hS hX
  let := D.topology
  let := D.isTopologicalGroup
  let C := G.Extension ⧸ Subgroup.center G.Extension
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  have hG := rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ
  have ha (a : rootsOfUnity n F) : P.rankTwoAmbientCharacter ⟨inl G a, G.inl_mem_center a⟩ = ε.val a :=
    P.coefficient a
  obtain ⟨i, hi, _⟩ := hX.1.1.2
  have hsc : HasScalarCharacter X.representation scalar (χ 0 * χ 1) :=
    (rankTwoLinearPrincipal_scalar χ).of_injective i hi
  obtain ⟨M, ⟨hm, _, _⟩, hl, _⟩ :=
    (hmet F n hζ hn hA H hH 2 (by decide) 0 hc ψ hψ D ε (χ 0 * χ 1) P.rankTwoAmbientCharacter ha
      (P.rankTwoAmbientCharacter_power H hG hA)).1 _ X.representation ⟨hX.1.1.1, hX.2, hsc⟩
  have hadj : χ 0 = χ 1 * kpAbsoluteValueCharacter F := by
    have h {A : Type} [CommGroup A] (a b : A) : a * b = a / b * b ^ 2 := by
      rw [sq, ← mul_assoc, div_mul_cancel]
    rw [h₀, h₁, ← rankTwoHalfNorm_sq]
    exact h η (rankTwoHalfNorm F)
  have hv := rankTwo_jacquet_values hζ hn hA H hH hc ψ hψ D ε P M X hadj hX.1.1 hl
  have hj := isRankTwoJacquetModel_of_values hn H hG hA (hilbertNormResiduePairing_skew hζ hH)
    (hilbertNormResiduePairing_radical hζ hH) P M hm hv
  obtain ⟨f, hf⟩ := hj.embedding hn P M hm
  obtain ⟨e⟩ := hS.2.1.nonempty_equiv_of_subrepresentation hm (SmoothRep.hom f) hf
  exact hl.of_equiv_left e

/-- Combining the exceptional and nonexceptional cases gives the principal series input. -/
theorem rankTwoPrincipalSeries_of_metaplectic (hmet : KPMetaplecticCorrespondenceStatement)
    (support : KPGoodRegularSupportStatement) (hInd : KPCoverInducedCharacterFormulaStatement.{0,0})
    (hlocal : KPCharacterLocalIntegrabilityStatement) : KPRankTwoPrincipalSeriesStatement :=
  rankTwoPrincipalSeries_of_exceptionalTransfer hmet support hInd hlocal
    (rankTwoExceptionalTransfer_of_specialTransfer hmet hInd (rankTwoSpecialTransfer_of_metaplectic hmet))

end Langlands.KazhdanPatterson
