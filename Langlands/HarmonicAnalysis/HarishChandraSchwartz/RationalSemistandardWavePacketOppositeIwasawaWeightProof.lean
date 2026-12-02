import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityInputs
import Langlands.BruhatTits.SpecialCompact.SemistandardParabolicSplitting
import Langlands.Representation.Jacquet.StandardDynamicConstantTerm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOppositeModulusLevelDataProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalUnipotentWeightIntegrabilityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiGlobalUpperBoundProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardLeviConstantTerm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CompactHeightEnvelope
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSquareIntegrableDecay

/-! # Height comparison and an integrable majorant on an opposite radical -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

universe u

open AlgebraicGeometry CategoryTheory MeasureTheory Matrix
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact
open Langlands.GroupScheme.MatrixRepresentation Langlands.Haar
open Langlands.Aubert.General.RepresentedParabolic (subgroupCongrContinuous)
open Langlands.Aubert.General.RationalPointFamily (oppositeUnipotent)
open Langlands.Plancherel (semidirect_compact_split_iff)

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

section CompactAverage

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {P K : Subgroup H} [LocallyCompactSpace P] [CompactSpace K]
  {hPK : IsIwasawaPair P K} {δ : P →* ℝ≥0ˣ}

/-- The probability mean of the squared minimal weight on each translate of `K` is one.
Consequently the weight takes values on both sides of one, including equality. -/
private theorem exists_iwasawaWeight_le_one_and_one_le
    (hH : ∀ g : H, Measure.modularCharacter g = 1) (hP : IsClosed (P : Set H))
    (hK : IsOpen (K : Set H)) (hδ : ∀ p : P, (δ p : ℝ≥0) = Measure.modularCharacter p)
    (g : H) :
    (∃ k : K, iwasawaWeight hPK δ ((k : H) * g) ≤ 1) ∧
      (∃ k : K, 1 ≤ iwasawaWeight hPK δ ((k : H) * g)) := by
  have hδK := modular_eq_one_of_mem hP hK hδ
  let w := iwasawaWeight hPK δ
  have hw : Continuous w := continuous_iwasawaWeight hδK hK
  let f : K → ℝ := fun k => w ((k : H) * g) ^ 2
  have hf : Continuous f := (hw.comp (continuous_subtype_val.mul continuous_const)).pow 2
  have hfi : Integrable f (normalizedHaar K) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcov (p : P) (x : H) :
      (↑(w ((p : H) * x) ^ 2) : ℂ) = (↑(↑(Measure.modularCharacter p) : ℝ) : ℂ) *
        (↑(w x ^ 2) : ℂ) := by
    change (↑(iwasawaWeight hPK δ ((p : H) * x) ^ 2) : ℂ) = _
    rw [iwasawaWeight_mul_left hδK, mul_pow, Real.coe_sqrt,
      Real.sq_sqrt (NNReal.coe_nonneg _), hδ p, Complex.ofReal_mul]
  have hmean := compactAverage_mul_right hH hP hK hPK
    (fun x => (↑(w x ^ 2) : ℂ)) (Complex.continuous_ofReal.comp (hw.pow 2)) hcov g
  have hmean' : ∫ k, f k ∂normalizedHaar K = 1 := by
    have hconst (k : K) : w (k : H) ^ 2 = 1 := by
      simp [w, iwasawaWeight_of_mem hδK k.2]
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    change compactAverage K (fun x => ↑(w (x * g) ^ 2)) = _
    rw [hmean]
    simp [compactAverage, hconst]
  obtain ⟨kMin, -, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  obtain ⟨kMax, -, hMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have hlo := integral_mono (integrable_const (f kMin)) hfi (fun k => hMin (Set.mem_univ k))
  have hhi := integral_mono hfi (integrable_const (f kMax)) (fun k => hMax (Set.mem_univ k))
  simp only [hmean', integral_const, probReal_univ, one_smul] at hlo hhi
  refine ⟨⟨kMin, ?_⟩, ⟨kMax, ?_⟩⟩
  · apply (sq_le_sq₀ (iwasawaWeight_nonneg _) zero_le_one).mp
    simpa only [one_pow] using hlo
  · apply (sq_le_sq₀ zero_le_one (iwasawaWeight_nonneg _)).mp
    simpa only [one_pow] using hhi

end CompactAverage

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- On a subgroup acting on a nonzero vector by scalars, the inverse absolute value of the
scalar is bounded by a power of the matrix norm of a closed representation. -/
private theorem exists_neg_log_eigenvalue_le
    {N : ℕ} [Nonempty (Fin N)] (ρ₀ : MatrixRepresentation G (Fin N)) (hρ₀ : IsClosedSubgroup ρ₀)
    {n : Type} [Fintype n] [DecidableEq n] (ρ : MatrixRepresentation G n)
    {v : n → F} (hv : v ≠ 0) {c : rationalPoints G → F} {P : Subgroup (rationalPoints G)}
    (hev : IsEigenvectorOn ρ v P c) :
    ∃ (d : ℕ) (M : ℝ), 0 < M ∧ ∀ p ∈ P,
      -Real.log (LocalField.residueNormalizedAbsoluteValue F (c p)) ≤
        Real.log M + (d : ℝ) * rationalHeight (F := F) ρ₀ p := by
  have : Nonempty n := by
    rcases isEmpty_or_nonempty n with h | h
    · exact (hv (Subsingleton.elim _ _)).elim
    · exact h
  obtain ⟨d, M, hM, hMle⟩ := Plancherel.rationalMatrixNormComparison F G _ _ ρ₀ hρ₀ ρ
  let := (LocalField.residueNormalizedAbsoluteValue F).toNormedField
  have : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (LocalField.residueNormalizedAbsoluteValue_add_le_max F)
  refine ⟨d, M, hM, fun p hp => ?_⟩
  set a := ‖c p‖ with ha_def
  change -Real.log a ≤ _
  have hProd := eigenvalue_mul_inv hv hev hp
  have ha : 0 < a := norm_pos_iff.2 (left_ne_zero_of_mul_eq_one hProd)
  have hcinv : c p⁻¹ = (c p)⁻¹ := eq_inv_of_mul_eq_one_right hProd
  have hEigenNorm : a⁻¹ ≤ rationalMatrixNorm F ρ p := by
    have hbound := norm_mulVec_le (ρ.rationalMatrix p⁻¹ : Matrix n n F) v
    rw [hev _ (P.inv_mem hp), hcinv, norm_smul, norm_inv] at hbound
    have hEntry := le_of_mul_le_mul_right hbound (norm_pos_iff.2 hv)
    change a⁻¹ ≤ glNorm (ρ.rationalMatrix p)
    rw [← glNorm_inv, ← map_inv]
    exact hEntry.trans (le_max_left _ _)
  have hplog := Real.log_le_log (inv_pos.2 ha) (hEigenNorm.trans (hMle p))
  rw [Real.log_inv, Real.log_mul hM.ne' (pow_ne_zero _ (rationalMatrixNorm_pos ρ₀ p).ne'),
    Real.log_pow] at hplog
  exact hplog

/-- The minimal modulus `δ₀` is bounded below on `P₀(F)` by a negative power of the matrix
norm: `-log δ₀(p) ≤ A + d σ(p)`. -/
private theorem exists_neg_log_rationalMinimalModulus_le (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) {ξ : cocharacterLattice S} (hξ : IsGenericCocharacter i ξ)
    {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)) (hρ : IsClosedSubgroup ρ) :
    ∃ (d : ℕ) (A : ℝ), ∀ p : standardParabolicPoints i ξ ∅,
      -Real.log (((rationalMinimalModulus i ξ p : ℝ≥0ˣ) : ℝ≥0) : ℝ) ≤
        A + (d : ℝ) * rationalHeight (F := F) ρ (p : rationalPoints G) := by
  let χ := CommGroupScheme.groupHom ξ ≫ i
  let P := Dynamic.Affine.parabolicScheme χ
  let U := Dynamic.Affine.unipotentScheme χ
  let iP := Dynamic.Affine.parabolicHom χ
  let iU := Dynamic.Affine.unipotentHom χ
  have hP : (Dynamic.parabolic χ).IsRepresentedBy iP :=
    Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hU : (Dynamic.unipotent χ).IsRepresentedBy iU :=
    Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have : IsAffineHom P.X.hom := (Dynamic.Affine.isClosedSubgroup_parabolicHom χ).isAffineHom
  have : IsAffine P.X.left := isAffine_of_isAffineHom P.X.hom
  have hUc := Dynamic.Affine.isClosedSubgroup_unipotentHom χ
  have : IsAffineHom U.X.hom := hUc.isAffineHom
  have : LocallyOfFiniteType U.X.hom := hUc.locallyOfFiniteType
  have : Mono iU.hom.hom := hU.1
  let cG := Lie.finiteCoordinates G
  let cU := Lie.finiteCoordinates U
  have hv := Dynamic.adjointExteriorCoordinates_ne_zero (iU := iU) cG cU (CommAlgCat.of _ F)
    (Field.toIsField F)
  have hev := Dynamic.isEigenvectorOn_adjointExteriorCoordinates hP hU cG cU
  obtain ⟨d, M, -, hM⟩ := exists_neg_log_eigenvalue_le ρ hρ _ hv hev
  have hPeq : standardParabolicPoints i ξ ∅ = (Dynamic.parabolic χ).rationalPoints := by
    change (standardParabolic i ξ ∅).carrier _ = (Dynamic.parabolic χ).carrier _
    rw [standardParabolic_empty_eq_dynamic_of_generic i ξ hG hi hξ]
  refine ⟨d, Real.log M, fun p => ?_⟩
  rw [rationalMinimalModulus_eq_abs_adjointDeterminant hG hi hξ hP hU cU]
  exact hM p (hPeq.le p.2)
section Iwasawa

variable {hG : IsConnectedReductive G} {q : SemistandardSpectralIndex i}
  {ν ξ ζ : cocharacterLattice S} {J : Set (characterLattice S)}
  {K : OpenSubgroup (rationalPoints G)}

local instance modelAffine (m : LeviModel q) : IsAffineHom m.scheme.X.hom :=
  m.reductive.isAffineHom

local instance modelFiniteType (m : LeviModel q) : LocallyOfFiniteType m.scheme.X.hom := by
  let := m.reductive.smooth
  infer_instance

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
include hG in
private theorem model_minimalParabolic_iff (hi : IsMaximalSplitTorus i)
    (hξ : IsGenericCocharacter i ξ) (m : LeviModel q) (x : rationalPoints m.scheme) :
    x ∈ standardParabolicPoints (semistandardLeviSplitTorus q m.represents) ξ ∅ ↔
      rationalPoints.map m.inclusion x ∈ standardParabolicPoints i ξ ∅ := by
  let iM := semistandardLeviSplitTorus q m.represents
  have hiM := isMaximalSplitTorus_semistandardLeviSplitTorus q m.represents m.closed hi
  have hξM : IsGenericCocharacter iM ξ := fun α hα =>
    hξ α (relativeRoots_subset_of_factor m.represents iM
      (semistandardLeviSplitTorus_comp q m.represents) hα)
  have heq : standardParabolic iM ξ ∅ = (standardParabolic i ξ ∅).comap m.inclusion := by
    rw [standardParabolic_empty_eq_dynamic_of_generic iM ξ m.reductive hiM hξM,
      standardParabolic_empty_eq_dynamic_of_generic i ξ hG hi hξ]
    simpa only [Category.assoc, iM, semistandardLeviSplitTorus_comp] using
      Dynamic.parabolic_eq_comap_of_isClosedSubgroup (CommGroupScheme.groupHom ξ ≫ iM)
        m.inclusion m.closed
  change x ∈ (standardParabolic iM ξ ∅).carrier (Over.mk (𝟙 _)) ↔ _
  rw [heq]
  rfl

include hG in
/-- The trace on the Levi of the zero cocharacter gives the ambient Iwasawa pair. -/
private theorem ambient_iwasawa_of_special (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hKv : WeakExpansion.IsSpecialVertexCompact ν hi K) :
    IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup := by
  let q₀ := SemistandardSpectralIndex.ofCocharacter (i := i) hG 0
  let s := semistandardLeviCompactTrace hi ν hG hν K hKv q₀
  have htop : q₀.levi = ⊤ := by
    change Dynamic.centralizer (CommGroupScheme.groupHom (0 : cocharacterLattice S) ≫ i) = _
    rw [groupHom_zero_comp_eq_trivialCocharacter, Dynamic.centralizer_trivialCocharacter]
  intro g
  let gM : levi q₀ := ⟨g, by
    change g ∈ q₀.levi.carrier (Over.mk (𝟙 _))
    rw [htop, SubgroupFunctor.top_carrier]
    exact Subgroup.mem_top _⟩
  let x := s.model.pointHomeomorph.symm gM
  obtain ⟨p, hp, k, hk, hx⟩ := s.iwasawa x
  refine ⟨_, (model_minimalParabolic_iff (hG := hG) hi hν s.model p).mp hp,
    _, (s.trace k).mp hk, ?_⟩
  have hxg : rationalPoints.map s.model.inclusion x = g := by
    rw [← s.model.pointHomeomorph_coe]
    exact congrArg Subtype.val (s.model.pointHomeomorph.apply_symm_apply gM)
  rw [← hxg, hx, map_mul]

omit [LocallyOfFiniteType G.X.hom] in
include hG in
private theorem standard_levi_iwasawa_of_special (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hKv : WeakExpansion.IsSpecialVertexCompact ν hi K)
    (hξ : IsGenericCocharacter i ξ) (hζ : IsStandardCocharacter i ξ J ζ)
    (hPK : IsIwasawaPair (standardParabolicPoints i ξ ∅) K.toSubgroup) :
    IsIwasawaPair ((standardParabolicPoints i ξ ∅).subgroupOf (standardLeviPoints i ξ J))
      (K.toSubgroup.subgroupOf (standardLeviPoints i ξ J)) := by
  let := hi.isSplitSubtorus.mono
  obtain ⟨_, _, _, _, _, _, hc, he⟩ := hKv
  have hspec : SpecialCompactProperties F i ν K.toSubgroup := he ▸ hc
  obtain ⟨-, hM, hU⟩ := (standardCocharacter F G hG S i hi ξ hξ J hζ.subset).2 ζ hζ
  apply isIwasawaPair_standardLevi hG hi hξ hζ.subset hPK
  apply (semidirect_compact_split_iff _ _).mp
  intro z n
  apply mul_mem_iff_of_weylRepresentatives hG hi hν hspec.2.2.1 hspec.2.2.2 ζ
  · rw [← hM]
    exact z.2
  · rw [← hU]
    exact n.2

include hG in
/-- The ambient minimal weight factors at every Levi–radical–compact decomposition. -/
private theorem iwasawaWeight_standardLevi_mul (hi : IsMaximalSplitTorus i)
    (hξ : IsGenericCocharacter i ξ) (hJ : J ⊆ simpleRelativeRoots i ξ)
    (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ξ ∅) K.toSubgroup)
    (hMK : IsIwasawaPair ((standardParabolicPoints i ξ ∅).subgroupOf (standardLeviPoints i ξ J))
      (K.toSubgroup.subgroupOf (standardLeviPoints i ξ J)))
    (z : standardLeviPoints i ξ J) (n : standardUnipotentPoints i ξ J)
    {k : rationalPoints G} (hk : k ∈ K) :
    iwasawaWeight hPK (rationalMinimalModulus i ξ) ((z : rationalPoints G) * n * k) =
      (NNReal.sqrt (standardUnipotentModulus i ξ J z : ℝ≥0) : ℝ) *
        iwasawaWeight hMK (standardLeviMinimalModulusOf i ξ J) z := by
  let d := isSemidirectDecomposition_standard hG hi hξ hJ
  let p : standardParabolicPoints i ξ J :=
    ⟨(z : rationalPoints G) * n, Subgroup.mul_mem _ (d.levi_le z.2) (d.unipotent_le n.2)⟩
  have hproj : d.projection p = z := d.projection_mul z n
  have hδ := rationalMinimalModulus_eq_one i ξ K.isOpen hK
  change iwasawaWeight hPK (rationalMinimalModulus i ξ) ((p : rationalPoints G) * k) = _
  rw [iwasawaWeight_mul_right hδ _ hk]
  have hw := (rationalLeviData hG hi hξ hJ K.isOpen hK).iwasawaWeight_mul hPK hMK hδ p 1
  change iwasawaWeight hPK (rationalMinimalModulus i ξ) (1 * (p : rationalPoints G)) =
    (NNReal.sqrt (standardUnipotentModulus i ξ J (d.projection p) : ℝ≥0) : ℝ) *
      iwasawaWeight hMK (standardLeviMinimalModulusOf i ξ J) (1 * d.projection p) at hw
  simpa only [one_mul, hproj] using hw

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem exists_standard_opposite (hi : IsMaximalSplitTorus i)
    (r : CocharacterPresentation hG q) :
    ∃ (ξ : cocharacterLattice S) (_ : IsGenericCocharacter i ξ) (J : Set (characterLattice S)),
      IsStandardCocharacter i ξ J (-r.cocharacter) ∧
      standardLevi i ξ J = q.levi ∧
      standardUnipotent i ξ J = Dynamic.unipotent (Dynamic.inverseCocharacter r.hom) ∧
      oppositeUnipotent i (-r.cocharacter) = radical q := by
  obtain ⟨ξ, hξ, hrefine⟩ := hi.isSplitSubtorus.1.exists_genericCocharacter_refining i (-r.cocharacter)
  have hface := isStandardCocharacter_simpleRootFace i ξ (xi := -r.cocharacter) fun α hα =>
    have hp := simpleRelativeRoots_subset_positive i ξ hα
    hrefine α hp.1 hp.2.le
  obtain ⟨-, hM, hU⟩ := (standardCocharacter F G hG S i hi ξ hξ _ hface.subset).2 _ hface
  have hneg : CommGroupScheme.groupHom (-r.cocharacter) ≫ i = Dynamic.inverseCocharacter r.hom :=
    groupHom_neg_comp_eq_oppositeCocharacter i r.cocharacter
  rw [hneg, Dynamic.centralizer_inverseCocharacter, r.levi_eq] at hM
  rw [hneg] at hU
  refine ⟨ξ, hξ, _, hface, hM, hU, ?_⟩
  change (Dynamic.unipotent (Dynamic.inverseCocharacter
    (CommGroupScheme.groupHom (-r.cocharacter) ≫ i))).carrier (Over.mk (𝟙 _)) =
      q.radical.carrier (Over.mk (𝟙 _))
  rw [hneg, Dynamic.inverseCocharacter_inverseCocharacter, r.radical_eq]

private theorem dynamicParabolicModulus_eq_standard (r : CocharacterPresentation hG q)
    (hU : standardUnipotent i ξ J = Dynamic.unipotent (Dynamic.inverseCocharacter r.hom))
    (z : levi q) (z' : standardLeviPoints i ξ J) (hz : (z : rationalPoints G) = z') :
    Jacquet.dynamicParabolicModulus (Dynamic.inverseCocharacter r.hom)
      ⟨(z : rationalPoints G), levi_le_oppositeDynamicLevi r z.2⟩ =
        standardUnipotentModulus i ξ J z' := by
  have hEq : BruhatTits.DynamicUnipotentContainment.unipotentPoints
      (Dynamic.inverseCocharacter r.hom) = standardUnipotentPoints i ξ J :=
    congrArg (fun U : SubgroupFunctor G => U.carrier (Over.mk (𝟙 _))) hU.symm
  exact Jacquet.closedRestrictCharacter_congr hEq
    (BruhatTits.DynamicUnipotentContainment.isClosed_unipotentPoints _)
    (isClosed_standardUnipotentPoints i ξ J) _ _ hz

end Iwasawa

section HeightComparison

variable {hG : IsConnectedReductive G} {q : SemistandardSpectralIndex i}
  {ν ξ ζ : cocharacterLattice S} {J : Set (characterLattice S)}
  {K : OpenSubgroup (rationalPoints G)}
  {N : ℕ} [Nonempty (Fin N)] {ρ : MatrixRepresentation G (Fin N)}

private theorem unitsReal_pos (a : ℝ≥0ˣ) : 0 < ((a : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero a))

include hG in
set_option maxHeartbeats 4800000 in
/-- The modulus-height comparison for the opposite radical of a standard parabolic. -/
private theorem standard_opposite_modulusHeightComparison (hi : IsMaximalSplitTorus i)
    (hξ : IsGenericCocharacter i ξ) (hζ : IsStandardCocharacter i ξ J ζ)
    (hρ : IsClosedSubgroup ρ) (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ξ ∅) K.toSubgroup)
    (hMK : IsIwasawaPair ((standardParabolicPoints i ξ ∅).subgroupOf (standardLeviPoints i ξ J))
      (K.toSubgroup.subgroupOf (standardLeviPoints i ξ J))) :
    ∃ C₀ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (u : oppositeUnipotent i ζ) (z : standardLeviPoints i ξ J)
        (n : standardUnipotentPoints i ξ J) (k : rationalPoints G), k ∈ K →
        (z : rationalPoints G) * n * k = u →
        C₁ * (1 + rationalHeight (F := F) ρ u) ≤
          C₀ - Real.log ((standardUnipotentModulus i ξ J z : ℝ≥0) : ℝ) ∧
        C₀ - Real.log ((standardUnipotentModulus i ξ J z : ℝ≥0) : ℝ) ≤
          C₂ * (1 + rationalHeight (F := F) ρ z) ∧
        C₂ * (1 + rationalHeight (F := F) ρ z) ≤ C₃ * (1 + rationalHeight (F := F) ρ u) := by
  let σ := rationalHeight (F := F) ρ
  let L := standardLeviPoints i ξ J
  let P₀L := (standardParabolicPoints i ξ ∅).subgroupOf L
  let KL := K.toSubgroup.subgroupOf L
  let δP := standardUnipotentModulus i ξ J
  let δ₀L := standardLeviMinimalModulusOf i ξ J
  let φ := iwasawaWeight hPK (rationalMinimalModulus i ξ)
  let φL := iwasawaWeight hMK δ₀L
  let Δ : L → ℝ := fun z => ((δP z : ℝ≥0) : ℝ)
  have hΔ (z : L) : 0 < Δ z := unitsReal_pos (δP z)
  have hPL : IsClosed (P₀L : Set L) :=
    (isClosed_standardParabolicPoints_empty hG hi hξ).preimage continuous_subtype_val
  have hKL : IsOpen (KL : Set L) := K.isOpen.preimage continuous_subtype_val
  let : LocallyCompactSpace L := (isClosed_standardLeviPoints i ξ J).locallyCompactSpace
  let : LocallyCompactSpace P₀L := hPL.locallyCompactSpace
  let : CompactSpace KL := compactSpace_subgroupOf_standardLevi (i := i) (ν := ξ) (J := J) hK
  let : SecondCountableTopology F := localField_secondCountableTopology F
  let : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology F G
  let : SecondCountableTopology L :=
    (show Topology.IsEmbedding ((↑) : L → rationalPoints G) from
      Topology.IsEmbedding.subtypeVal).secondCountableTopology
  let : IsAffineHom (Standard.leviScheme i ξ J).X.hom := leviScheme_isAffineHom i ξ J
  let : LocallyOfFiniteType (Standard.leviScheme i ξ J).X.hom :=
    leviScheme_locallyOfFiniteType i ξ J
  have hL (z : L) : Measure.modularCharacter z = 1 := by
    let e := leviSchemePointsEquiv i ξ J
    have hGL := standardLevi_isConnectedReductive hG i hi ξ hξ J hζ.subset
    simpa only [e.apply_symm_apply] using
      (modularCharacter_continuousMulEquiv e (e.symm z)).trans
        (rationalPoints_modularCharacter_eq_one hGL (e.symm z))
  have hδ₀L (p : P₀L) : (δ₀L p : ℝ≥0) = Measure.modularCharacter p :=
    standardLeviMinimalModulusOf_eq_modularCharacter hG hi hξ hζ.subset p
  have hδcompact (z : L) (hz : (z : rationalPoints G) ∈ K) : δP z = 1 :=
    standardUnipotentModulus_eq_one i ξ J K.isOpen hK z hz
  obtain ⟨B, -, hB⟩ := exists_rationalHeight_le_on_compact ρ K.toSubgroup hK
  have htranslate (g : rationalPoints G) {a b : rationalPoints G}
      (ha : a ∈ K) (hb : b ∈ K) : σ (a * g * b) ≤ σ g + 2 * B := by
    calc
      σ (a * g * b) ≤ σ (a * g) + σ b := rationalHeight_mul_le ρ (a * g) b
      _ ≤ σ a + σ g + σ b :=
        add_le_add_left (rationalHeight_mul_le ρ a g) (σ b)
      _ ≤ _ := by linarith only [hB ⟨a, ha⟩, hB ⟨b, hb⟩]
  obtain ⟨level, -, hweight, hlevel⟩ := rationalOppositeModulusLevelData F G hG S i hi ξ hξ
    J ζ hζ K.toSubgroup K.isOpen hPK hK N ρ hρ
  obtain ⟨A₀, C₁, _, hC₁, -, hlevel⟩ := hlevel
  have hcard : (0 : ℝ) < LocalField.residueCardinality F := by
    have hcard₁ : (1 : ℝ) < LocalField.residueCardinality F := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    exact zero_lt_one.trans hcard₁
  have hlower (x : oppositeUnipotent i ζ) :
      C₁ * (1 + σ x) ≤ A₀ - 2 * Real.log (φ x) := by
    change _ ≤ A₀ - 2 * Real.log (iwasawaWeight hPK (rationalMinimalModulus i ξ) x)
    rw [hweight x, Real.log_rpow hcard]
    convert (hlevel x).1 using 1
    ring
  obtain ⟨d, A, hA⟩ := exists_neg_log_rationalMinimalModulus_le hG hi hξ ρ hρ
  obtain ⟨c, hc⟩ := rationalLeviSigmaBound ρ hG hi hξ hζ.subset hρ hK
  let C₀ := A₀ + 2 * C₁ * B
  let C₂ := max 1 (C₀ + A + (d : ℝ) * (2 * B)) + (d : ℝ)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hC₂ : 0 < C₂ := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (le_max_left _ _)) hd
  let C₃ := C₂ * (1 + max c 0)
  have hC₃ : 0 < C₃ := mul_pos hC₂ (by linarith only [le_max_right c (0 : ℝ)])
  obtain ⟨_, hM, _⟩ := (standardCocharacter F G hG S i hi ξ hξ J hζ.subset).2 ζ hζ
  refine ⟨C₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, fun u z n k hk hfac => ?_⟩
  change C₁ * (1 + σ u) ≤ C₀ - Real.log (Δ z) ∧
    C₀ - Real.log (Δ z) ≤ C₂ * (1 + σ z) ∧ C₂ * (1 + σ z) ≤ C₃ * (1 + σ u)
  obtain ⟨⟨kMin, hkMin⟩, ⟨kMax, hkMax⟩⟩ :=
    exists_iwasawaWeight_le_one_and_one_le (hPK := hMK) hL hPL hKL hδ₀L z
  have hkMaxK : ((kMax : L) : rationalPoints G) ∈ K := kMax.2
  have hkMinK : ((kMin : L) : rationalPoints G) ∈ K := kMin.2
  constructor
  · let a : rationalPoints G := ((kMax : L) : rationalPoints G)
    have haM : a ∈ Jacquet.dynamicLeviPoints (CommGroupScheme.groupHom ζ ≫ i) := by
      change a ∈ (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).carrier (Over.mk (𝟙 _))
      rw [← hM]
      exact (kMax : L).2
    have hnorm : a ∈ Subgroup.normalizer (oppositeUnipotent i ζ : Set (rationalPoints G)) :=
      Jacquet.dynamicLeviPoints_le_normalizer_oppositeRadical _ haM
    let x : oppositeUnipotent i ζ :=
      ⟨a * (u : rationalPoints G) * a⁻¹, (Subgroup.mem_normalizer_iff.mp hnorm _).mp u.2⟩
    have hx : (x : rationalPoints G) =
        (((kMax : L) * z : L) : rationalPoints G) * n * (k * a⁻¹) := by
      change a * (u : rationalPoints G) * a⁻¹ = (a * (z : rationalPoints G)) * n * (k * a⁻¹)
      rw [← hfac]
      group
    have hwx : φ x = (NNReal.sqrt (δP z : ℝ≥0) : ℝ) * φL ((kMax : L) * z) := by
      change iwasawaWeight hPK (rationalMinimalModulus i ξ) (x : rationalPoints G) = _
      rw [hx, iwasawaWeight_standardLevi_mul (hG := hG) hi hξ hζ.subset hK hPK hMK
        _ n (K.mul_mem hk (K.inv_mem hkMaxK)), show δP ((kMax : L) * z) = δP z by
          rw [map_mul, hδcompact _ hkMaxK, one_mul]]
    have hlogx : -2 * Real.log (φ x) ≤ - Real.log (Δ z) := by
      rw [hwx, Real.coe_sqrt, Real.log_mul (Real.sqrt_pos.2 (hΔ z)).ne'
        (iwasawaWeight_pos _).ne', Real.log_sqrt (hΔ z).le]
      linarith only [Real.log_nonneg hkMax]
    have hu : (u : rationalPoints G) = a⁻¹ * (x : rationalPoints G) * a := by
      change (u : rationalPoints G) = a⁻¹ * (a * (u : rationalPoints G) * a⁻¹) * a
      group
    have hs : σ u ≤ σ x + 2 * B := by
      conv_lhs => rw [hu]
      exact htranslate _ (K.inv_mem hkMaxK) hkMaxK
    have hs' := mul_le_mul_of_nonneg_left (add_le_add_right hs 1) hC₁.le
    dsimp only [C₀]
    nlinarith only [hs', hlower x, hlogx]
  constructor
  · let a : P₀L := iwasawaFactor hMK ((kMin : L) * z)
    obtain ⟨b, hb, hab⟩ := exists_iwasawaFactor hMK ((kMin : L) * z)
    change (kMin : L) * z = (a : L) * b at hab
    have hδa : δP (a : L) = δP z := by
      have h := congrArg δP hab
      rw [map_mul, map_mul, hδcompact _ hkMinK, hδcompact _ hb, one_mul, mul_one] at h
      exact h.symm
    have hδsq : ((δ₀L a : ℝ≥0) : ℝ) = φL ((kMin : L) * z) ^ 2 := by
      change ((δ₀L a : ℝ≥0) : ℝ) = (NNReal.sqrt (δ₀L a : ℝ≥0) : ℝ) ^ 2
      rw [Real.coe_sqrt, Real.sq_sqrt (NNReal.coe_nonneg _)]
    have hδsmall : ((δ₀L a : ℝ≥0) : ℝ) ≤ 1 := by
      calc
        ((δ₀L a : ℝ≥0) : ℝ) = φL ((kMin : L) * z) ^ 2 := hδsq
        _ ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ (iwasawaWeight_nonneg _) zero_le_one).mpr hkMin
        _ = 1 := one_pow _
    let p : standardParabolicPoints i ξ ∅ := ⟨((a : L) : rationalPoints G), a.2⟩
    have hmod : rationalMinimalModulus i ξ p = δP (a : L) * δ₀L a :=
      (rationalLeviData hG hi hξ hζ.subset K.isOpen hK).δ₀_of_mem p (a : L).2
    have hδle : ((rationalMinimalModulus i ξ p : ℝ≥0) : ℝ) ≤ Δ z := by
      rw [hmod, hδa, Units.val_mul, NNReal.coe_mul]
      exact mul_le_of_le_one_right (hΔ z).le hδsmall
    have hlogs := Real.log_le_log (unitsReal_pos (rationalMinimalModulus i ξ p)) hδle
    have hp : (p : rationalPoints G) =
        ((kMin : L) : rationalPoints G) * (z : rationalPoints G) * (b : rationalPoints G)⁻¹ := by
      have h : (a : L) = (kMin : L) * z * b⁻¹ := eq_mul_inv_iff_mul_eq.mpr hab.symm
      exact congrArg Subtype.val h
    have hs : σ p ≤ σ z + 2 * B := by
      rw [hp]
      exact htranslate _ hkMinK (K.inv_mem hb)
    have hconst : C₀ + A + (d : ℝ) * (2 * B) ≤ C₂ :=
      (le_max_right _ _).trans (le_add_of_nonneg_right hd)
    have hslope : (d : ℝ) ≤ C₂ :=
      le_add_of_nonneg_left ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _))
    have h' := mul_le_mul_of_nonneg_left hs hd
    have h'' := mul_le_mul_of_nonneg_right hslope (rationalHeight_nonneg ρ (z : rationalPoints G))
    nlinarith only [hlogs, hA p, hconst, h', h'']
  · let d := isSemidirectDecomposition_standard hG hi hξ hζ.subset
    let p : standardParabolicPoints i ξ J :=
      ⟨(z : rationalPoints G) * n, Subgroup.mul_mem _ (d.levi_le z.2) (d.unipotent_le n.2)⟩
    have hcs := hc p k hk
    change σ (d.projection p : L) ≤ c * (1 + σ ((p : rationalPoints G) * k)) at hcs
    rw [show d.projection p = z from d.projection_mul z n,
      show (p : rationalPoints G) * k = (u : rationalPoints G) from hfac] at hcs
    have hσ := rationalHeight_nonneg ρ (u : rationalPoints G)
    have hmax := mul_le_mul_of_nonneg_right (le_max_left c 0) (by linarith only [hσ] :
      0 ≤ 1 + σ u)
    have hs : 1 + σ z ≤ (1 + max c 0) * (1 + σ u) := by
      nlinarith only [hcs.trans hmax, hσ]
    rw [show C₃ * (1 + σ u) = C₂ * ((1 + max c 0) * (1 + σ u)) from mul_assoc _ _ _]
    exact mul_le_mul_of_nonneg_left hs hC₂.le

/-- Waldspurger II.3.4 for a semistandard opposite parabolic in Levi–radical–compact
factorization form. The modulus is the Haar scaling on the radical of the opposite parabolic. -/
theorem oppositeIwasawa_modulusHeightComparison (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hρ : IsClosedSubgroup ρ)
    (hKv : WeakExpansion.IsSpecialVertexCompact ν hi K)
    (r : CocharacterPresentation hG q) :
    ∃ C₀ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (u : radical q) (z : levi q) (n k : rationalPoints G),
        n ∈ BruhatTits.DynamicUnipotentContainment.unipotentPoints
          (Dynamic.inverseCocharacter r.hom) →
        k ∈ K → (z : rationalPoints G) * n * k = u →
        let σ := rationalHeight (F := F) ρ
        let δ := Jacquet.dynamicParabolicModulus (Dynamic.inverseCocharacter r.hom)
          ⟨(z : rationalPoints G), levi_le_oppositeDynamicLevi r z.2⟩
        C₁ * (1 + σ u) ≤ C₀ - Real.log ((δ : ℝ≥0) : ℝ) ∧
        C₀ - Real.log ((δ : ℝ≥0) : ℝ) ≤ C₂ * (1 + σ z) ∧
        C₂ * (1 + σ z) ≤ C₃ * (1 + σ u) := by
  obtain ⟨ξ, hξ, J, hζ, hM, hU, hOpp⟩ := exists_standard_opposite hi r
  have hK : IsCompact (K : Set (rationalPoints G)) := by
    obtain ⟨_, _, _, _, _, _, hc, he⟩ := hKv
    change IsCompact ((K.toSubgroup : Subgroup (rationalPoints G)) : Set (rationalPoints G))
    rw [← he]
    exact hc.2.1.1
  have hPK := IsIwasawaPair.rationalChangeMinimal hG hi hν hξ
    (ambient_iwasawa_of_special (hG := hG) hi hν hKv)
  have hMK := standard_levi_iwasawa_of_special (hG := hG) hi hν hKv hξ hζ hPK
  obtain ⟨C₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, h⟩ :=
    standard_opposite_modulusHeightComparison (hG := hG) hi hξ hζ hρ hK hPK hMK
  refine ⟨C₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, fun u z n k hn hk hfac => ?_⟩
  let u' : oppositeUnipotent i (-r.cocharacter) := ⟨u, hOpp.ge u.2⟩
  let z' : standardLeviPoints i ξ J :=
    ⟨z, (congrArg (fun M : SubgroupFunctor G => M.carrier (Over.mk (𝟙 _))) hM).ge z.2⟩
  let n' : standardUnipotentPoints i ξ J :=
    ⟨n, (congrArg (fun U : SubgroupFunctor G => U.carrier (Over.mk (𝟙 _))) hU).ge hn⟩
  dsimp only
  rw [dynamicParabolicModulus_eq_standard r hU z z' rfl]
  exact h u' z' n' k hk hfac

end HeightComparison

section Majorant

variable {hG : IsConnectedReductive G} {q : SemistandardSpectralIndex i}
  {ν ξ ζ : cocharacterLattice S} {J : Set (characterLattice S)}
  {K : OpenSubgroup (rationalPoints G)}
  {N : ℕ} [Nonempty (Fin N)] {ρ : MatrixRepresentation G (Fin N)}

local instance traceModelAffine (s : SemistandardLeviCompactTrace q K ν) :
    IsAffineHom s.model.scheme.X.hom :=
  s.model.reductive.isAffineHom

local instance traceModelFiniteType (s : SemistandardLeviCompactTrace q K ν) :
    LocallyOfFiniteType s.model.scheme.X.hom := by
  let := s.model.reductive.smooth
  infer_instance

include hG in
private theorem exists_integrable_opposite_iwasawaWeight
    (hi : IsMaximalSplitTorus i) (hξ : IsGenericCocharacter i ξ)
    (hζ : IsStandardCocharacter i ξ J ζ) (hρ : IsClosedSubgroup ρ)
    (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ξ ∅) K.toSubgroup)
    {U : Subgroup (rationalPoints G)} (hU : U = oppositeUnipotent i ζ)
    (haarU : Measure U) [haarU.IsHaarMeasure] :
    ∃ d : ℕ, Integrable (fun u : U =>
      iwasawaWeight hPK (rationalMinimalModulus i ξ) (u : rationalPoints G) *
        (1 + rationalHeight (F := F) ρ (u : rationalPoints G)) ^ (-(d : ℝ))) haarU := by
  subst U
  obtain ⟨K₀, hK₀, _, _, hbasis, hcover, _⟩ := hasSpecialPacketCompact hi ξ hG hξ
  obtain ⟨d, hd⟩ := rationalUnipotentWeightIntegrability F G hG S i hi ξ hξ J ζ hζ
    K₀.toSubgroup K₀.isOpen hK₀ hbasis hcover K.toSubgroup K.isOpen hPK hK N ρ hρ haarU
  let σ := rationalHeight (F := F) ρ
  let φ := iwasawaWeight hPK (rationalMinimalModulus i ξ)
  let f : oppositeUnipotent i ζ → ℝ := fun x => φ x * (1 + σ x) ^ (-(d : ℝ))
  have hσ (g : rationalPoints G) : 0 < 1 + σ g :=
    add_pos_of_pos_of_nonneg zero_lt_one (rationalHeight_nonneg ρ g)
  have hφ : Continuous φ := continuous_iwasawaWeight
    (rationalMinimalModulus_eq_one i ξ K.isOpen hK) K.isOpen
  have hcont : Continuous f :=
    (hφ.comp continuous_subtype_val).mul
      ((continuous_const.add ((continuous_rationalHeight ρ).comp continuous_subtype_val)).rpow_const
        (fun x => Or.inl (hσ x).ne'))
  have hnonneg : 0 ≤ᵐ[haarU] f := Filter.Eventually.of_forall fun x =>
    mul_nonneg (iwasawaWeight_nonneg _) (Real.rpow_nonneg (hσ x).le _)
  exact ⟨d, (lintegral_ofReal_ne_top_iff_integrable hcont.aestronglyMeasurable hnonneg).mp hd.ne⟩

include hG in
set_option maxHeartbeats 3200000 in
/-- The global spherical bound on the model, expressed in the standard Levi's weight. -/
private theorem exists_literalXi_le_iwasawaWeight
    (hi : IsMaximalSplitTorus i) (hξ : IsGenericCocharacter i ξ)
    (hJ : J ⊆ simpleRelativeRoots i ξ) (hρ : IsClosedSubgroup ρ)
    (hK : IsCompact (K : Set (rationalPoints G)))
    (hMK : IsIwasawaPair ((standardParabolicPoints i ξ ∅).subgroupOf (standardLeviPoints i ξ J))
      (K.toSubgroup.subgroupOf (standardLeviPoints i ξ J)))
    (s : SemistandardLeviCompactTrace q K ν) (hM : standardLeviPoints i ξ J = levi q) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ z : levi q,
      s.model.literalXi s.isCompact s.iwasawa z ≤
        C * iwasawaWeight hMK (standardLeviMinimalModulusOf i ξ J)
            (subgroupCongrContinuous hM.symm z) *
          (1 + rationalHeight (F := F) ρ (z : rationalPoints G)) ^ (D : ℝ) := by
  let L := standardLeviPoints i ξ J
  let P₀L := (standardParabolicPoints i ξ ∅).subgroupOf L
  let iM := semistandardLeviSplitTorus q s.model.represents
  have hiM : IsMaximalSplitTorus iM :=
    isMaximalSplitTorus_semistandardLeviSplitTorus q s.model.represents s.model.closed hi
  have hξM : IsGenericCocharacter iM ξ := fun α hα =>
    hξ α (relativeRoots_subset_of_factor s.model.represents iM
      (semistandardLeviSplitTorus_comp q s.model.represents) hα)
  have hMKξ := IsIwasawaPair.rationalChangeMinimal s.model.reductive hiM s.generic hξM s.iwasawa
  let e := s.model.pointHomeomorph.trans (subgroupCongrContinuous hM.symm)
  have he (x : rationalPoints s.model.scheme) :
      ((e x : L) : rationalPoints G) = rationalPoints.map s.model.inclusion x :=
    s.model.pointHomeomorph_coe x
  have hP (x : rationalPoints s.model.scheme) :
      x ∈ standardParabolicPoints iM ξ ∅ ↔ e x ∈ P₀L := by
    change _ ↔ ((e x : L) : rationalPoints G) ∈ standardParabolicPoints i ξ ∅
    rw [he x]
    exact model_minimalParabolic_iff (hG := hG) hi hξ s.model x
  have htrace (x : rationalPoints s.model.scheme) :
      x ∈ s.compact.toSubgroup ↔ e x ∈ K.toSubgroup.subgroupOf L := by
    change _ ↔ ((e x : L) : rationalPoints G) ∈ K
    rw [he x]
    exact s.trace x
  let eP := subgroupContinuousMulEquiv e hP
  let : LocallyCompactSpace (standardParabolicPoints iM ξ ∅) :=
    (isClosed_standardParabolicPoints_empty s.model.reductive hiM hξM).locallyCompactSpace
  let : LocallyCompactSpace L := (isClosed_standardLeviPoints i ξ J).locallyCompactSpace
  let : LocallyCompactSpace P₀L :=
    ((isClosed_standardParabolicPoints_empty hG hi hξ).preimage
      (continuous_subtype_val : Continuous (Subtype.val : L → rationalPoints G))).locallyCompactSpace
  have hmod (p : standardParabolicPoints iM ξ ∅) :
      standardLeviMinimalModulusOf i ξ J ⟨e p, (hP p).mp p.2⟩ =
        rationalMinimalModulus iM ξ p := by
    apply Units.ext
    rw [standardLeviMinimalModulusOf_eq_modularCharacter hG hi hξ hJ,
      rationalMinimalModulus_eq_modularCharacter s.model.reductive hiM hξM]
    exact modularCharacter_continuousMulEquiv eP p
  have hweight (x : rationalPoints s.model.scheme) :
      iwasawaWeight hMK (standardLeviMinimalModulusOf i ξ J) (e x) =
        iwasawaWeight hMKξ (rationalMinimalModulus iM ξ) x :=
    iwasawaWeight_map e (standardLeviMinimalModulusOf_eq_one K.isOpen hK hG hi hξ hJ)
      (fun p hp => (hP p).mp hp) (fun k hk => (htrace k).mp hk) hmod x
  obtain ⟨K₀, hK₀, _, _, hbasis, hcover, _⟩ :=
    hasSpecialPacketCompact hiM ξ s.model.reductive hξM
  obtain ⟨D, C, hC, hbound⟩ := rationalXiGlobalUpperBound F s.model.scheme s.model.reductive
    S iM hiM ξ hξM K₀.toSubgroup K₀.isOpen hK₀ hbasis hcover s.compact.toSubgroup s.compact.isOpen
    s.isCompact hMKξ N (ρ.restrict s.model.inclusion) (s.model.closed.comp hρ)
  refine ⟨D, C, hC, fun z => ?_⟩
  let x := s.model.pointHomeomorph.symm z
  have hx : s.model.pointHomeomorph x = z := s.model.pointHomeomorph.apply_symm_apply z
  have hez : e x = subgroupCongrContinuous hM.symm z := by
    change subgroupCongrContinuous hM.symm (s.model.pointHomeomorph x) = _
    rw [hx]
  change rationalXi s.isCompact s.iwasawa x ≤ _
  rw [← rationalXi_changeMinimal s.model.reductive hiM s.generic hξM
    s.compact.isOpen s.isCompact s.iwasawa hMKξ x, ← hez, hweight x, Real.rpow_natCast]
  simpa only [rationalHeight_restrict_semistandardLevi, hx] using hbound x

omit [LocallyOfFiniteType G.X.hom] in
private theorem literalXi_translate_le (s : SemistandardLeviCompactTrace q K ν) (m : levi q) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : levi q,
      s.model.literalXi s.isCompact s.iwasawa (m * z) ≤
        A * s.model.literalXi s.isCompact s.iwasawa z := by
  let x := s.model.pointHomeomorph.symm m
  obtain ⟨A, hA⟩ := rationalXi_uniformTranslationBound s.compact.isOpen s.isCompact s.iwasawa x 1
  refine ⟨max A 1, zero_lt_one.trans_le (le_max_right _ _), fun z => ?_⟩
  let y := s.model.pointHomeomorph.symm z
  have hpos := rationalXi_pos s.compact.isOpen s.isCompact s.iwasawa y
  have hmul : s.model.pointHomeomorph.symm (m * z) = x * y :=
    map_mul s.model.pointHomeomorph.symm m z
  change rationalXi s.isCompact s.iwasawa (s.model.pointHomeomorph.symm (m * z)) ≤
    max A 1 * rationalXi s.isCompact s.iwasawa y
  rw [hmul]
  exact (by simpa only [mul_one] using hA y : _ ≤ A * rationalXi s.isCompact s.iwasawa y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)

set_option maxHeartbeats 4000000 in
/-- The integrable majorant for the opposite Iwasawa Levi weight, with the exponent
chosen uniformly in the translating Levi element. -/
theorem oppositeIwasawaLeviWeightIntegrability (hG : IsConnectedReductive G)
    (ν : cocharacterLattice S) {K : OpenSubgroup (rationalPoints G)}
    (hK : IsCompact (K : Set (rationalPoints G))) {N : ℕ} [Nonempty (Fin N)]
    (ρ : MatrixRepresentation G (Fin N)) (hi : IsMaximalSplitTorus i) :
    OppositeIwasawaLeviWeightIntegrabilityStatement hG ν hK ρ hi := by
  intro hν hρ hKv q r s
  obtain ⟨ξ, hξ, J, hζ, hM, hU, hOpp⟩ := exists_standard_opposite hi r
  have hMP : standardLeviPoints i ξ J = levi q :=
    congrArg (fun M : SubgroupFunctor G => M.carrier (Over.mk (𝟙 _))) hM
  have hUP : standardUnipotentPoints i ξ J =
      BruhatTits.DynamicUnipotentContainment.unipotentPoints (Dynamic.inverseCocharacter r.hom) :=
    congrArg (fun U : SubgroupFunctor G => U.carrier (Over.mk (𝟙 _))) hU
  have hPK := IsIwasawaPair.rationalChangeMinimal hG hi hν hξ
    (ambient_iwasawa_of_special (hG := hG) hi hν hKv)
  have hMK := standard_levi_iwasawa_of_special (hG := hG) hi hν hKv hξ hζ hPK
  let haarU := subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)
  let : haarU.IsHaarMeasure := subgroupCompactOpenHaar_isHaarMeasure K hK _ _
  obtain ⟨d, hd⟩ := exists_integrable_opposite_iwasawaWeight (hG := hG) hi hξ hζ hρ hK hPK
    hOpp.symm haarU
  obtain ⟨D, C, hC, hXi⟩ :=
    exists_literalXi_le_iwasawaWeight (hG := hG) hi hξ hζ.subset hρ hK hMK s hMP
  obtain ⟨_, C₁, C₂, _, hC₁, hC₂, _, hcompare⟩ := oppositeIwasawa_modulusHeightComparison hi hν hρ hKv r
  let c := C₂ / C₁
  have hc : 0 < c := div_pos hC₂ hC₁
  let σ := rationalHeight (F := F) ρ
  let φ := iwasawaWeight hPK (rationalMinimalModulus i ξ)
  let φL := iwasawaWeight hMK (standardLeviMinimalModulusOf i ξ J)
  let Ξ := s.model.literalXi s.isCompact s.iwasawa
  let f : radical q → ℝ := fun u => φ u * (1 + σ u) ^ (-(d : ℝ))
  let e := (D : ℝ) + (d : ℝ)
  have hσ₀ (x : rationalPoints G) : 0 ≤ σ x := rationalHeight_nonneg ρ x
  have hσ (x : rationalPoints G) : 0 < 1 + σ x :=
    add_pos_of_pos_of_nonneg zero_lt_one (hσ₀ x)
  refine ⟨e, fun m => ?_⟩
  obtain ⟨A, hA, htranslate⟩ := literalXi_translate_le s m
  obtain ⟨M, hM₁, hheight⟩ := (rationalHeightTranslationBound ρ).exists_rpow_le hσ₀
    (m : rationalPoints G) 1
  have hM₀ : 0 ≤ M := zero_le_one.trans hM₁
  let B := A * C * M ^ |(-e)| * c ^ (d : ℝ)
  refine ⟨fun u => B * f u, Integrable.const_mul hd B, fun u z n k hn hk hfac => ?_⟩
  let z' := subgroupCongrContinuous hMP.symm z
  let n' : standardUnipotentPoints i ξ J := ⟨n, hUP.ge hn⟩
  let half := ‖Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
    ⟨(z : rationalPoints G), levi_le_oppositeDynamicLevi r z.2⟩‖
  change half * Ξ (m * z) * (1 + σ ((m * z : levi q) : rationalPoints G)) ^ (-e) ≤ B * f u
  have hf : half * φL z' = φ u := by
    change ‖Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom) _‖ * φL z' = _
    rw [Jacquet.dynamicHalfModulus, Complex.norm_of_nonneg (NNReal.coe_nonneg _),
      dynamicParabolicModulus_eq_standard r hU z z' rfl]
    have h := iwasawaWeight_standardLevi_mul (hG := hG) hi hξ hζ.subset hK hPK hMK z' n' hk
    rw [show (z' : rationalPoints G) * n' * k = (u : rationalPoints G) from hfac] at h
    exact h.symm
  have hXiM : Ξ (m * z) ≤ A * C * φL z' * (1 + σ z) ^ (D : ℝ) := by
    calc
      Ξ (m * z) ≤ A * Ξ z := htranslate z
      _ ≤ A * (C * φL z' * (1 + σ z) ^ (D : ℝ)) := mul_le_mul_of_nonneg_left (hXi z) hA.le
      _ = _ := by ring
  have ht : (1 + σ ((m * z : levi q) : rationalPoints G)) ^ (-e) ≤
      M ^ |(-e)| * (1 + σ z) ^ (-e) := by
    simpa only [mul_one, Subgroup.coe_mul] using hheight (-e) (z : rationalPoints G)
  have hscale : (1 + σ u) / c ≤ 1 + σ z := by
    have h := (hcompare u z n k hn hk hfac).1.trans (hcompare u z n k hn hk hfac).2.1
    apply (div_le_iff₀ hc).mpr
    change 1 + σ u ≤ (1 + σ z) * (C₂ / C₁)
    rw [← mul_div_assoc, le_div_iff₀ hC₁, mul_comm (1 + σ u), mul_comm (1 + σ z)]
    exact h
  have hdecay : (1 + σ z) ^ (-(d : ℝ)) ≤ c ^ (d : ℝ) * (1 + σ u) ^ (-(d : ℝ)) := by
    calc
      (1 + σ z) ^ (-(d : ℝ)) ≤ ((1 + σ u) / c) ^ (-(d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (hσ u) hc) hscale (neg_nonpos.mpr (Nat.cast_nonneg _))
      _ = _ := by rw [Real.div_rpow (hσ u).le hc.le, Real.rpow_neg hc.le, div_inv_eq_mul, mul_comm]
  have hpow : (1 + σ z) ^ (D : ℝ) * (1 + σ z) ^ (-e) = (1 + σ z) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add (hσ z), show (D : ℝ) + -e = -(d : ℝ) by dsimp [e]; ring]
  have hφ : 0 ≤ φ u := iwasawaWeight_nonneg _
  have hpoly : 0 ≤ (1 + σ z) ^ (D : ℝ) := Real.rpow_nonneg (hσ z).le _
  have hnorm : 0 ≤ half := norm_nonneg _
  calc
    _ ≤ half * (A * C * φL z' * (1 + σ z) ^ (D : ℝ)) *
          (1 + σ ((m * z : levi q) : rationalPoints G)) ^ (-e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXiM hnorm)
        (Real.rpow_nonneg (hσ ((m * z : levi q) : rationalPoints G)).le _)
    _ = (A * C * φ u * (1 + σ z) ^ (D : ℝ)) *
          (1 + σ ((m * z : levi q) : rationalPoints G)) ^ (-e) := by rw [← hf]; ring
    _ ≤ (A * C * φ u * (1 + σ z) ^ (D : ℝ)) *
          (M ^ |(-e)| * (1 + σ z) ^ (-e)) :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg (mul_nonneg hA.le hC.le) hφ) hpoly)
    _ = (A * C * M ^ |(-e)| * φ u) * (1 + σ z) ^ (-(d : ℝ)) := by
      rw [← hpow]
      ring
    _ ≤ (A * C * M ^ |(-e)| * φ u) * (c ^ (d : ℝ) * (1 + σ u) ^ (-(d : ℝ))) :=
      mul_le_mul_of_nonneg_left hdecay
        (mul_nonneg (mul_nonneg (mul_nonneg hA.le hC.le) (Real.rpow_nonneg hM₀ _)) hφ)
    _ = B * f u := by dsimp [B, f]; ring

end Majorant

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
