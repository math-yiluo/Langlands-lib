import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.BaseChange.SigmaLiftCharacterIdentity.LocalValues
import Langlands.Group.GL.UpperTriangularCartan
import Langlands.Group.GL.LocalFieldTopology

/-!
# Character values at regular semisimple points of the subgroups `det⁻¹(N)` of `GL_n(F)`

For an open subgroup `N` of `Fˣ`, the character of an irreducible admissible representation of
`det⁻¹(N) ⊆ GL_n(F)` has a local value at every element regular semisimple in `GL_n(F)`
(`determinantPreimageRegularValues`). The proof is the Library's compact averaging argument on
`det⁻¹(N)`, with Cartan representatives adapted to `det⁻¹(N)` and the local constancy of the
compact conjugation pushforwards transported from `GL_n(F)`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Filter HarmonicAnalysis HarishChandraSchwartz MeasureTheory Set _root_.Topology
open scoped ENNReal NNReal _root_.Topology

universe u v uW

section Pushforward

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  (E : Type v) [CommRing E] [Algebra F E] [Module.Finite F E] [IsReduced E]
  [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
  (σ : E ≃ₐ[F] E) (l n : ℕ)

local notation "G" => GeneralLinear n E
local notation "P" => GeneralLinear.upperTriangularSubgroup n E
local notation "Mat" => Matrix (Fin n) (Fin n) E
local notation "Tri" => Matrix.blockTriangularSubalgebra F E (id : Fin n → Fin n)

/-- A public copy of a private lemma of the module
`Langlands.BaseChange.TwistedCharacterRegularValuesGeometry`: for every compact open subgroup `K`
of `GL_n(E)` and every σ-regular `δ`, the compact twisted conjugation pushforwards for `K` and the
upper triangular subgroup are locally constant at `δ`. -/
theorem locallyConstantTwistedPushforward_of_compactSubmersion
    (hSub : CompactSubmersionPushforwardStatement.{u, v, v, v})
    (K : CompactOpenSubgroup G) (δ : G) (hσ : σ ^ l = 1) (hδ : IsSigmaRegular σ l δ) :
    let : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.mp K.2
    HasLocallyConstantTwistedConjugationPushforward (entrywiseAut σ n) K.toSubgroup P δ := by
  classical
  let : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.mp K.2
  change HasLocallyConstantTwistedConjugationPushforward (entrywiseAut σ n) K.toSubgroup P δ
  intro L
  let : CompactSpace L.toSubgroup := isCompact_iff_compactSpace.mp L.2
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → E))
  let : NormedRing Mat := finiteAlgebraNormedRing F Mat
  let : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
  let : IsUltrametricDist Mat := finiteAlgebraNormedRing_ultrametric F Mat
  let : IsUltrametricDist Tri := IsUltrametricDist.subtype (fun A : Mat => A ∈ Tri)
  let : IsUltrametricDist (Mat × Tri) := Langlands.Analysis.WeylChart.prod_isUltrametricDist
  let : ProperSpace Mat := FiniteDimensional.proper F Mat
  let : ProperSpace Tri := FiniteDimensional.proper F Tri
  let : MeasurableSpace Mat := borel Mat
  let : BorelSpace Mat := ⟨rfl⟩
  let : MeasurableSpace Tri := borel Tri
  let : BorelSpace Tri := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace K.toSubgroup := borel K.toSubgroup
  let : BorelSpace K.toSubgroup := ⟨rfl⟩
  let : MeasurableSpace L.toSubgroup := borel L.toSubgroup
  let : BorelSpace L.toSubgroup := ⟨rfl⟩
  have : SecondCountableTopology G := generalLinear_secondCountableTopology_of_finite F E n
  have : SecondCountableTopology K.toSubgroup := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology P := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology L.toSubgroup := IsEmbedding.subtypeVal.secondCountableTopology
  let μ : Measure (Mat × Tri) := Measure.addHaar
  let ν : Measure Mat := Measure.addHaar
  have hChart := isOpenEmbedding_compactMatrixHaarChart F E n K L
  let chart : K.toSubgroup × L.toSubgroup → Mat × Tri := compactMatrixHaarChart F E n K L
  obtain ⟨f, hfc, hfs, hf⟩ := exists_normalizedHaar_matrix_chartDensity F E n K L μ
  let S : Set (Mat × (Mat × Tri)) := Prod.snd ⁻¹' range chart
  have hS : IsClopen S :=
    (show IsClopen (range chart) from
      ⟨(isCompact_range hChart.continuous).isClosed, hChart.isOpen_range⟩).preimage continuous_snd
  let Φ : Mat × (Mat × Tri) → Mat := S.piecewise (twistedConjugationMatrixMap σ) (fun _ => 0)
  have hΦ : Continuous Φ := by
    apply continuous_piecewise
    · rw [isClopen_iff_frontier_eq_empty.mp hS]
      simp
    · rw [hS.1.closure_eq]
      apply (twistedConjugationMatrixMap_continuousOn σ).mono
      rintro z ⟨q, hq⟩
      exact ⟨q.1.val, congrArg Prod.fst hq⟩
    · exact continuous_const.continuousOn
  have hD (x : Mat × Tri) (hx : x ∈ tsupport (f : Mat × Tri → ℝ≥0)) :
      ∃ D : Mat × (Mat × Tri) →L[F] Mat, HasStrictFDerivAt Φ D (δ.val, x) ∧
        Function.Surjective (D.comp (ContinuousLinearMap.inr F Mat (Mat × Tri))) := by
    rw [hfs] at hx
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨D, hD, hs⟩ :=
      twistedConjugationMatrixSubmersion F E σ l n δ q.1.val q.2.val.val q.2.val.property hσ hδ
    refine ⟨D, hD.congr_of_eventuallyEq ?_, hs⟩
    have hq : (δ.val, chart q) ∈ S := ⟨q, rfl⟩
    filter_upwards [hS.2.mem_nhds hq] with z hz
    exact (Set.piecewise_eq_of_mem _ _ _ hz).symm
  obtain ⟨U, hU, hδU, g, _, hmap⟩ := hSub F Mat (Mat × Tri) Mat μ ν Φ δ.val f hΦ hfc hD
  have hVal := (isOpenEmbedding_generalLinearVal F E n).measurableEmbedding
  have htransport (y : G) :
      Measure.map Units.val (twistedConjugationPushforward (entrywiseAut σ n) K.toSubgroup L y) =
        Measure.map (fun x => Φ (y.val, x)) (μ.withDensity (fun x => (f x : ℝ≥0∞))) := by
    let Pmap := twistedConjugationProductMap (entrywiseAut σ n) K.toSubgroup L y
    have hs : Measurable (fun x : Mat × Tri => Φ (y.val, x)) :=
      (hΦ.comp (continuous_const.prodMk continuous_id)).measurable
    have hPmap : Continuous Pmap := by
      have hk : Continuous fun q : K.toSubgroup × L.toSubgroup => q.1.val :=
        continuous_subtype_val.comp continuous_fst
      have hp : Continuous fun q : K.toSubgroup × L.toSubgroup => q.2.val.val :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      have hσc := continuous_entrywiseAut_of_isModuleTopology σ n
      exact ((hk.mul continuous_const).mul (hσc.comp hk).inv).mul (hσc.comp hp)
    change Measure.map Units.val
      (Measure.map Pmap ((normalizedHaar K.toSubgroup).prod (normalizedHaar L.toSubgroup))) = _
    rw [← hf, Measure.map_map hVal.measurable hPmap.measurable,
      Measure.map_map hs hChart.continuous.measurable]
    congr 1
    funext q
    change (Pmap q).val = Φ (y.val, chart q)
    have hq : (y.val, chart q) ∈ S := ⟨q, rfl⟩
    rw [show Φ (y.val, chart q) = twistedConjugationMatrixMap σ (y.val, chart q) from
      Set.piecewise_eq_of_mem _ _ _ hq]
    exact (twistedConjugationMatrixMap_units σ y q.1.val q.2.val.val q.2.val.property).symm
  have hnear : {y : G | y.val ∈ U} ∈ 𝓝 δ :=
    (hU.preimage (isOpenEmbedding_generalLinearVal F E n).continuous).mem_nhds hδU
  filter_upwards [hnear] with y hy
  apply hVal.map_injective
  rw [htransport y, htransport δ, hmap _ hy, hmap _ hδU]

end Pushforward

section SubgroupTransport

/-- The image of the Haar probability measure of a compact group under a continuous surjective
homomorphism onto a compact group is the Haar probability measure. -/
theorem map_normalizedHaar_of_surjective {A B : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Group B]
    [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [MeasurableSpace B]
    [BorelSpace B] (f : A →* B) (hf : Continuous f) (hs : Function.Surjective f) :
    Measure.map f (normalizedHaar A) = normalizedHaar B := by
  have : (Measure.map f (normalizedHaar A)).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure _ f hf hs
  have : IsProbabilityMeasure (Measure.map f (normalizedHaar A)) := inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

variable {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G)

/-- The inclusion of `P ∩ H`, as a subgroup of `H`, into `P`. -/
def subgroupComapInclusion (P : Subgroup G) : P.comap H.subtype →* P where
  toFun x := ⟨x.val.val, x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_subgroupComapInclusion (P : Subgroup G) :
    Continuous (subgroupComapInclusion H P) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- For an open subgroup `H`, the inclusion of `P ∩ H` into `P` is an open map. -/
theorem isOpenMap_subgroupComapInclusion (hH : IsOpen (H : Set G)) (P : Subgroup G) :
    IsOpenMap (subgroupComapInclusion H P) := by
  intro U hU
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨t', ht', rfl⟩ := isOpen_induced_iff.mp ht
  have he : subgroupComapInclusion H P '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' t')) =
      Subtype.val ⁻¹' (t' ∩ (H : Set G)) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.val.property⟩
    · rintro ⟨hp, hpH⟩
      exact ⟨⟨⟨p.val, hpH⟩, p.property⟩, hp, rfl⟩
  rw [he]
  exact (ht'.inter hH).preimage continuous_subtype_val

/-- A compact open subgroup of `P ∩ H`, for an open subgroup `H`, as a compact open subgroup of
`P`. -/
def compactOpenSubgroupToAmbient (hH : IsOpen (H : Set G)) (P : Subgroup G)
    (L : CompactOpenSubgroup (P.comap H.subtype)) : CompactOpenSubgroup P :=
  ⟨⟨L.toSubgroup.map (subgroupComapInclusion H P),
      isOpenMap_subgroupComapInclusion H hH P _ L.1.isOpen⟩,
    L.2.image (continuous_subgroupComapInclusion H P)⟩

variable [IsTopologicalGroup G] [SecondCountableTopology G]

/-- Local constancy of the compact conjugation pushforwards passes from `G` to an open subgroup
`H` containing the compact open subgroup `K`, for the subgroups `K` and `P ∩ H` of `H`. -/
theorem hasLocallyConstantPushforward_subgroupComap (hH : IsOpen (H : Set G))
    (K : CompactOpenSubgroup G) (hKH : K.toSubgroup ≤ H) (P : Subgroup G) (δ : H)
    [CompactSpace K.toSubgroup] [CompactSpace (K.toSubgroup.comap H.subtype)]
    (hG : HasLocallyConstantTwistedConjugationPushforward (MulEquiv.refl G) K.toSubgroup P δ) :
    HasLocallyConstantTwistedConjugationPushforward (MulEquiv.refl H)
      (K.toSubgroup.comap H.subtype) (P.comap H.subtype) δ := by
  intro L
  let LG := compactOpenSubgroupToAmbient H hH P L
  let KH := K.toSubgroup.comap H.subtype
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace KH := borel KH
  have _ : BorelSpace KH := ⟨rfl⟩
  let _ : MeasurableSpace K.toSubgroup := borel K.toSubgroup
  have _ : BorelSpace K.toSubgroup := ⟨rfl⟩
  let _ : MeasurableSpace L.toSubgroup := borel L.toSubgroup
  have _ : BorelSpace L.toSubgroup := ⟨rfl⟩
  let _ : MeasurableSpace LG.toSubgroup := borel LG.toSubgroup
  have _ : BorelSpace LG.toSubgroup := ⟨rfl⟩
  let _ : CompactSpace L.toSubgroup := isCompact_iff_compactSpace.mp L.2
  let _ : CompactSpace LG.toSubgroup := isCompact_iff_compactSpace.mp LG.2
  have : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology KH := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K.toSubgroup := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (P.comap H.subtype) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology L.toSubgroup := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology P := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology LG.toSubgroup := IsEmbedding.subtypeVal.secondCountableTopology
  let e₁ : KH →* K.toSubgroup :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have he₁ : Continuous e₁ := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hs₁ : Function.Surjective e₁ := fun y => ⟨⟨⟨y.val, hKH y.property⟩, y.property⟩, rfl⟩
  let e₂ : L.toSubgroup →* LG.toSubgroup :=
    { toFun := fun x => ⟨subgroupComapInclusion H P x, Subgroup.mem_map_of_mem _ x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have he₂ : Continuous e₂ :=
    ((continuous_subgroupComapInclusion H P).comp continuous_subtype_val).subtype_mk _
  have hs₂ : Function.Surjective e₂ := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hprod : Measure.map (Prod.map e₁ e₂)
      ((normalizedHaar KH).prod (normalizedHaar L.toSubgroup)) =
      (normalizedHaar K.toSubgroup).prod (normalizedHaar LG.toSubgroup) := by
    rw [← Measure.map_prod_map _ _ he₁.measurable he₂.measurable,
      map_normalizedHaar_of_surjective e₁ he₁ hs₁, map_normalizedHaar_of_surjective e₂ he₂ hs₂]
  have hkey (y : H) : Measure.map H.subtype
      (twistedConjugationPushforward (MulEquiv.refl H) KH L y) =
      twistedConjugationPushforward (MulEquiv.refl G) K.toSubgroup LG (y : G) := by
    have hΦH : Continuous (twistedConjugationProductMap (MulEquiv.refl H) KH L y) := by
      have hk : Continuous fun q : KH × L.toSubgroup => (q.1 : H) :=
        continuous_subtype_val.comp continuous_fst
      have hp : Continuous fun q : KH × L.toSubgroup => ((q.2 : P.comap H.subtype) : H) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      exact ((hk.mul continuous_const).mul hk.inv).mul hp
    have hΦG : Continuous (twistedConjugationProductMap (MulEquiv.refl G) K.toSubgroup LG y) := by
      have hk : Continuous fun q : K.toSubgroup × LG.toSubgroup => (q.1 : G) :=
        continuous_subtype_val.comp continuous_fst
      have hp : Continuous fun q : K.toSubgroup × LG.toSubgroup => ((q.2 : P) : G) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      exact ((hk.mul continuous_const).mul hk.inv).mul hp
    change Measure.map H.subtype (Measure.map (twistedConjugationProductMap (MulEquiv.refl H) KH L y)
        ((normalizedHaar KH).prod (normalizedHaar L.toSubgroup))) =
      Measure.map (twistedConjugationProductMap (MulEquiv.refl G) K.toSubgroup LG y)
        ((normalizedHaar K.toSubgroup).prod (normalizedHaar LG.toSubgroup))
    rw [← hprod, Measure.map_map (show Measurable H.subtype from continuous_subtype_val.measurable)
        hΦH.measurable,
      Measure.map_map hΦG.measurable (he₁.prodMap he₂).measurable]
    rfl
  have hVal := hH.isOpenEmbedding_subtypeVal.measurableEmbedding
  filter_upwards [(continuous_subtype_val.tendsto δ).eventually (hG LG)] with y hy
  apply hVal.map_injective
  change Measure.map H.subtype _ = Measure.map H.subtype _
  rw [hkey y, hkey δ]
  exact hy

end SubgroupTransport

section Geometry

open GeneralLinear GeneralLinear.Iwasawa Matrix

variable (F : Type u) [Field F] [ValuativeRel F]

local notation "v" => ValuativeRel.valuation F

/-- The integral invertible matrices form the principal level zero. This is a public copy of a
private lemma of the module `Langlands.Group.GL.UpperTriangularCartan`. -/
theorem integralRange_eq_rankPrincipalLevel_zero' (n : ℕ) :
    integralRange v n = rankPrincipalLevel F n 0 := by
  cases n with
  | zero =>
    ext g
    rw [eq_one_of_rank_zero F g]
    simp
  | succ n =>
    rw [rankPrincipalLevel_succ, Conductor.principalLevelSubgroup_zero, integralRange_succ]

variable {F}

/-- The determinant of an integral invertible matrix is integral. -/
theorem valuation_det_le_one_of_mem_integralRange {n : ℕ} {x : GeneralLinear n F}
    (hx : x ∈ integralRange v n) : v ((GeneralLinear.determinant x : Fˣ) : F) ≤ 1 := by
  obtain ⟨y, rfl⟩ := hx
  have h : ((GeneralLinear.determinant (GeneralLinearGroup.map (v).integer.subtype y) : Fˣ) : F) =
      (v).integer.subtype (y.val.det) := by
    change ((y.val.map (v).integer.subtype).det) = _
    exact ((v).integer.subtype.map_det y.val).symm
  rw [h]
  exact (y.val.det).property

/-- A diagonal matrix whose entries and their inverses are integral is an integral invertible
matrix. -/
theorem diagonalUnits_mem_integralRange {n : ℕ} (u : Fin n → Fˣ)
    (hu : ∀ i, v ((u i : Fˣ) : F) ≤ 1 ∧ v (((u i)⁻¹ : Fˣ) : F) ≤ 1) :
    diagonalUnits u ∈ integralRange v n := by
  let a : Fin n → (v).integer := fun i => ⟨u i, (hu i).1⟩
  let b : Fin n → (v).integer := fun i => ⟨((u i)⁻¹ : Fˣ), (hu i).2⟩
  have hab : a * b = 1 := funext fun i => Subtype.ext (by simp [a, b])
  have hba : b * a = 1 := funext fun i => Subtype.ext (by simp [a, b])
  refine ⟨⟨diagonal a, diagonal b, by rw [diagonal_mul_diagonal, ← Pi.mul_def, hab]; exact
    diagonal_one, by rw [diagonal_mul_diagonal, ← Pi.mul_def, hba]; exact diagonal_one⟩, ?_⟩
  apply Units.ext
  change (diagonal a).map (v).integer.subtype = diagonal fun i => (u i : F)
  rw [diagonal_map (map_zero _)]
  rfl

/-- Every integral invertible matrix has the determinant of an integral invertible diagonal
matrix. -/
theorem exists_diagonalUnits_det_eq {n : ℕ} {x : GeneralLinear n F}
    (hx : x ∈ integralRange v n) :
    ∃ u : Fin n → Fˣ, diagonalUnits u ∈ integralRange v n ∧
      GeneralLinear.determinant (diagonalUnits u) = GeneralLinear.determinant x := by
  cases n with
  | zero =>
    refine ⟨1, one_mem _, ?_⟩
    apply Units.ext
    simp [GeneralLinear.determinant, Matrix.det_isEmpty]
  | succ m =>
    let c : Fˣ := GeneralLinear.determinant x
    have hc : v (c : F) ≤ 1 := valuation_det_le_one_of_mem_integralRange hx
    have hc' : v ((c⁻¹ : Fˣ) : F) ≤ 1 := by
      have h := valuation_det_le_one_of_mem_integralRange (inv_mem hx)
      rwa [map_inv] at h
    refine ⟨Function.update 1 0 c, diagonalUnits_mem_integralRange _ fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi
        rw [Function.update_self]
        exact ⟨hc, hc'⟩
      · simp [Function.update_of_ne hi]
    · apply Units.ext
      change (diagonal fun i => ((Function.update (1 : Fin (m + 1) → Fˣ) 0 c i : Fˣ) : F)).det = _
      rw [det_diagonal, Finset.prod_eq_single (0 : Fin (m + 1))]
      · simp [c]
      · intro i _ hi
        simp [Function.update_of_ne hi]
      · simp

/-- Conjugation by an integral invertible matrix preserves every principal level. -/
theorem conj_mem_rankPrincipalLevel {n a : ℕ} {d x : GeneralLinear n F}
    (hd : d ∈ integralRange v n) (hx : x ∈ rankPrincipalLevel F n a) :
    d⁻¹ * x * d ∈ rankPrincipalLevel F n a := by
  obtain ⟨d', rfl⟩ := hd
  obtain ⟨x', hx', rfl⟩ := hx
  refine ⟨d'⁻¹ * x' * d', ?_, by simp only [map_mul, map_inv]⟩
  have h := (MonoidHom.normal_ker _).conj_mem x' hx' d'⁻¹
  rwa [inv_inv] at h

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (N : Subgroup Fˣ)

local notation "H" => N.comap (GeneralLinear.determinant (n := n) (R := F))

/-- The integral invertible matrices with determinant in `N`, as a compact open subgroup of
`GL_n(F)`. -/
def determinantPreimageIntegral (hN : IsOpen (N : Set Fˣ)) :
    CompactOpenSubgroup (GeneralLinear n F) :=
  ⟨⟨integralRange v n ⊓ H, by
      change IsOpen ((integralRange v n : Set (GeneralLinear n F)) ∩ (H : Set _))
      rw [integralRange_eq_rankPrincipalLevel_zero']
      exact (isOpen_rankPrincipalLevel F n 0).inter
        (hN.preimage (GeneralLinear.determinantContinuous (n := n) (R := F)).continuous)⟩, by
    change IsCompact ((integralRange v n : Set (GeneralLinear n F)) ∩ (H : Set _))
    rw [integralRange_eq_rankPrincipalLevel_zero']
    have hHo : IsOpen ((H : Subgroup (GeneralLinear n F)) : Set (GeneralLinear n F)) :=
      hN.preimage (GeneralLinear.determinantContinuous (n := n) (R := F)).continuous
    exact (isCompact_rankPrincipalLevel F n 0).inter_right
      (Subgroup.isClosed_of_isOpen _ hHo)⟩

/-- The Cartan representatives of `det⁻¹(N)`: the elements `t⁻¹ d` with `t` a dominant diagonal
power of the uniformizer and `d` integral invertible. -/
def determinantPreimageCartanSet (ϖ : Fˣ) : Set H :=
  {m | ∃ lam : Fin n → ℤ, Antitone lam ∧ ∃ d ∈ integralRange v n,
    (m : GeneralLinear n F) = (torus ϖ lam)⁻¹ * d}

/-- Every element of `det⁻¹(N)` is `k m j` with `k, j` integral of determinant in `N` and `m` a
Cartan representative. -/
theorem determinantPreimage_cartanCoverage (hN : IsOpen (N : Set Fˣ)) {ϖ : Fˣ}
    (hϖ : IsUniformizingElement v ϖ) :
    HasCartanCoverage ((determinantPreimageIntegral n N hN).toSubgroup.comap (Subgroup.subtype H))
      (determinantPreimageCartanSet n N ϖ) := by
  intro g
  obtain ⟨lam, hlam, a, ha, b, hb, hg⟩ := Cartan.exists_cartan hϖ n (g : GeneralLinear n F)⁻¹
  obtain ⟨u₁, hu₁, hdet₁⟩ := exists_diagonalUnits_det_eq (inv_mem hb)
  obtain ⟨u₂, hu₂, hdet₂⟩ := exists_diagonalUnits_det_eq (inv_mem ha)
  let k : GeneralLinear n F := b⁻¹ * (diagonalUnits u₁)⁻¹
  let j : GeneralLinear n F := (diagonalUnits u₂)⁻¹ * a⁻¹
  have hkdet : GeneralLinear.determinant k = 1 := by
    simp only [k, map_mul, map_inv, hdet₁, mul_inv_cancel]
  have hjdet : GeneralLinear.determinant j = 1 := by
    simp only [j, map_mul, map_inv, hdet₂, inv_mul_cancel]
  have hkH : k ∈ H := by
    change GeneralLinear.determinant k ∈ N
    rw [hkdet]
    exact one_mem N
  have hjH : j ∈ H := by
    change GeneralLinear.determinant j ∈ N
    rw [hjdet]
    exact one_mem N
  have hkI : k ∈ integralRange v n := mul_mem (inv_mem hb) (inv_mem hu₁)
  have hjI : j ∈ integralRange v n := mul_mem (inv_mem hu₂) (inv_mem ha)
  let k' : H := ⟨k, hkH⟩
  let j' : H := ⟨j, hjH⟩
  let m : H := k'⁻¹ * g * j'⁻¹
  have hg' : (g : GeneralLinear n F) = b⁻¹ * (torus ϖ lam)⁻¹ * a⁻¹ := by
    have h := congrArg Inv.inv hg
    simpa only [inv_inv, _root_.mul_inv_rev, mul_assoc] using h
  have hm : (m : GeneralLinear n F) =
      (torus ϖ lam)⁻¹ * (diagonalUnits u₁ * diagonalUnits u₂) := by
    have hcomm : diagonalUnits u₁ * (torus ϖ lam)⁻¹ = (torus ϖ lam)⁻¹ * diagonalUnits u₁ := by
      rw [torus_inv, ← map_mul, ← map_mul, mul_comm]
    change k⁻¹ * (g : GeneralLinear n F) * j⁻¹ = _
    rw [hg']
    simp only [k, j, _root_.mul_inv_rev, inv_inv]
    calc diagonalUnits u₁ * b * (b⁻¹ * (torus ϖ lam)⁻¹ * a⁻¹) * (a * diagonalUnits u₂)
        = diagonalUnits u₁ * (torus ϖ lam)⁻¹ * diagonalUnits u₂ := by group
      _ = _ := by rw [hcomm, mul_assoc]
  refine ⟨⟨k', hkI, hkH⟩, m, ⟨lam, hlam, _, mul_mem hu₁ hu₂, hm⟩, ⟨j', hjI, hjH⟩, ?_⟩
  change g = k' * (k'⁻¹ * g * j'⁻¹) * j'
  group

/-- A compact open subgroup of the upper triangular elements of `det⁻¹(N)` is conjugated into any
open subgroup of `det⁻¹(N)` by the inverses of all Cartan representatives. -/
theorem determinantPreimage_cartanContraction (hN : IsOpen (N : Set Fˣ)) {ϖ : Fˣ}
    (hϖ : IsUniformizingElement v ϖ) :
    HasUniformCartanContraction ((upperTriangularSubgroup n F).comap (Subgroup.subtype H))
      (determinantPreimageCartanSet n N ϖ) := by
  let G := GeneralLinear n F
  let P := upperTriangularSubgroup n F
  have hHo : IsOpen ((H : Subgroup G) : Set G) :=
    hN.preimage (GeneralLinear.determinantContinuous (n := n) (R := F)).continuous
  intro U
  have hU : ((Subgroup.subtype H) '' (U : Set H)) ∈ 𝓝 (1 : G) :=
    (hHo.isOpenEmbedding_subtypeVal.isOpenMap _ U.isOpen).mem_nhds ⟨1, U.one_mem, rfl⟩
  obtain ⟨a, -, ha⟩ := exists_pos_rankPrincipalLevel_subset F n hU
  have haH : ∀ x ∈ rankPrincipalLevel F n a, x ∈ H := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := ha hx
    exact y.property
  let ι : P.comap (Subgroup.subtype H) →* G := (Subgroup.subtype H).comp (P.comap (Subgroup.subtype H)).subtype
  have hι : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  let C : Set G := (rankPrincipalLevel F n a : Set G) ∩ P
  have hCc : IsCompact C := by
    let := IsTopologicalAddGroup.rightUniformSpace F
    have := isUniformAddGroup_of_addCommGroup (G := F)
    exact (isCompact_rankPrincipalLevel F n a).inter_right (isClosed_upperTriangularSubgroup n F)
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hCc
  let jC : C → P.comap (Subgroup.subtype H) := fun c => ⟨⟨c.val, haH c.val c.property.1⟩, c.property.2⟩
  have hjC : Continuous jC := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hrange : ((rankPrincipalLevel F n a).comap ι : Set (P.comap (Subgroup.subtype H))) = Set.range jC := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨ι x, hx, x.property⟩, rfl⟩
    · rintro ⟨c, rfl⟩
      exact c.property.1
  let L : CompactOpenSubgroup (P.comap (Subgroup.subtype H)) :=
    ⟨⟨(rankPrincipalLevel F n a).comap ι, (isOpen_rankPrincipalLevel F n a).preimage hι⟩, by
      change IsCompact ((rankPrincipalLevel F n a).comap ι : Set (P.comap (Subgroup.subtype H)))
      rw [hrange]
      exact isCompact_range hjC⟩
  refine ⟨L, ?_⟩
  rintro m ⟨lam, hlam, d, hd, hmd⟩ p
  have hp : ι p ∈ rankPrincipalLevel F n a := p.property
  have hpP : ι p ∈ P := (p : P.comap (Subgroup.subtype H)).property
  have hconj : (torus ϖ lam) * ι p * (torus ϖ lam)⁻¹ ∈ rankPrincipalLevel F n a :=
    torus_conj_mem_rankPrincipalLevel_of_upperTriangular hϖ.1.le hlam hpP hp
  have hval : ((m⁻¹ * ((p : P.comap (Subgroup.subtype H)) : H) * m : H) : G) =
      d⁻¹ * ((torus ϖ lam) * ι p * (torus ϖ lam)⁻¹) * d := by
    change (m : G)⁻¹ * ι p * (m : G) = _
    rw [hmd]
    group
  have hmem := conj_mem_rankPrincipalLevel hd hconj
  rw [← hval] at hmem
  obtain ⟨y, hyU, hy⟩ := ha hmem
  have hy' : y = m⁻¹ * ((p : P.comap (Subgroup.subtype H)) : H) * m := Subtype.ext hy
  rw [← hy']
  exact hyU

end Geometry

section RegularValues

open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands

/-- Character values at the points of the subgroup `det⁻¹(N)` of `GL_n(F)` that are regular
semisimple in `GL_n(F)`, for an open subgroup `N` of `Fˣ`. -/
def DeterminantPreimageRegularValuesStatement.{u', uV'} : Prop :=
  ∀ (F : Type u') [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) (N : Subgroup Fˣ) (hN : IsOpen (N : Set Fˣ)),
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    haveI : LocallyCompactSpace (N.comap (GeneralLinear.determinant (n := n) (R := F))) :=
      (hN.preimage (GeneralLinear.determinantContinuous (n := n) (R := F)).continuous
        ).locallyCompactSpace
    ∀ {V : Type uV'} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (N.comap (GeneralLinear.determinant (n := n) (R := F))) V)
      (hρ : IsAdmissible ρ), ρ.IsIrreducible →
      ∀ g : N.comap (GeneralLinear.determinant (n := n) (R := F)),
        IsRegularSemisimple (g : GeneralLinear n F) → ∃ c : ℂ, HasCharacterValue ρ hρ g c

/-- Harish-Chandra's compact averaging on `det⁻¹(N)`: the Cartan representatives
`determinantPreimageCartanSet` with the integral matrices of determinant in `N`, the contraction
of the upper triangular subgroup, and the local constancy of the compact conjugation pushforwards
transported from `GL_n(F)`. -/
theorem determinantPreimageRegularValues.{u', uV'} :
    DeterminantPreimageRegularValuesStatement.{u', uV'} := by
  intro F _ _ _ _ _ n N hN
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro V _ _ ρ hρ hirr g hg
  let G := GeneralLinear n F
  let H := N.comap (GeneralLinear.determinant (n := n) (R := F))
  have hHo : IsOpen (H : Set G) :=
    hN.preimage (GeneralLinear.determinantContinuous (n := n) (R := F)).continuous
  have : SecondCountableTopology G := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace H := hHo.locallyCompactSpace
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizingElement F
  let KG := determinantPreimageIntegral n N hN
  have hKH : KG.toSubgroup ≤ H := fun _ hx => hx.2
  let KH := KG.toSubgroup.comap H.subtype
  have : CompactSpace KG.toSubgroup := isCompact_iff_compactSpace.mp KG.2
  have : CompactSpace KH := isCompact_iff_compactSpace.mp
    ((Subgroup.isClosed_of_isOpen H hHo).isClosedEmbedding_subtypeVal.isCompact_preimage KG.2)
  have hσ : IsSigmaRegular (1 : F ≃ₐ[F] F) 1 (g : G) := by
    refine ⟨g, ⟨1, ?_⟩, hg⟩
    have hbase : baseChange F F n (g : G) = g := by
      apply Units.ext
      ext i j
      simp [baseChange_apply_apply]
    rw [cyclicNorm_succ, cyclicNorm_zero, pow_zero, entrywiseAut_one_apply, hbase]
    simp
  have hrefl : entrywiseAut (1 : F ≃ₐ[F] F) n = MulEquiv.refl G :=
    MulEquiv.ext fun x => entrywiseAut_one_apply x
  have hPush : HasLocallyConstantTwistedConjugationPushforward (MulEquiv.refl G) KG.toSubgroup
      (upperTriangularSubgroup n F) (g : G) := by
    have h := locallyConstantTwistedPushforward_of_compactSubmersion F F 1 1 n
      HarmonicAnalysis.compactSubmersionPushforward KG (g : G) (one_pow 1) hσ
    rw [hrefl] at h
    exact h
  have hPushH := hasLocallyConstantPushforward_subgroupComap H hHo KG hKH
    (upperTriangularSubgroup n F) g hPush
  let _ : MeasurableSpace KH := borel KH
  have _ : BorelSpace KH := ⟨rfl⟩
  have hconst := conjugationAverage_eventuallyEq_of_pushforward (MulEquiv.refl H) KH ρ hρ.1
    (1 : Module.End ℂ V) continuous_id (fun _ => rfl) hirr (determinantPreimageCartanSet n N ϖ)
    (determinantPreimage_cartanCoverage n N hN hϖ)
    (determinantPreimage_cartanContraction n N hN hϖ) g hPushH
  obtain ⟨c, hc⟩ := exists_hasTwistedCharacterValue_of_eventuallyEq ρ KH hρ 1 g hconst
  exact ⟨c, (hasTwistedCharacterValue_one_iff ρ hρ g c).1 hc⟩

end RegularValues

end Langlands.BaseChange
