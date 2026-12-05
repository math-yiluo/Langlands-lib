import Langlands.Representation.NormalizedIntertwining.UnnormalizedQuotientMeasure
import Langlands.Representation.NormalizedIntertwining.UnnormalizedMinorBound
import Langlands.Representation.NormalizedIntertwining.UnnormalizedLeviScheme
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.Representation.Plancherel.CompactIntertwiningQuotientDecay

/-!
# Spherical majorants for the standard intertwining integral of `GL_N`

The representatives `w_σ⁻¹ n w_σ` (`n ∈ N_σ`) of the quotient `(U ∩ U') \ U'` are lower
unipotent, and the spherical functions of exponent characters satisfying the
Gindikin–Karpelevich root condition are integrable for the inversion measure. See the paired
Markdown.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Geometric Aubert.General
open Langlands.GeneralLinear.PositiveSpherical Langlands.GeneralLinear.IwasawaMinor
open Langlands.Plancherel

universe uF

section Spherical

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance decayFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance decayFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance decayFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance decayFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance decayFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance decayFieldSecondCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier
local instance decayGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance decayGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

/-- The chosen uniformizer of `F`, as a unit. -/
def uniformizerUnit : F.Carrierˣ :=
  Units.mk0 (LocalField.uniformizer F.Carrier) (LocalField.uniformizer_ne_zero F.Carrier)

theorem ord_uniformizerUnit :
    FML.ord F.Carrier ((uniformizerUnit F : F.Carrierˣ) : F.Carrier) = 1 :=
  LocalField.ord_uniformizer F.Carrier

/-- `GL_{m+1}(O_F)` in the two forms used by the Library. -/
theorem mem_maximalCompact_of_mem_compactOpen {m : ℕ} {g : GeneralLinear (m + 1) F.Carrier}
    (hg : g ∈ compactOpen F (m + 1)) :
    g ∈ PositiveSpherical.maximalCompact F.Carrier m := by
  rw [Conductor.mem_integralSubgroup]
  exact (GeneralLinearGroup.mem_integralSubgroup _ _ _).mp hg

/-- The Tits sign matrix is a diagonal matrix of units of valuation one. -/
theorem titsSign_eq_diagonalUnits {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    titsSign F τ = Iwasawa.diagonalUnits fun j => (-1 : F.Carrierˣ) ^ titsExponent τ j := by
  apply Units.ext
  rw [Iwasawa.diagonalUnits_val]
  change Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent τ j) = _
  congr 1

theorem valuation_neg_one_pow (k : ℕ) :
    ValuativeRel.valuation F.Carrier (((-1 : F.Carrierˣ) ^ k : F.Carrierˣ) : F.Carrier) = 1 := by
  simp

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))

theorem inversionSection_val (n : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) :
    ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) =
      (weylRepresentative (F := F) B σ)⁻¹ * n.val * weylRepresentative (F := F) B σ := by
  change (weylRepresentative (F := F) B σ)⁻¹ * n.val * (weylRepresentative (F := F) B σ)⁻¹⁻¹ = _
  rw [inv_inv]

/-- The representatives `w_σ⁻¹ n w_σ` vanish above the diagonal. -/
theorem inversionSection_apply_of_lt (n : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹))
    {a b : Fin (m + 1)} (hab : a < b) :
    ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) a b =
      0 := by
  rw [inversionSection_val, weylRepresentative_inv_conj_entry]
  have hn := (mem_inversionUnipotent_iff.mp n.2).2
  rw [hn _ _ (by simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using hab), mul_zero,
    zero_mul]

/-- The representatives `w_σ⁻¹ n w_σ` have unit diagonal. -/
theorem inversionSection_apply_self (n : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹))
    (a : Fin (m + 1)) :
    ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) a a =
      1 := by
  rw [inversionSection_val, weylRepresentative_inv_conj_entry]
  have hn := (mem_inversionUnipotent_iff.mp n.2).1
  have h1 : (n.val : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier)
      (B.blockPermutation σ⁻¹ a) (B.blockPermutation σ⁻¹ a) = 1 := hn.2 _
  rw [h1, mul_one, titsSignEntry_mul_self]

/-- The spherical function at `w_σ⁻¹ n w_σ` is its value at `τ⁻¹ n`, the integrand of the
positive intertwining integral. -/
theorem spherical_inversionSection (χ : ExponentCharacter m)
    (n : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) :
    spherical (ord_uniformizerUnit F) χ
        ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) =
      spherical (ord_uniformizerUnit F) χ
        ((permutation (m + 1) F.Carrier (B.blockPermutation σ⁻¹))⁻¹ * n.val * 1) := by
  rw [inversionSection_val, mul_one]
  have hw : weylRepresentative (F := F) B σ =
      permutation (m + 1) F.Carrier (B.blockPermutation σ⁻¹) *
        titsSign F (B.blockPermutation σ⁻¹) :=
    rfl
  have e : (weylRepresentative (F := F) B σ)⁻¹ * n.val * weylRepresentative (F := F) B σ =
      (Iwasawa.diagonalUnits (fun j => (-1 : F.Carrierˣ) ^ titsExponent
          (B.blockPermutation σ⁻¹) j))⁻¹ *
        ((permutation (m + 1) F.Carrier (B.blockPermutation σ⁻¹))⁻¹ * n.val) *
          weylRepresentative (F := F) B σ := by
    rw [← titsSign_eq_diagonalUnits, hw]
    group
  rw [e, spherical_mul_integral _ _ _ (mem_maximalCompact_of_mem_compactOpen F
      (weylRepresentative_mem_compactOpen F B σ)), ← map_inv,
    spherical_diagonalUnits_mul _ _ (fun j => by rw [Pi.inv_apply, Units.val_inv_eq_inv_val,
      map_inv₀, valuation_neg_one_pow, inv_one])]

/-- **Integrability of the spherical majorant.** Under the Gindikin–Karpelevich root condition
for `τ = B.blockPermutation σ⁻¹`, the spherical function evaluated at the representatives
`w_σ⁻¹ n w_σ` is integrable for the inversion measure. -/
theorem integrable_spherical_inversionSection [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (χ : ExponentCharacter m)
    (hχ : RootCondition F.Carrier (B.blockPermutation σ⁻¹) χ) :
    letI : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
    Integrable (fun q => (spherical (ord_uniformizerUnit F) χ
        ((inversionSection F B σ ((inversionQuotientChart F B σ).symm q) :
          targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier)).toReal)
      (inversionMeasure F.canonicalTopologicalData B μ σ) := by
  let _ : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
  have _ : BorelSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩
  let _ : MeasurableSpace (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) := borel _
  have _ : BorelSpace (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) := ⟨rfl⟩
  rw [inversionMeasure_eq_map F B σ μ,
    (inversionQuotientChart F B σ).measurableEmbedding.integrable_map_iff,
    (inversionCoordinates (B.blockPermutation σ⁻¹)).symm.measurableEmbedding.integrable_map_iff]
  have hfun : ((fun q => (spherical (ord_uniformizerUnit F) χ
        ((inversionSection F B σ ((inversionQuotientChart F B σ).symm q) :
          targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier)).toReal) ∘
        (inversionQuotientChart F B σ)) ∘ (inversionCoordinates (B.blockPermutation σ⁻¹)).symm =
      fun X => (spherical (ord_uniformizerUnit F) χ
        ((permutation (m + 1) F.Carrier (B.blockPermutation σ⁻¹))⁻¹ *
          ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm X).val * 1)).toReal := by
    funext X
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    rw [spherical_inversionSection]
  rw [hfun]
  refine integrable_toReal_of_lintegral_ne_top ?_ ?_
  · refine ((continuous_spherical _ χ).comp ?_).measurable.aemeasurable
    exact ((continuous_const.mul (continuous_subtype_val.comp
      (inversionCoordinates (B.blockPermutation σ⁻¹)).symm.continuous)).mul continuous_const)
  · exact (intertwining_spherical_lt_top (ord_uniformizerUnit F) μ _ hχ 1).ne

/-! ### The weight at the Levi component of a representative -/

/-- The residue-normalized `GL` norm `max(|g_ij|, |(g⁻¹)_ij|)`. -/
def residueGLNorm (g : GeneralLinear (m + 1) F.Carrier) : ℝ :=
  letI := (LocalField.residueNormalizedAbsoluteValue F.Carrier).toNormedField
  HarishChandraSchwartz.glNorm g

theorem residueGLNorm_nonneg (g : GeneralLinear (m + 1) F.Carrier) : 0 ≤ residueGLNorm F g := by
  let := (LocalField.residueNormalizedAbsoluteValue F.Carrier).toNormedField
  exact HarishChandraSchwartz.glNorm_nonneg g

theorem residueGLNorm_mul_le (g h : GeneralLinear (m + 1) F.Carrier) :
    residueGLNorm F (g * h) ≤ residueGLNorm F g * residueGLNorm F h := by
  let := (LocalField.residueNormalizedAbsoluteValue F.Carrier).toNormedField
  let : IsUltrametricDist F.Carrier :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (LocalField.residueNormalizedAbsoluteValue_add_le_max F.Carrier)
  exact HarishChandraSchwartz.glNorm_mul_le g h

theorem abv_apply_le_one_of_mem_compactOpen {n : ℕ} {g : GeneralLinear n F.Carrier}
    (hg : g ∈ compactOpen F n) (i j : Fin n) :
    LocalField.residueNormalizedAbsoluteValue F.Carrier
      ((g : Matrix (Fin n) (Fin n) F.Carrier) i j) ≤ 1 :=
  BaseChange.residueNormalizedAbsoluteValue_le_one_of_mem_integer
    (((GeneralLinearGroup.mem_integralSubgroup _ _ _).mp hg).1 i j)

theorem residueGLNorm_le_one_of_mem_compactOpen {g : GeneralLinear (m + 1) F.Carrier}
    (hg : g ∈ compactOpen F (m + 1)) : residueGLNorm F g ≤ 1 := by
  let := (LocalField.residueNormalizedAbsoluteValue F.Carrier).toNormedField
  exact HarishChandraSchwartz.glNorm_le (fun i j => abv_apply_le_one_of_mem_compactOpen F hg i j)
    (fun i j => abv_apply_le_one_of_mem_compactOpen F (inv_mem hg) i j)

/-- The entries of the Levi projection on the diagonal blocks. -/
theorem projection_apply_index (q : B.parabolic F.Carrier) (i : Fin B.length)
    (a b : Fin (B.size i)) :
    (((B.generalSemidirectDecomposition.projection q : B.leviSubgroup F.Carrier) :
        GeneralLinear (m + 1) F.Carrier) : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier)
        (B.index i a) (B.index i b) =
      (q : GeneralLinear (m + 1) F.Carrier) (B.index i a) (B.index i b) := by
  rw [B.generalSemidirectDecomposition_projection]
  exact (B.leviEmbedding_apply_same F.Carrier _ i a b).trans (B.leviProjection_apply F.Carrier q i a b)

/-- The entries of the Levi projection off the diagonal blocks vanish. -/
theorem projection_apply_index_ne (q : B.parabolic F.Carrier) {i j : Fin B.length}
    (a : Fin (B.size i)) (b : Fin (B.size j)) (hij : i ≠ j) :
    (((B.generalSemidirectDecomposition.projection q : B.leviSubgroup F.Carrier) :
        GeneralLinear (m + 1) F.Carrier) : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier)
        (B.index i a) (B.index j b) = 0 := by
  rw [B.generalSemidirectDecomposition_projection]
  exact B.leviEmbedding_apply_ne F.Carrier _ a b hij

/-- Every entry of the Levi projection is bounded by the corresponding entry of `q`. -/
theorem abv_projection_apply_le (q : B.parabolic F.Carrier) (x y : Fin (m + 1)) :
    LocalField.residueNormalizedAbsoluteValue F.Carrier
        ((((B.generalSemidirectDecomposition.projection q : B.leviSubgroup F.Carrier) :
          GeneralLinear (m + 1) F.Carrier) : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier) x y) ≤
      LocalField.residueNormalizedAbsoluteValue F.Carrier
        ((q : GeneralLinear (m + 1) F.Carrier) x y) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
  change LocalField.residueNormalizedAbsoluteValue F.Carrier
      ((((B.generalSemidirectDecomposition.projection q : B.leviSubgroup F.Carrier) :
        GeneralLinear (m + 1) F.Carrier) : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier)
        (B.index i a) (B.index j b)) ≤
    LocalField.residueNormalizedAbsoluteValue F.Carrier
      ((q : GeneralLinear (m + 1) F.Carrier) (B.index i a) (B.index j b))
  by_cases hij : i = j
  · subst hij
    rw [projection_apply_index]
  · rw [projection_apply_index_ne F B q a b hij, map_zero]
    exact AbsoluteValue.nonneg _ _

/-- The norm of the Levi projection is at most the norm of the parabolic element. -/
theorem residueGLNorm_projection_le (q : B.parabolic F.Carrier) :
    residueGLNorm F ((B.generalSemidirectDecomposition.projection q : B.leviSubgroup F.Carrier) :
      GeneralLinear (m + 1) F.Carrier) ≤ residueGLNorm F (q : GeneralLinear (m + 1) F.Carrier) := by
  let := (LocalField.residueNormalizedAbsoluteValue F.Carrier).toNormedField
  have hinv : (((B.generalSemidirectDecomposition.projection q : B.leviSubgroup F.Carrier) :
      GeneralLinear (m + 1) F.Carrier))⁻¹ =
      ((B.generalSemidirectDecomposition.projection q⁻¹ : B.leviSubgroup F.Carrier) :
        GeneralLinear (m + 1) F.Carrier) := by
    rw [map_inv]
    rfl
  refine HarishChandraSchwartz.glNorm_le (fun x y => ?_) (fun x y => ?_)
  · exact (abv_projection_apply_le F B q x y).trans
      (HarishChandraSchwartz.norm_le_glNorm (q : GeneralLinear (m + 1) F.Carrier) x y)
  · rw [hinv]
    exact (abv_projection_apply_le F B q⁻¹ x y).trans
      (HarishChandraSchwartz.norm_inv_le_glNorm (q : GeneralLinear (m + 1) F.Carrier) x y)

/-- The diagonal torus inside the block Levi subgroup. -/
def torusLevi : (Fin (m + 1) → F.Carrierˣ) →* B.leviSubgroup F.Carrier :=
  (Iwasawa.diagonalUnits (F := F.Carrier)).codRestrict (B.leviSubgroup F.Carrier) fun d =>
    B.mem_leviSubgroup_of_apply_eq_zero fun x z hxz => by
      have hne : x ≠ z := fun h => hxz (congrArg B.coordinateBlock h)
      rw [Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_ne _ hne]

theorem torusLevi_val (d : Fin (m + 1) → F.Carrierˣ) :
    ((torusLevi F B d : B.leviSubgroup F.Carrier) : GeneralLinear (m + 1) F.Carrier) =
      Iwasawa.diagonalUnits d :=
  rfl

theorem mem_compactOpen_of_mem_maximalCompact {g : GeneralLinear (m + 1) F.Carrier}
    (hg : g ∈ PositiveSpherical.maximalCompact F.Carrier m) : g ∈ compactOpen F (m + 1) := by
  change g ∈ GeneralLinearGroup.integralSubgroup (Fin (m + 1)) _
  rw [GeneralLinearGroup.mem_integralSubgroup]
  exact (Conductor.mem_integralSubgroup _ _ g).mp hg

/-- The block determinants of the Levi projection are those of the diagonal blocks of `q`. -/
theorem blockDeterminants_projection_val (q : B.parabolic F.Carrier) (i : Fin B.length) :
    ((blockDeterminants F B (B.generalSemidirectDecomposition.projection q) i : F.Carrierˣ) :
      F.Carrier) =
      Matrix.det (((q : GeneralLinear (m + 1) F.Carrier) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier).submatrix (B.index i) (B.index i)) := by
  rw [blockDeterminants_apply]
  congr 1
  ext a b
  exact projection_apply_index F B q i a b

/-- The Levi projection of an upper unipotent element lies in the common norm kernel. -/
theorem projection_mem_commonNormKernel_of_upperUnipotent (q : B.parabolic F.Carrier)
    (hq : (q : GeneralLinear (m + 1) F.Carrier) ∈ upperUnipotent (m + 1) F.Carrier) :
    B.generalSemidirectDecomposition.projection q ∈ commonNormKernel (leviNorms F B) := by
  rw [mem_commonNormKernel_leviNorms]
  intro i
  have h1 : blockDeterminants F B (B.generalSemidirectDecomposition.projection q) i = 1 := by
    apply Units.ext
    rw [blockDeterminants_projection_val, Units.val_one, Matrix.det_of_isUpperTriangular]
    · exact Finset.prod_eq_one fun a _ => by rw [Matrix.submatrix_apply]; exact hq.2 _
    · intro a b hab
      exact hq.1 ((index_strictMono B i) hab)
  rw [h1, map_one]

/-- For `q` integral, the block determinants of its Levi projection have absolute value at
most one. -/
theorem normalizedAbsUnits_blockDeterminants_projection_le_one (q : B.parabolic F.Carrier)
    (hq : (q : GeneralLinear (m + 1) F.Carrier) ∈ compactOpen F (m + 1)) (i : Fin B.length) :
    ((F.canonicalTopologicalData.normalizedAbsUnits
      (blockDeterminants F B (B.generalSemidirectDecomposition.projection q) i) : ℝ≥0) : ℝ) ≤ 1 := by
  rw [PadicField.TopologicalData.normalizedAbsUnits_coe,
    ← F.canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs,
    blockDeterminants_projection_val]
  exact BaseChange.abs_det_le_one fun a b => abv_apply_le_one_of_mem_compactOpen F hq _ _

/-- The Levi projection of an integral element of the parabolic lies in the common norm
kernel. -/
theorem projection_mem_commonNormKernel_of_mem_compactOpen (q : B.parabolic F.Carrier)
    (hq : (q : GeneralLinear (m + 1) F.Carrier) ∈ compactOpen F (m + 1)) :
    B.generalSemidirectDecomposition.projection q ∈ commonNormKernel (leviNorms F B) := by
  rw [mem_commonNormKernel_leviNorms]
  intro i
  have h1 := normalizedAbsUnits_blockDeterminants_projection_le_one F B q hq i
  have hqi : ((q⁻¹ : B.parabolic F.Carrier) : GeneralLinear (m + 1) F.Carrier) ∈
      compactOpen F (m + 1) := by
    rw [Subgroup.coe_inv]
    exact inv_mem hq
  have h2 := normalizedAbsUnits_blockDeterminants_projection_le_one F B q⁻¹ hqi i
  rw [map_inv B.generalSemidirectDecomposition.projection, map_inv (blockDeterminants F B),
    Pi.inv_apply, map_inv F.canonicalTopologicalData.normalizedAbsUnits] at h2
  set x := F.canonicalTopologicalData.normalizedAbsUnits
    (blockDeterminants F B (B.generalSemidirectDecomposition.projection q) i)
  have hmul : ((x : ℝ≥0) : ℝ) * (((x⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) = 1 := by
    rw [← NNReal.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, NNReal.coe_one]
  have hx0 : 0 ≤ ((x : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  apply Units.ext
  apply NNReal.eq
  rw [Units.val_one, NNReal.coe_one]
  refine le_antisymm h1 ?_
  calc (1 : ℝ) = ((x : ℝ≥0) : ℝ) * (((x⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) := hmul.symm
    _ ≤ ((x : ℝ≥0) : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 hx0
    _ = ((x : ℝ≥0) : ℝ) := mul_one _

/-- The half modulus `δ_P^{1/2}` of the block parabolic is trivial on the common norm kernel. -/
theorem closedHalfCharacter_eq_one_of_mem_commonNormKernel {x : B.leviSubgroup F.Carrier}
    (hx : x ∈ commonNormKernel (leviNorms F B)) :
    HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
      (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
      B.generalSemidirectDecomposition.levi_le_normalizer x = 1 := by
  have hM := B.generalLeviModulus_eq (F.canonicalTopologicalData.leviModulus B)
    (Parabolic.generalLinearModulusCompatibility F F.canonicalTopologicalData B)
  have hu : HaarModulus.closedRestrictCharacter (B.unipotentSubgroup F.Carrier)
      (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
      B.generalSemidirectDecomposition.levi_le_normalizer x = 1 := by
    rw [hM, MonoidHom.comp_apply]
    apply F.canonicalTopologicalData.normOneLevi_le_ker_leviModulus B
    rw [PadicField.TopologicalData.mem_normOneLevi]
    intro i
    exact (mem_commonNormKernel_leviNorms F B x).mp hx i
  simp only [HaarModulus.closedHalfCharacter, Jacquet.complexCharacter,
    Jacquet.positiveHalfCharacter, MonoidHom.comp_apply, hu, map_one]

/-- `m ↦ |δ_P^{1/2}(m) χ(m)|`, a positive character of the block Levi. -/
def omegaLevi (χ : unramifiedCharacters (leviNorms F B)) :
    B.leviSubgroup F.Carrier →* ℝ≥0ˣ :=
  (Units.map (nnnormHom : ℂ →*₀ ℝ≥0).toMonoidHom).comp
    (HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
      (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
      B.generalSemidirectDecomposition.levi_le_normalizer * χ.val.toMonoidHom)

theorem omegaLevi_apply (χ : unramifiedCharacters (leviNorms F B))
    (x : B.leviSubgroup F.Carrier) :
    (((omegaLevi F B χ x : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      ‖((HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
        (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        B.generalSemidirectDecomposition.levi_le_normalizer x : ℂˣ) : ℂ)‖ *
        ‖((χ.val x : ℂˣ) : ℂ)‖ := by
  simp only [omegaLevi, MonoidHom.comp_apply, Units.coe_map, MonoidHom.mul_apply, Units.val_mul]
  show ((‖(_ : ℂ) * (_ : ℂ)‖₊ : ℝ≥0) : ℝ) = _
  rw [nnnorm_mul, NNReal.coe_mul, coe_nnnorm, coe_nnnorm]
  rfl

theorem omegaLevi_eq_one_of_mem (χ : unramifiedCharacters (leviNorms F B))
    {x : B.leviSubgroup F.Carrier} (hx : x ∈ commonNormKernel (leviNorms F B)) :
    omegaLevi F B χ x = 1 := by
  have hχ : χ.val.toMonoidHom x = 1 := χ.2 hx
  simp only [omegaLevi, MonoidHom.comp_apply, MonoidHom.mul_apply,
    closedHalfCharacter_eq_one_of_mem_commonNormKernel F B hx, hχ, mul_one, map_one]

/-- **The weight at the Levi component.** If `q κ = u ϖ^λ k` with `κ, k` integral and `u`
upper unipotent, then `|δ_P^{1/2} χ|` at the Levi projection of `q` is its value at `ϖ^λ`. -/
theorem omegaLevi_projection_eq (χ : unramifiedCharacters (leviNorms F B))
    {q : B.parabolic F.Carrier} {κ u k : GeneralLinear (m + 1) F.Carrier}
    (hκ : κ ∈ compactOpen F (m + 1)) (hu : u ∈ upperUnipotent (m + 1) F.Carrier)
    (hk : k ∈ compactOpen F (m + 1)) {π : F.Carrierˣ} {lam : Fin (m + 1) → ℤ}
    (hfac : (q : GeneralLinear (m + 1) F.Carrier) * κ = u * Iwasawa.torus π lam * k) :
    omegaLevi F B χ (B.generalSemidirectDecomposition.projection q) =
      omegaLevi F B χ (torusLevi F B fun a => π ^ lam a) := by
  have huP : u ∈ B.parabolic F.Carrier :=
    B.mem_parabolic_of_isUpperTriangular u fun i j h => hu.1 h
  let tP : B.parabolic F.Carrier :=
    ⟨(torusLevi F B fun a => π ^ lam a : B.leviSubgroup F.Carrier),
      B.generalSemidirectDecomposition.levi_le (torusLevi F B fun a => π ^ lam a).2⟩
  let uP : B.parabolic F.Carrier := ⟨u, huP⟩
  let cP : B.parabolic F.Carrier := (uP * tP)⁻¹ * q
  have hc : ((cP : B.parabolic F.Carrier) : GeneralLinear (m + 1) F.Carrier) = k * κ⁻¹ := by
    change (u * Iwasawa.torus π lam)⁻¹ * (q : GeneralLinear (m + 1) F.Carrier) = k * κ⁻¹
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hfac, mul_inv_cancel_right]
  have hcK : ((cP : B.parabolic F.Carrier) : GeneralLinear (m + 1) F.Carrier) ∈
      compactOpen F (m + 1) := by
    rw [hc]
    exact mul_mem hk (inv_mem hκ)
  have hq : q = uP * tP * cP := by
    simp only [cP, mul_inv_cancel_left]
  rw [hq, map_mul, map_mul, map_mul, map_mul,
    omegaLevi_eq_one_of_mem F B χ (projection_mem_commonNormKernel_of_upperUnipotent F B uP hu),
    omegaLevi_eq_one_of_mem F B χ (projection_mem_commonNormKernel_of_mem_compactOpen F B cP hcK),
    one_mul, mul_one]
  congr 1
  exact B.generalSemidirectDecomposition.projection_levi (torusLevi F B fun a => π ^ lam a)

/-- **The weight bound.** Let `ξ ≤ ‖·‖^D` on the Levi. For a representative
`n̄ = w_σ⁻¹ n w_σ = p κ` with `p` in the parabolic and `κ` integral,
`|δ_P^{1/2} χ| ξ` at the Levi projection of `p` is at most the spherical function of the
comparison character `λ ↦ ∏_i β_i ^ (-S_i(λ))` at `n̄` if
`β_i ≥ Q ^ ((m + 1) D) (ω_i / ω_{i-1})⁻¹` for every `i`. Here `Q` is the residue field
cardinality, `ω_i` is `|δ_P^{1/2} χ|` at the diagonal uniformizer in position `i`, and
`ω_{-1} = 1`. -/
theorem weight_le_spherical (χ : unramifiedCharacters (leviNorms F B))
    (ξ : B.leviSubgroup F.Carrier → ℝ) (D : ℕ)
    (hξ : ∀ x, ξ x ≤ residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D)
    (n : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) (q : B.parabolic F.Carrier)
    (κ : compactOpen F (m + 1))
    (hfac : ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) =
      (q : GeneralLinear (m + 1) F.Carrier) * (κ : GeneralLinear (m + 1) F.Carrier))
    (β : Fin (m + 1) → ℝ≥0ˣ)
    (hβ : ∀ i, (((increment (fun a => omegaLevi F B χ
      (torusLevi F B (Pi.mulSingle a (uniformizerUnit F)))) i)⁻¹ *
        residueUnit F.Carrier ^ ((m + 1) * D) : ℝ≥0ˣ) : ℝ≥0) ≤ (β i : ℝ≥0)) :
    ‖((HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
        (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        B.generalSemidirectDecomposition.levi_le_normalizer
        (B.generalSemidirectDecomposition.projection q) : ℂˣ) : ℂ)‖ *
      (‖((χ.val (B.generalSemidirectDecomposition.projection q) : ℂˣ) : ℂ)‖ *
        ξ (B.generalSemidirectDecomposition.projection q)) ≤
      (spherical (ord_uniformizerUnit F) (sphericalChar β)
        ((inversionSection F B σ n : targetRadical F B σ) :
          GeneralLinear (m + 1) F.Carrier)).toReal := by
  set nbar : GeneralLinear (m + 1) F.Carrier :=
    ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier)
    with hnbar
  let hϖ := isUniformizingElement_of_ord_eq_one (ord_uniformizerUnit F)
  obtain ⟨u, hu, k, hk, hn⟩ := Iwasawa.exists_eq_exponent hϖ nbar
  have hkK : k ∈ compactOpen F (m + 1) := mem_compactOpen_of_mem_maximalCompact F hk
  have hlow : ∀ a b : Fin (m + 1), a < b →
      (nbar : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier) a b = 0 :=
    fun a b h => inversionSection_apply_of_lt F B σ n h
  have hdiag : ∀ a, (nbar : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier) a a = 1 :=
    inversionSection_apply_self F B σ n
  set lam := Iwasawa.exponent hϖ nbar with hlam
  have hfac' : (q : GeneralLinear (m + 1) F.Carrier) * (κ : GeneralLinear (m + 1) F.Carrier) =
      u * Iwasawa.torus (uniformizerUnit F) lam * k := by
    rw [← hfac]
    exact hn
  have hω := omegaLevi_projection_eq F B χ κ.2 hu hkK hfac'
  have hmaj := map_torus_mul_prod_tailHeight_le (ord_uniformizerUnit F) hlow hdiag hu hk hn
    ((omegaLevi F B χ).comp (torusLevi F B)) ((m + 1) * D) β hβ
  have hglue := (omegaLevi_apply F B χ (B.generalSemidirectDecomposition.projection q)).symm
  have hqn : (q : GeneralLinear (m + 1) F.Carrier) =
      nbar * (κ : GeneralLinear (m + 1) F.Carrier)⁻¹ := by
    rw [hfac, mul_inv_cancel_right]
  have hnorm : residueGLNorm F ((B.generalSemidirectDecomposition.projection q :
      B.leviSubgroup F.Carrier) : GeneralLinear (m + 1) F.Carrier) ≤ residueGLNorm F nbar := by
    refine (residueGLNorm_projection_le F B q).trans ?_
    rw [hqn]
    refine (residueGLNorm_mul_le F _ _).trans ?_
    calc residueGLNorm F nbar * residueGLNorm F (κ : GeneralLinear (m + 1) F.Carrier)⁻¹ ≤
          residueGLNorm F nbar * 1 :=
        mul_le_mul_of_nonneg_left (residueGLNorm_le_one_of_mem_compactOpen F (inv_mem κ.2))
          (residueGLNorm_nonneg F _)
      _ = residueGLNorm F nbar := mul_one _
  have hnbar : residueGLNorm F nbar ≤ (∏ i, tailHeight (uniformizerUnit F) lam i) ^ (m + 1) :=
    glNorm_le_prod_tailHeight hlow hdiag hu hk hn
  have hω0 : 0 ≤ (((omegaLevi F B χ (B.generalSemidirectDecomposition.projection q) : ℝ≥0ˣ) :
      ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  calc _ = (((omegaLevi F B χ (B.generalSemidirectDecomposition.projection q) : ℝ≥0ˣ) :
          ℝ≥0) : ℝ) * ξ (B.generalSemidirectDecomposition.projection q) := by
        rw [← mul_assoc, hglue]
    _ ≤ (((omegaLevi F B χ (B.generalSemidirectDecomposition.projection q) : ℝ≥0ˣ) :
          ℝ≥0) : ℝ) * ((∏ i, tailHeight (uniformizerUnit F) lam i) ^ (m + 1)) ^ D := by
        refine mul_le_mul_of_nonneg_left ((hξ _).trans ?_) hω0
        exact pow_le_pow_left₀ (residueGLNorm_nonneg F _) (hnorm.trans hnbar) D
    _ = ((((omegaLevi F B χ).comp (torusLevi F B) (fun a => uniformizerUnit F ^ lam a) :
          ℝ≥0ˣ) : ℝ≥0) : ℝ) * (∏ i, tailHeight (uniformizerUnit F) lam i) ^ ((m + 1) * D) := by
        rw [hω, ← pow_mul]
        rfl
    _ ≤ _ := hmaj
    _ = _ := by
        unfold spherical
        rw [ENNReal.coe_toReal]

/-! ### The decay region and local decay -/

/-- `|δ_P^{1/2} χ|` at the diagonal uniformizer `ϖ_a`. -/
def omegaUnif (χ : unramifiedCharacters (leviNorms F B)) (a : Fin (m + 1)) : ℝ≥0ˣ :=
  omegaLevi F B χ (torusLevi F B (Pi.mulSingle a (uniformizerUnit F)))

/-- The unit `2`. -/
def twoUnit : ℝ≥0ˣ := Units.mk0 2 two_ne_zero

/-- The comparison exponents `β_k = 2 q^E (ω_k / ω_{k-1})⁻¹` attached to `χ`. -/
def betaChar (E : ℕ) (χ : unramifiedCharacters (leviNorms F B)) (k : Fin (m + 1)) : ℝ≥0ˣ :=
  (increment (omegaUnif F B χ) k)⁻¹ * (residueUnit F.Carrier ^ E * twoUnit)

/-- The region of characters whose comparison character satisfies the Gindikin–Karpelevich
root condition for `τ = B.blockPermutation σ⁻¹`. -/
def decayRegion (E : ℕ) : Set (unramifiedCharacters (leviNorms F B)) :=
  {χ | RootCondition F.Carrier (B.blockPermutation σ⁻¹) (sphericalChar (betaChar F B E χ))}

/-- The representative `q ↦ w_σ⁻¹ n w_σ` of a quotient point, `n` read in the chart. -/
def decayRep (q : Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) : targetRadical F B σ :=
  inversionSection F B σ ((inversionQuotientChart F B σ).symm q)

theorem decayRep_spec (q : Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) :
    Quotient.mk _ (decayRep F B σ q) = q := by
  rw [decayRep, ← inversionQuotientChart_apply, Homeomorph.apply_symm_apply]

/-- The spherical majorant attached to `χ₀`. -/
def decayMajorant (E : ℕ) (χ₀ : unramifiedCharacters (leviNorms F B))
    (q : Plancherel.StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) : ℝ :=
  (spherical (ord_uniformizerUnit F) (sphericalChar (betaChar F B E χ₀))
    ((decayRep F B σ q : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier)).toReal

theorem integrable_decayMajorant [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (E : ℕ)
    {χ₀ : unramifiedCharacters (leviNorms F B)} (hχ₀ : χ₀ ∈ decayRegion F B σ E) :
    letI : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
    Integrable (decayMajorant F B σ E χ₀) (inversionMeasure F.canonicalTopologicalData B μ σ) :=
  integrable_spherical_inversionSection F B σ μ _ hχ₀

/-- The real value of `|δ_P^{1/2} χ|` at `ϖ_a` depends continuously on `χ`. -/
theorem continuous_omegaUnif (a : Fin (m + 1)) :
    Continuous fun χ : unramifiedCharacters (leviNorms F B) =>
      (((omegaUnif F B χ a : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  simp only [omegaUnif, omegaLevi_apply]
  refine continuous_const.mul (continuous_norm.comp (Units.continuous_val.comp ?_))
  exact (continuous_eval_const _).comp continuous_subtype_val

theorem omegaUnif_pos (χ : unramifiedCharacters (leviNorms F B)) (a : Fin (m + 1)) :
    0 < (((omegaUnif F B χ a : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (Units.zero_lt _)

/-- The real values of the shifted sequence `n ↦ ω_{n-1}` (with `ω_{-1} = 1`). -/
theorem continuous_shifted_omegaUnif (n : ℕ) :
    Continuous fun χ : unramifiedCharacters (leviNorms F B) =>
      (((shifted (omegaUnif F B χ) n : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  cases n with
  | zero => exact continuous_const
  | succ n =>
    by_cases h : n < m + 1
    · simp only [shifted, h, ↓reduceDIte]
      exact continuous_omegaUnif F B ⟨n, h⟩
    · simp only [shifted, h, ↓reduceDIte]
      exact continuous_const

theorem shifted_pos (χ : unramifiedCharacters (leviNorms F B)) (n : ℕ) :
    0 < (((shifted (omegaUnif F B χ) n : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (Units.zero_lt _)

/-- The real value of the inverse increment `ω_{k-1} / ω_k`. -/
theorem increment_inv_val (χ : unramifiedCharacters (leviNorms F B)) (k : Fin (m + 1)) :
    ((((increment (omegaUnif F B χ) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      (((shifted (omegaUnif F B χ) k.val : ℝ≥0ˣ) : ℝ≥0) : ℝ) /
        (((shifted (omegaUnif F B χ) (k.val + 1) : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  rw [increment, inv_div, Units.val_div_eq_div_val, NNReal.coe_div]

theorem continuous_increment_inv (k : Fin (m + 1)) :
    Continuous fun χ : unramifiedCharacters (leviNorms F B) =>
      ((((increment (omegaUnif F B χ) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  simp only [increment_inv_val]
  exact (continuous_shifted_omegaUnif F B _).div (continuous_shifted_omegaUnif F B _)
    fun χ => (shifted_pos F B χ _).ne'

/-- The root value of the comparison character, as a real number. -/
theorem rootValue_betaChar_val (E : ℕ) (χ : unramifiedCharacters (leviNorms F B))
    {i j : Fin (m + 1)} (hij : i < j) :
    (((rootValue F.Carrier (sphericalChar (betaChar F B E χ)) i j : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      (∏ k, if i < k ∧ k ≤ j then
          ((((increment (omegaUnif F B χ) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) *
            (((residueUnit F.Carrier ^ E * twoUnit : ℝ≥0ˣ) : ℝ≥0) : ℝ) else 1) *
        (((residueUnit F.Carrier ^ ((j.val : ℤ) - (i.val : ℤ)) : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  rw [rootValue_sphericalChar _ hij, Units.val_mul, NNReal.coe_mul, Units.coe_prod,
    NNReal.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs
  · rw [betaChar, Units.val_mul, NNReal.coe_mul]
  · simp

theorem continuous_rootValue_betaChar (E : ℕ) {i j : Fin (m + 1)} (hij : i < j) :
    Continuous fun χ : unramifiedCharacters (leviNorms F B) =>
      (((rootValue F.Carrier (sphericalChar (betaChar F B E χ)) i j : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  simp only [rootValue_betaChar_val F B E _ hij]
  refine Continuous.mul (continuous_finsetProd _ fun k _ => ?_) continuous_const
  split_ifs
  · exact (continuous_increment_inv F B k).mul continuous_const
  · exact continuous_const

/-- The decay region is open. -/
theorem isOpen_decayRegion (E : ℕ) : IsOpen (decayRegion F B σ E) := by
  have h : decayRegion F B σ E = ⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1),
      {χ | i < j → B.blockPermutation σ⁻¹ j < B.blockPermutation σ⁻¹ i →
        (((rootValue F.Carrier (sphericalChar (betaChar F B E χ)) i j : ℝ≥0ˣ) : ℝ≥0) : ℝ) < 1} := by
    ext χ
    simp only [decayRegion, RootCondition, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ =>
      imp_congr_right fun _ => ?_
    rw [← Units.val_lt_val, Units.val_one, ← NNReal.coe_lt_coe, NNReal.coe_one]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · have hset : {χ : unramifiedCharacters (leviNorms F B) | i < j →
        B.blockPermutation σ⁻¹ j < B.blockPermutation σ⁻¹ i →
          (((rootValue F.Carrier (sphericalChar (betaChar F B E χ)) i j : ℝ≥0ˣ) : ℝ≥0) : ℝ) <
            1} =
        {χ | B.blockPermutation σ⁻¹ j < B.blockPermutation σ⁻¹ i →
          (((rootValue F.Carrier (sphericalChar (betaChar F B E χ)) i j : ℝ≥0ˣ) : ℝ≥0) : ℝ) <
            1} := by
      ext χ
      simp only [Set.mem_ofPred_eq, hij, true_implies]
    rw [hset]
    by_cases hτ : B.blockPermutation σ⁻¹ j < B.blockPermutation σ⁻¹ i
    · simp only [hτ, true_implies]
      exact isOpen_lt (continuous_rootValue_betaChar F B E hij) continuous_const
    · simp only [hτ, false_implies, Set.ofPred_true, isOpen_univ]
  · simp only [hij, false_implies, Set.ofPred_true, isOpen_univ]

/-- The neighbourhood of `χ₀` on which the inverse increments at most double. -/
def decayNbhd (χ₀ : unramifiedCharacters (leviNorms F B)) :
    Set (unramifiedCharacters (leviNorms F B)) :=
  {χ | ∀ k : Fin (m + 1), ((((increment (omegaUnif F B χ) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) <
    2 * ((((increment (omegaUnif F B χ₀) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ)}

theorem decayNbhd_mem_nhds (χ₀ : unramifiedCharacters (leviNorms F B)) :
    decayNbhd F B χ₀ ∈ 𝓝 χ₀ := by
  refine IsOpen.mem_nhds ?_ fun k => ?_
  · have h : decayNbhd F B χ₀ = ⋂ k : Fin (m + 1), {χ |
        ((((increment (omegaUnif F B χ) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) <
          2 * ((((increment (omegaUnif F B χ₀) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ)} := by
      ext χ
      simp only [decayNbhd, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (continuous_increment_inv F B k) continuous_const
  · have hpos : 0 < ((((increment (omegaUnif F B χ₀) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (Units.zero_lt _)
    linarith

/-- **Local decay.** For `ξ ≤ ‖·‖^D` and `χ₀` in the decay region for `E = (m + 1) D`, the
weights decay along the representatives against the spherical majorant of `χ₀`, uniformly on a
neighbourhood of `χ₀`. -/
theorem isLocallyUniformQuotientDecayOn_singleton (ξ : B.leviSubgroup F.Carrier → ℝ) (D : ℕ)
    (hξ : ∀ x, ξ x ≤ residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D)
    (χ₀ : unramifiedCharacters (leviNorms F B)) :
    IsLocallyUniformQuotientDecayOn B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (compactOpen F (m + 1)) (leviNorms F B)
      (targetRadical F B σ) (decayRep F B σ) ξ (decayMajorant F B σ ((m + 1) * D) χ₀) {χ₀} := by
  intro χ₁ hχ₁
  rw [Set.mem_singleton_iff] at hχ₁
  subst hχ₁
  refine ⟨decayNbhd F B χ₁, decayNbhd_mem_nhds F B χ₁, 1, fun χ hχ q p κ hfac => ?_⟩
  rw [one_mul]
  refine weight_le_spherical F B σ χ ξ D hξ ((inversionQuotientChart F B σ).symm q) p κ hfac
    (betaChar F B ((m + 1) * D) χ₁) fun i => ?_
  have h := hχ i
  show ((((increment (omegaUnif F B χ) i)⁻¹ * residueUnit F.Carrier ^ ((m + 1) * D) :
    ℝ≥0ˣ) : ℝ≥0)) ≤ (betaChar F B ((m + 1) * D) χ₁ i : ℝ≥0)
  rw [betaChar, ← NNReal.coe_le_coe]
  simp only [Units.val_mul, NNReal.coe_mul]
  have hc : 0 ≤ (((residueUnit F.Carrier ^ ((m + 1) * D) : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
    NNReal.coe_nonneg _
  have h2 : (((twoUnit : ℝ≥0ˣ) : ℝ≥0) : ℝ) = 2 := by
    simp [twoUnit]
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_right h.le hc]

end Spherical


end Langlands.NormalizedIntertwining.Unnormalized
