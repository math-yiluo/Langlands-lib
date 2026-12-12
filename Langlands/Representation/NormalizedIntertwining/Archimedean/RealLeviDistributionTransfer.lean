import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesMapRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDistributionQuotientProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneCharacterBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv
import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationTransfer

/-! Common principal-series distributions for changing a real Levi block realization. -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear BlockShape Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

private local instance (n : ℕ) : MeasurableSpace (unitaryCompact ℝ n) := borel _
private local instance (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

variable {N : ℕ} {B : BlockShape N}

/-- The inducing characters used in the principal series of each block of a real Levi. -/
structure RealLeviCharacters (B : BlockShape N) where
  character : Fin B.length → ℕ → ℝˣ → ℂ
  spec : ∀ i p, Continuous (character i p) ∧ character i p 1 = 1 ∧
    ∀ x y, character i p (x * y) = character i p x * character i p y

namespace RealLeviCharacters

variable (χ : RealLeviCharacters B)

/-- The common singleton inducing data in the ambient Borel. -/
def fineBlocks : Blocks ℝ (singletons N) := fun p =>
  GLOneBlock.characterBlock (GLOneBlock.isSmoothCharacter_real
    (χ.character (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2)
    (χ.spec _ _).1 (χ.spec _ _).2.1 (χ.spec _ _).2.2)

/-- The determinant characters of the refined singleton blocks. -/
def fineCharacter (p : Fin N) : Langlands.GeneralLinear 1 ℝ →* ℂˣ :=
  detCharacterHom _ (χ.character (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2)
    (χ.spec _ _).2.1 (χ.spec _ _).2.2

theorem fineBlocks_space (p : Fin N) : (χ.fineBlocks p).space = Submodule.span ℂ
    {fun g : Langlands.GeneralLinear 1 ℝ =>
      χ.character (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2 (Matrix.GeneralLinearGroup.det g)} := rfl

theorem fineCharacter_mem (p : Fin N) : (fun g => (χ.fineCharacter p g : ℂ)) ∈ (χ.fineBlocks p).space :=
  Submodule.subset_span rfl

theorem fineCharacter_apply (p : Fin N) (v : (χ.fineBlocks p).KFinite) (g : Langlands.GeneralLinear 1 ℝ) :
    v.val g = (χ.fineCharacter p g : ℂ) * v.val 1 :=
  GLOneBlock.characterBlock_apply _ v g

theorem fineBlocks_admissible (p : Fin N) : (χ.fineBlocks p).IsIrreducibleAdmissible :=
  GLOneBlock.isIrreducibleAdmissible_characterBlock _

theorem fineCharacter_index_apply (i : Fin B.length) (p : Fin (B.size i)) (x : ℝˣ) :
    (χ.fineCharacter (B.index i p) (GeneralLinear.scalar x) : ℂ) = χ.character i p x := by
  have hd : Matrix.GeneralLinearGroup.det
      (GeneralLinear.scalar (n := 1) x : Langlands.GeneralLinear 1 ℝ) = x :=
    Units.ext (by simp [GeneralLinear.scalar])
  change χ.character (B.indexEquiv.symm (B.index i p)).1 (B.indexEquiv.symm (B.index i p)).2
    (Matrix.GeneralLinearGroup.det (GeneralLinear.scalar (n := 1) x)) = _
  rw [hd, show B.index i p = B.indexEquiv ⟨i, p⟩ from rfl, Equiv.symm_apply_apply]

/-- Reorder the Levi character lists with the larger inducing blocks. -/
def permute (σ : Equiv.Perm (Fin B.length)) : RealLeviCharacters (permutedShape B σ) where
  character := fun i => χ.character (σ⁻¹ i)
  spec := fun i p => χ.spec (σ⁻¹ i) p

theorem permuted_fineBlocks (σ : Equiv.Perm (Fin B.length)) :
    (permutedBlocks (singletonPermutation B σ) χ.fineBlocks : Blocks ℝ (singletons N)) =
      (χ.permute σ).fineBlocks := by
  funext p
  have h : χ.character (B.indexEquiv.symm ((singletonPermutation B σ)⁻¹ p)).1
      (B.indexEquiv.symm ((singletonPermutation B σ)⁻¹ p)).2 =
      (χ.permute σ).character ((permutedShape B σ).indexEquiv.symm p).1
        ((permutedShape B σ).indexEquiv.symm p).2 := by
    rw [indexEquiv_symm_blockPermutation_inv]
    rfl
  unfold permutedBlocks fineBlocks
  congr 1

end RealLeviCharacters

/-- Finite measure and derivative data for a product of real Levi distributions. -/
structure RealLeviDistributions (B : BlockShape N) where
  order : Fin B.length → ℕ
  words : ∀ i, Fin (order i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) ℝ)
  coeff : ∀ i, Fin (order i) → ℂ
  measures : ∀ i, Fin (order i) → Measure (unitaryCompact ℝ (B.size i))
  finite : ∀ i l, IsFiniteMeasure (measures i l)
  skew : ∀ i l, ∀ X ∈ words i l, X.conjTranspose = -X

namespace RealLeviDistributions

variable (Q : RealLeviDistributions B)

/-- The scalar distribution transform on one Levi factor. -/
abbrev onBlock (i : Fin B.length) := distributionTransform ℝ (Q.words i) (Q.coeff i) (Q.measures i)

/-- The scalar product transform on the ambient group. -/
abbrev transform := leviDistributionTransform B Q.words Q.coeff Q.measures

/-- Reorder the distributions with the block permutation. -/
def permute (σ : Equiv.Perm (Fin B.length)) : RealLeviDistributions (permutedShape B σ) where
  order := fun i => Q.order (σ⁻¹ i)
  words := fun i => Q.words (σ⁻¹ i)
  coeff := fun i => Q.coeff (σ⁻¹ i)
  measures := fun i => Q.measures (σ⁻¹ i)
  finite := fun i => Q.finite (σ⁻¹ i)
  skew := fun i => Q.skew (σ⁻¹ i)

/-- The principal-series compact-finite functions in the `i`th block. -/
abbrev BlockPrincipalSeries (χ : RealLeviCharacters B) (i : Fin B.length) :=
  kFiniteFunctions (principalSeries ℝ (B.size i) (χ.character i)) (unitaryCompact ℝ (B.size i))

/-- Blockwise distribution quotients induce a quotient on the ambient scalar spaces. -/
theorem isLeviQuotient (χ : RealLeviCharacters B) (π : Blocks ℝ B)
    (hQ : ∀ i (w : BlockPrincipalSeries χ i), Q.onBlock i w.val ∈ (π i).KFinite)
    (hs : ∀ i (w : (π i).KFinite), ∃ f : BlockPrincipalSeries χ i, Q.onBlock i f.val = w.val) :
    IsLeviQuotient B π χ.fineBlocks Q.words Q.coeff Q.measures := by
  have h := inducedDistributionQuotient.1 N B π χ.character Q.order Q.words Q.coeff Q.measures
    χ.fineBlocks χ.spec Q.finite Q.skew (fun i f hf => hQ i ⟨f, hf⟩)
    (fun i f hf => by
      obtain ⟨w, hw⟩ := hs i ⟨f, hf⟩
      exact ⟨w.val, w.2, hw⟩) χ.fineBlocks_space
  exact ⟨Q.finite, Q.skew, fun s f hf => ((h s).1 f hf).1, fun s f hf => ((h s).1 f hf).2,
    fun s => (h s).2⟩

private theorem slice_transform_of_expansion {s : Fin B.length → ℂ}
    {f : Langlands.GeneralLinear N ℝ → ℂ} (hf : ContMDiff (matrixModel ℝ N) 𝓘(ℝ, ℂ) ∞ f)
    (k : unitaryCompact ℝ N) {T : Type} [Fintype T]
    (a : T → ℂ) (w : T → ∀ i, Langlands.GeneralLinear (B.size i) ℝ → ℂ)
    (hw : ∀ t i, ContMDiff (matrixModel ℝ (B.size i)) 𝓘(ℝ, ℂ) ∞ (w t i))
    (hprod : ∀ m : B.Levi ℝ, slice B s f k.val m = ∑ t, a t * ∏ i, w t i (m i)) :
    slice B s (Q.transform f) k.val = ∑ t, a t • fun m : B.Levi ℝ => ∏ i, Q.onBlock i (w t i) (m i) := by
  let h := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N ℝ) k.val
    ((blockFlatWeight ℝ B).flat (sliceExponent B s) f)
  have hh : ContMDiff (matrixModel ℝ N) 𝓘(ℝ, ℂ) ∞ h :=
    ((blockFlatWeight ℝ B).smooth_flat (sliceExponent B s) hf).comp contMDiff_mul_right
  have hprod' (m : B.Levi ℝ) : h (B.leviEmbedding ℝ m) = ∑ t, a t * ∏ i, w t i (m i) := by
    rw [← hprod m, slice_eq_flat s f k.2 m]
    rfl
  have hQ := leviDistributionTransform_leviEmbedding B Q.words Q.coeff Q.measures Q.finite hh w hw a hprod'
  have he : Q.transform h = Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N ℝ) k.val
      ((blockFlatWeight ℝ B).flat (sliceExponent B s) (Q.transform f)) := by
    dsimp only [h, transform]
    rw [leviDistributionTransform_rightTranslation,
      leviDistributionTransform_flat B Q.words Q.coeff Q.measures Q.skew _ _ hf]
  funext m
  rw [slice_eq_flat s _ k.2 m, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← hQ m]
  change _ = Q.transform h (B.leviEmbedding ℝ m)
  rw [he]
  rfl

/-- Apply the tensor product of block coefficient maps to the compact Levi chart. -/
def chartTransport {π δ : Blocks ℝ B} (E : ∀ i, (π i).KFinite →ₗ[ℂ] (δ i).KFinite) :
    CompactChart ℝ B →ₗ[ℂ] CompactChart ℝ B :=
  let L := fun i => extendLinear (π i).KFinite (((δ i).KFinite).subtype ∘ₗ E i)
  LinearMap.pi fun k => (tensorOp L).comp (LinearMap.proj k)

/-- On any common fine input, the two distribution transforms have compact coefficients related
by the fixed product of the block coefficient maps. -/
theorem chartTransport_slice (χ : RealLeviCharacters B) (Q' : RealLeviDistributions B)
    {π δ : Blocks ℝ B} (E : ∀ i, (π i).KFinite →ₗ[ℂ] (δ i).KFinite)
    (hQ : ∀ i (w : BlockPrincipalSeries χ i), Q.onBlock i w.val ∈ (π i).KFinite)
    (hE : ∀ i (w : BlockPrincipalSeries χ i),
      Q'.onBlock i w.val = (E i ⟨_, hQ i w⟩).val)
    (s : Fin B.length → ℂ) (f : inducedKFinite χ.fineBlocks (singletonParameter B s))
    (k : unitaryCompact ℝ N) :
    slice B s (Q'.transform f.val) k.val =
      chartTransport E (fun k => slice B s (Q.transform f.val) k.val) k := by
  classical
  obtain ⟨T, _, a, w, hw, hprod⟩ := exists_slice_eq_sum_prod χ.fineCharacter χ.character
    χ.fineCharacter_apply χ.fineCharacter_index_apply s f.2 k.2
  have hW (t : T) (i : Fin B.length) := (hw t i).1.1
  rw [Q'.slice_transform_of_expansion f.2.1.1 k a w hW hprod]
  change _ = tensorOp (fun i => extendLinear (π i).KFinite (((δ i).KFinite).subtype ∘ₗ E i))
    (slice B s (Q.transform f.val) k.val)
  rw [Q.slice_transform_of_expansion f.2.1.1 k a w hW hprod, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul]
  congr 1
  change prodFun (fun i => Q'.onBlock i (w t i)) =
    tensorOp _ (prodFun (fun i => Q.onBlock i (w t i)))
  rw [tensorOp_prodFun]
  funext m
  apply Finset.prod_congr rfl
  intro i _
  have he := extendLinear_apply_of_mem (π i).KFinite (((δ i).KFinite).subtype ∘ₗ E i)
    (hQ i ⟨w t i, hw t i⟩)
  exact (congrFun (hE i ⟨w t i, hw t i⟩) (m i)).trans (congrFun he (m i)).symm

end RealLeviDistributions

open RealLeviDistributions

/-- Two quotient realizations on the same principal series, related on each block by the
specified equivalence of block coefficient modules. -/
structure IsCommonRealLeviQuotient (χ : RealLeviCharacters B) (Q Q' : RealLeviDistributions B)
    {π δ : Blocks ℝ B} (E : ∀ i, (π i).KFinite ≃ₗ[ℂ] (δ i).KFinite) : Prop where
  mapsTo : ∀ i (w : BlockPrincipalSeries χ i), Q.onBlock i w.val ∈ (π i).KFinite
  surj : ∀ i (v : (π i).KFinite), ∃ w : BlockPrincipalSeries χ i, Q.onBlock i w.val = v.val
  comparison : ∀ i (w : BlockPrincipalSeries χ i),
    Q'.onBlock i w.val = (E i ⟨_, mapsTo i w⟩).val

namespace IsCommonRealLeviQuotient

variable {χ : RealLeviCharacters B} {Q Q' : RealLeviDistributions B} {π δ : Blocks ℝ B}
    {E : ∀ i, (π i).KFinite ≃ₗ[ℂ] (δ i).KFinite}
    (h : IsCommonRealLeviQuotient χ Q Q' E)

include h

theorem left_quotient : IsLeviQuotient B π χ.fineBlocks Q.words Q.coeff Q.measures :=
  Q.isLeviQuotient χ π h.mapsTo h.surj

theorem right_quotient : IsLeviQuotient B δ χ.fineBlocks Q'.words Q'.coeff Q'.measures := by
  apply Q'.isLeviQuotient χ δ
  · intro i w
    rw [h.comparison]
    exact (E i ⟨_, h.mapsTo i w⟩).2
  · intro i v
    obtain ⟨w, hw⟩ := h.surj i ((E i).symm v)
    refine ⟨w, ?_⟩
    rw [h.comparison, (show (⟨_, h.mapsTo i w⟩ : (π i).KFinite) = (E i).symm v
      from Subtype.ext hw), LinearEquiv.apply_symm_apply]

theorem permute (σ : Equiv.Perm (Fin B.length)) :
    IsCommonRealLeviQuotient (χ.permute σ) (Q.permute σ) (Q'.permute σ)
      (π := permutedBlocks σ π) (δ := permutedBlocks σ δ) (fun i => E (σ⁻¹ i)) :=
  ⟨fun i => h.mapsTo (σ⁻¹ i), fun i => h.surj (σ⁻¹ i), fun i => h.comparison (σ⁻¹ i)⟩

/-- The two induced quotient maps commute with the fixed compact chart transport. -/
theorem compactRestriction_toLinearMap (s : Fin B.length → ℂ)
    (f : inducedKFinite χ.fineBlocks (singletonParameter B s)) :
    compactRestriction (h.right_quotient.toLinearMap s (singletonParameter B s) rfl f) =
      chartTransport (fun i => (E i).toLinearMap)
        (compactRestriction (h.left_quotient.toLinearMap s (singletonParameter B s) rfl f)) := by
  funext k
  exact chartTransport_slice Q χ Q' _ h.mapsTo h.comparison s f k

end IsCommonRealLeviQuotient

/-- Two families of irreducible admissible real Levi blocks admit distribution quotients
from the same principal-series characters if their compact-finite modules are identified
blockwise by complex-linear isomorphisms intertwining the orthogonal group and real Lie
algebra actions. -/
theorem exists_commonRealLeviQuotient (π δ : Blocks ℝ B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hδ : ∀ i, (δ i).IsIrreducibleAdmissible)
    (E : ∀ i, (π i).KFinite ≃ₗ[ℂ] (δ i).KFinite)
    (hEK : ∀ i k v, E i ((π i).gkRep k v) = (δ i).gkRep k (E i v))
    (hEX : ∀ i (X : Matrix (Fin (B.size i)) (Fin (B.size i)) ℝ) v,
      E i ((π i).gkLie (1 ⊗ₜ X) v) = (δ i).gkLie (1 ⊗ₜ X) (E i v)) :
    ∃ (χ : RealLeviCharacters B) (Q Q' : RealLeviDistributions B), IsCommonRealLeviQuotient χ Q Q' E := by
  choose cs hcs hχ A hA hAK hAX using fun i => exists_realPrincipalSeriesSurjection (π i) (hπ i)
  let χ : RealLeviCharacters B :=
    ⟨fun i => realPositionCharacter ((cs i).map Langlands.LocalFactor.Archimedean.RealBlock.character), hχ⟩
  have hD (i : Fin B.length) := hasPrincipalSeriesDistributionRealization_of_intertwines (π i) (hπ i)
    (realCharacterList_banachExtension (cs i) (hcs i)) (A i) (hAK i) (hAX i)
  have hD' (i : Fin B.length) := hasPrincipalSeriesDistributionRealization_of_intertwines (δ i) (hδ i)
    (realCharacterList_banachExtension (cs i) (hcs i)) ((E i).toLinearMap.comp (A i))
    (fun k w => by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hAK, hEK])
    (fun X w => by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hAX, hEX])
  choose r D c ν hν hW hQeq using hD
  choose r' D' c' ν' hν' hW' hQeq' using hD'
  let Q : RealLeviDistributions B := ⟨r, D, c, ν, hν, hW⟩
  let Q' : RealLeviDistributions B := ⟨r', D', c', ν', hν', hW'⟩
  have hmem (i) (w : BlockPrincipalSeries χ i) : Q.onBlock i w.val ∈ (π i).KFinite := by
    change distributionTransform ℝ (D i) (c i) (ν i) w.val ∈ _
    rw [hQeq i w]
    exact (A i w).2
  refine ⟨χ, Q, Q', hmem, ?_, ?_⟩
  · intro i v
    obtain ⟨w, hw⟩ := hA i v
    exact ⟨w, (hQeq i w).trans (congrArg Subtype.val hw)⟩
  · intro i w
    change distributionTransform ℝ (D' i) (c' i) (ν' i) w.val = _
    rw [hQeq' i w]
    have he : (⟨_, hmem i w⟩ : (π i).KFinite) = A i w := Subtype.ext (hQeq i w)
    rw [he]
    rfl

end Langlands.NormalizedIntertwining.Archimedean
