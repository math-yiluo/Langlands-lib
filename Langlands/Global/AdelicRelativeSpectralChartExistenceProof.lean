import Langlands.Global.AdelicAmbientWavePacketProfileFourier
import Langlands.Global.AdelicRelativeSpectralTransformStatement
import Langlands.Global.AdelicRelativeWavePacketAssociationReduction
import Langlands.Global.AdelicRelativeAmbientParameterProduct
import Langlands.Global.AdelicSpectralCoordinateProduct
import Langlands.Global.AdelicSelfWeylParameters
import Langlands.Global.AdelicWeylFamilyCounting
import Langlands.Global.AdelicWeylSetAssociation
import Langlands.Global.AdelicInducedInnerProductGramCoordinateProof
import Langlands.Global.InducedInnerProductSesquilinearProof

/-! # Compatible coordinates for the spectral transform on `[G]`

`relativeSpectralChartExistence` proves `RelativeSpectralChartExistenceStatement`: for a finite
family of standard parabolics with enumerations of the Weyl sets `Ω(P i, P i')` there are
coordinates `eG` of `𝔞_G^*` with `IsSplitCentreChart hG eG κ` for some `κ ≠ 0`, coordinates `er i`
of `(𝔞_{M i}^G)^*` and `e i` of `𝔞_{P i}^*` with `IsRelativeParameterChart (p i) eG (er i) (e i)`,
and maps `τ i i' t` with `er i' (τ i i' t y) = w (er i y)` preserving Lebesgue measure. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  RestrictionSplitCentre

section SplitCentre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

open private dualCoordinates from Langlands.Global.AdelicAmbientWavePacketProfileFourier

/-- The coordinates dual to a basis `e` of `X^*(G) ⊗ ℝ`, as a continuous linear equivalence
`Hom(X^*(G), ℝ) ≃ ℝⁿ`. -/
def splitCentreDualCoordinates {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G) :
    RealCharacterDual F G ≃L[ℝ] (Fin n → ℝ) :=
  dualCoordinates e

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem splitCentreDualCoordinates_apply {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G) (H : RealCharacterDual F G) :
    splitCentreDualCoordinates e H = parameterCoordinates F G e H := rfl

variable (hG : IsConnectedReductive G)

/-- The map `a ↦ y(a)` from `A_G` to the coordinates of `H_G(a)` dual to `e`, as a
homeomorphism. -/
def splitCentreCoordinates {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G) :
    canonicalSubgroup F G ≃ₜ (Fin n → ℝ) :=
  (positiveCentreLogEquiv F G hG).toHomeomorph.trans (splitCentreDualCoordinates e).toHomeomorph

theorem splitCentreCoordinates_apply {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (a : canonicalSubgroup F G) :
    splitCentreCoordinates hG e a = parameterCoordinates F G e (characterLog F G a.val) := by
  change splitCentreDualCoordinates e (Multiplicative.toAdd (positiveCentreLogEquiv F G hG a)) = _
  rw [positiveCentreLogEquiv_apply]
  rfl

theorem splitCentreCoordinates_mul {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (a a' : canonicalSubgroup F G) :
    splitCentreCoordinates hG e (a * a') =
      splitCentreCoordinates hG e a + splitCentreCoordinates hG e a' := by
  simp only [splitCentreCoordinates_apply, Subgroup.coe_mul, characterLog_mul]
  exact (splitCentreDualCoordinates e).map_add _ _

/-- For every basis `e` of `X^*(G) ⊗ ℝ` the Haar measure of `A_G` has a positive density `κ` in
the coordinates dual to `e`. -/
theorem exists_isSplitCentreChart {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G) :
    ∃ κ : ℝ≥0, κ ≠ 0 ∧ IsSplitCentreChart hG e κ := by
  let q := splitCentreCoordinates hG e
  let ν := positiveCentreHaarMeasure F G hG
  have : (Measure.map q ν).IsAddHaarMeasure :=
    InducedInnerProductGram.isAddHaarMeasure_map_of_map_mul ν q (splitCentreCoordinates_mul hG e)
  let κ := Measure.addHaarScalarFactor (Measure.map q ν) (volume : Measure (Fin n → ℝ))
  refine ⟨κ, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne', ?_⟩
  have hfun : (fun a : canonicalSubgroup F G =>
      parameterCoordinates F G e (characterLog F G a.val)) = q :=
    funext fun a => (splitCentreCoordinates_apply hG e a).symm
  unfold IsSplitCentreChart
  rw [hfun]
  refine ⟨q.continuous.measurable, ?_⟩
  rw [Measure.isAddLeftInvariant_eq_smul (Measure.map q ν) volume]
  rfl

end SplitCentre

section Weyl

variable {F : Type} [Field F]

/-- Composition of real Weyl parameter maps along parabolics `P → Q → R`. -/
theorem realWeylParameter_comp_of_retraction
    {P M Q M' R M'' : GroupScheme (Spec (CommRingCat.of F))}
    (l : M ⟶ P) (c₀ : M' ⟶ M) (π' : Q ⟶ M') (l' : M' ⟶ Q) (c : M'' ⟶ M') (π'' : R ⟶ M'')
    (h : l' ≫ π' = 𝟙 M') :
    (realWeylParameter (F := F) l' c π'').comp (realWeylParameter l c₀ π') =
      realWeylParameter l (c ≫ c₀) π'' := by
  refine TensorProduct.AlgebraTensorModule.ext fun s χ => ?_
  change s ⊗ₜ[ℤ] characterRestrict (π'' ≫ c ≫ l') (characterRestrict (π' ≫ c₀ ≫ l) χ) =
    s ⊗ₜ[ℤ] characterRestrict (π'' ≫ (c ≫ c₀) ≫ l) χ
  congr 1
  rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp]
  congr 1
  simp only [Category.assoc, reassoc_of% h]

variable [NumberField F] {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {G P M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {l : M ⟶ P} {a : A.toGrp ⟶ M}

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- A Weyl conjugation from `P` to itself acts on `(𝔞_M^G)^*` by a map of finite order, which
preserves Lebesgue measure in any linear coordinates `er` of `(𝔞_M^G)^*`. -/
theorem measurePreserving_relativeSelfWeyl (r : ParabolicRootPresentation p l a)
    {π : P ⟶ M} (hlπ : l ≫ π = 𝟙 M) {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {c : M ⟶ M} (h : IsWeylConjugation p l p l w c) {m : ℕ}
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (S : relativeParameterSpace (F := F) p ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (hS : ∀ x, (S x : RealCharacterParameter F P) = realWeylParameter l c π x) :
    MeasurePreserving (fun y => er.symm (S (er y))) volume volume := by
  obtain ⟨k, hk, hLk⟩ := exists_pow_realWeylParameter_eq_one r hlπ h
  have hSpow : ∀ j : ℕ, ∀ x, (((S.toLinearMap) ^ j) x : RealCharacterParameter F P) =
      (realWeylParameter l c π ^ j) x := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      exact hS _
  have hSk : (S.toLinearMap) ^ k = 1 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [hSpow, hLk]
    rfl
  set τ : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    er.symm.toLinearMap ∘ₗ S.toLinearMap ∘ₗ er.toLinearMap with hτ
  have hτpow : ∀ j : ℕ, τ ^ j = er.symm.toLinearMap ∘ₗ (S.toLinearMap ^ j) ∘ₗ er.toLinearMap := by
    intro j
    induction j with
    | zero =>
      refine LinearMap.ext fun x => ?_
      simp
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      refine LinearMap.ext fun x => ?_
      simp [τ, Module.End.mul_apply]
  have hτk : τ ^ k = 1 := by
    rw [hτpow, hSk]
    refine LinearMap.ext fun x => ?_
    simp
  have hdet : |LinearMap.det τ| = 1 := by
    have h1 : LinearMap.det τ ^ k = 1 := by rw [← map_pow, hτk, map_one]
    have h2 : |LinearMap.det τ| ^ k = 1 := by rw [← abs_pow, h1, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hk.ne').mp h2
  have hdet0 : LinearMap.det τ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet
    exact zero_ne_one hdet
  refine ⟨(LinearMap.continuous_of_finiteDimensional τ).measurable, ?_⟩
  change Measure.map τ volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet0, abs_inv, hdet, inv_one,
    ENNReal.ofReal_one, one_smul]

end Weyl

/-- **Compatible coordinates exist.** For a finite family of standard parabolics of a connected
reductive group with Levi projections and enumerations of the Weyl sets `Ω(P i, P i')`: the
coordinates `eG = ambientParameterChart hG` of `𝔞_G^*` with the density `κ` of the Haar measure of
`A_G` (`exists_isSplitCentreChart`); for each association class a basis of `(𝔞_M^G)^*` of a
representative, transported to the other members by a Weyl map; the concatenated coordinates
`e i` of `𝔞_{P i}^* = (𝔞_{M i}^G)^* ⊕ p^*(𝔞_G^*)`; and the Weyl maps in these coordinates, which
preserve Lebesgue measure since they are conjugate to self-Weyl maps of finite order of the
representative. -/
theorem relativeSpectralChartExistence : RelativeSpectralChartExistenceStatement := by
  classical
  intro F _ _ G _ _ _ hG I _ P M U A _ _ _ _ p _ iU l _ a r _ _ _ hA hT π hUR hMul hπ P₀ _ p₀ _
    hP₀ h₀ T _ w cw hW hinj hsurj
  -- the ambient chart and the density of the Haar measure of `A_G`
  let nG := Module.finrank ℝ (RealCharacterParameter F G)
  let eG := ambientParameterChart (F := F) (G := G) hG
  obtain ⟨κ, hκ, hchart⟩ := exists_isSplitCentreChart hG eG
  -- association classes
  let s : Setoid I :=
    { r := fun i j => Nonempty (T i j)
      iseqv :=
        { refl := fun i => nonempty_self T cw hsurj i
          symm := fun {i j} h => by
            obtain ⟨t⟩ := h
            have hc := card_swap hπ T w cw hW hinj hsurj i j
            have hpos : 0 < Fintype.card (T j i) := hc ▸ Fintype.card_pos_iff.mpr ⟨t⟩
            exact Fintype.card_pos_iff.mp hpos
          trans := fun {i j k} h₁ h₂ => by
            obtain ⟨t₁⟩ := h₁
            obtain ⟨t₂⟩ := h₂
            obtain ⟨t, -⟩ := hsurj i k _ (comp_mem_weylParameterSet_left (πb := π k)
              (hW j k t₂) (hπ j) ⟨_, _, hW i j t₁, rfl⟩)
            exact ⟨t⟩ } }
  let rep : I → I := fun i => (Quotient.mk s i).out
  have hrep (i : I) : Nonempty (T (rep i) i) := Quotient.mk_out (s := s) i
  have hrep_eq (i j : I) (t : T i j) : rep i = rep j :=
    congrArg Quotient.out (Quotient.sound (s := s) (a := i) (b := j) (Nonempty.intro t))
  let t₀ : ∀ i, T (rep i) i := fun i => Classical.choice (hrep i)
  -- the Weyl maps on the relative parameters
  have hWE (i j : I) (t : T i j) :=
    exists_relativeWeylParameter_linearEquiv (r i) (r j) (hπ j) (hW i j t)
  choose WE hWE using hWE
  have hfin (i : I) : FiniteDimensional ℝ (relativeParameterSpace (F := F) (p i)) := by
    have : Module.Finite ℤ (rationalCharacters (P i)) :=
      ((r i).rationalCharacters_free_finite hG).2
    have : FiniteDimensional ℝ (RealCharacterParameter F (P i)) :=
      Module.Finite.base_change ℤ ℝ _
    infer_instance
  let m₀ : I → ℕ := fun i => Module.finrank ℝ (relativeParameterSpace (F := F) (p i))
  let er₀ (i : I) : (Fin (m₀ i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i) :=
    (Module.finBasis ℝ (relativeParameterSpace (F := F) (p i))).equivFun.symm
  let m : I → ℕ := fun i => m₀ (rep i)
  let er (i : I) : (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i) :=
    (er₀ (rep i)).trans (WE (rep i) i (t₀ i))
  let n : I → ℕ := fun i => m i + nG
  let e (i : I) : (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i) :=
    (spectralCoordinateProduct (m i) nG).symm.trans
      (((er i).prodCongr eG).trans (relativeAmbientParameterEquiv (r i) hG))
  let τ (i i' : I) (t : T i i') (y : Fin (m i) → ℝ) : Fin (m i') → ℝ :=
    (er i').symm (WE i i' t (er i y))
  refine ⟨nG, eG, κ, m, n, er, e, τ, hκ, hchart, fun i => ?_, fun i i' t y => ?_,
    fun i i' t => ?_⟩
  · -- the concatenated coordinates
    have hfun : (fun x : (Fin (m i) → ℝ) × (Fin nG → ℝ) =>
        (e i).symm ((er i x.1 : RealCharacterParameter F (P i)) +
          realCharacterParameterPullback (p i) (eG x.2))) =
        spectralCoordinateProduct (m i) nG := by
      funext x
      rw [LinearEquiv.symm_apply_eq]
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.prodCongr_apply, relativeAmbientParameterEquiv_apply]
    unfold IsRelativeParameterChart
    rw [hfun]
    exact measurePreserving_spectralCoordinateProduct_volume (m i) nG
  · simp only [τ, LinearEquiv.apply_symm_apply, hWE]
  · -- the Weyl maps in these coordinates
    have key : ∀ (r₁ r₂ : I) (_h : r₁ = r₂) (t₁ : T r₁ i) (t₂ : T r₂ i'),
        MeasurePreserving (fun y => ((er₀ r₂).trans (WE r₂ i' t₂)).symm
          (WE i i' t (((er₀ r₁).trans (WE r₁ i t₁)) y))) volume volume := by
      intro r₁ r₂ h
      subst h
      intro t₁ t₂
      obtain ⟨c'', hc'', -, h2⟩ := (hW r₁ i' t₂).exists_symm
      have hcomp := ((hW r₁ i t₁).comp (hW i i' t)).comp hc''
      let S : relativeParameterSpace (F := F) (p r₁) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p r₁) :=
        (WE r₁ i t₁).trans ((WE i i' t).trans (WE r₁ i' t₂).symm)
      have hinv : ∀ y : relativeParameterSpace (F := F) (p i'),
          (((WE r₁ i' t₂).symm y : relativeParameterSpace (F := F) (p r₁)) :
            RealCharacterParameter F (P r₁)) =
            realWeylParameter (l i') c'' (π r₁) y := by
        intro y
        conv_rhs => rw [← (WE r₁ i' t₂).apply_symm_apply y, hWE]
        rw [← LinearMap.comp_apply, realWeylParameter_comp_of_retraction _ _ _ _ _ _ (hπ i'), h2,
          realWeylParameter_id (r r₁) (hπ r₁)]
        rfl
      have hS : ∀ x, (S x : RealCharacterParameter F (P r₁)) =
          realWeylParameter (l r₁) (c'' ≫ cw i i' t ≫ cw r₁ i t₁) (π r₁) x := by
        intro x
        simp only [S, LinearEquiv.trans_apply]
        rw [hinv, hWE, hWE, ← realWeylParameter_comp_of_retraction _ _ _ _ _ _ (hπ i'),
          ← realWeylParameter_comp_of_retraction _ _ _ _ _ _ (hπ i)]
        rfl
      have hmp := measurePreserving_relativeSelfWeyl (r r₁) (hπ r₁) hcomp (er₀ r₁) S hS
      convert hmp using 1
      funext y
      simp only [S, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
    exact key (rep i) (rep i') (hrep_eq i i' t) (t₀ i) (t₀ i')

end Langlands.Global
