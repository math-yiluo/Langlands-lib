import Langlands.Global.AdelicRelativeEisensteinGenericAffineLabelsStatement
import Langlands.Global.AdelicRelativeEisensteinExponentGeneralPositionStatement
import Langlands.Global.AdelicRelativeEisensteinAffineExponentAvoidance
import Langlands.Global.AdelicEisensteinFamilyLinearity
import Langlands.Global.AdelicProperNestedParabolicMatrixRank
import Langlands.Global.AdelicEqualAmbientParameterProjections

/-! # General position of paired relative Eisenstein exponents from single-series labels -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

section Pairing

variable {F : Type} [Field F] {P : GroupScheme (Spec (CommRingCat.of F))}
  (H : RealCharacterDual F P)

local notation "pair" => complexParameterPairingAt P H

private theorem re_pairingAt_conj (x : ComplexCharacterParameter F P) :
    (pair (parameterConj F P x)).re = (pair x).re := by
  have he : pair (parameterConj F P x) = (starRingEnd ℂ) (pair x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s χ =>
      simp only [parameterConj_tmul, complexParameterPairingAt_apply, complexParameterPairing_tmul,
        map_mul, Complex.conj_ofReal]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [he, Complex.conj_re]

private theorem exists_nonzero_of_coweight_signs {X : Type*} [AddCommGroup X] [Module ℝ X]
    (V₀ : Submodule ℝ X) (L : X →ₗ[ℝ] ComplexCharacterParameter F P)
    (c c' r : ComplexCharacterParameter F P)
    (hc : (pair (c - r)).re ≤ 0 ∧ ((pair (c - r)).re = 0 →
      ∃ t ∈ V₀, pair (L t) ≠ 0)) (hc' : (pair (c' - r)).re ≤ 0) :
    ∃ t ∈ V₀, pair (L t + c + parameterConj F P c' - (2 : ℂ) • r) ≠ 0 := by
  by_cases h0 : pair (c + parameterConj F P c' - (2 : ℂ) • r) = 0
  · have hsum := congrArg Complex.re h0
    have hc₀ : (pair (c - r)).re = 0 := by
      have hcle := hc.1
      simp only [two_smul, map_sub, map_add, Complex.sub_re, Complex.add_re,
        re_pairingAt_conj, Complex.zero_re] at hsum hc' hcle ⊢
      linarith
    obtain ⟨t, ht, hne⟩ := hc.2 hc₀
    refine ⟨t, ht, ?_⟩
    rwa [show L t + c + parameterConj F P c' - (2 : ℂ) • r =
      L t + (c + parameterConj F P c' - (2 : ℂ) • r) by abel, map_add, h0, add_zero]
  · exact ⟨0, V₀.zero_mem, by simpa only [map_zero, zero_add] using h0⟩

end Pairing

section Expansion

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i)

local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

private theorem exists_common_trace_of_genericAffineLabels
    {SQ : Finset (characterLattice T)} {I : Idx}
    {E : ComplexCharacterParameter F ((𝓕).P I) → AdelicGroupPoints F G → ℂ}
    {n : ℕ} {e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((𝓕).P I)}
    {a : ∀ R : Idx, (𝓕).AffineExponentLabels I R}
    (ha : HasRelativeEisensteinGenericAffineLabels hG hi hν D SQ I E e a) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, let lam := imaginaryParameter F ((𝓕).P I) (e x)
        ∃ (f : ∀ R : Idx, Fin (a R).size → AdelicGroupPoints F G → ℂ) (m : ℕ),
          (∀ R, R ≤ (𝓕).finsetIndex SQ → ∀ j,
            (𝓕).HasPolynomialOrbit R ((a R).label j lam) m (f R j)) ∧
          ∀ R, R ≤ (𝓕).finsetIndex SQ → (𝓕).constantTerm R (E lam) = ∑ j, f R j := by
  let : Finite Idx := (𝓕).finite_simpleRoots.finite_subsets.to_subtype
  let : Fintype Idx := Fintype.ofFinite _
  let J := (𝓕).finsetIndex SQ
  have htrace (R : {R : Idx // R ≤ J}) := (ha R.1 R.2).1
  choose U hUo hUd hU using htrace
  refine ⟨⋂ R, U R, isOpen_iInter_of_finite hUo, dense_iInter_of_isOpen hUo hUd, ?_⟩
  intro x hx lam
  have h (R : Idx) : ∃ (f : Fin (a R).size → AdelicGroupPoints F G → ℂ) (l : ℕ),
      R ≤ J → (∀ j, (𝓕).HasPolynomialOrbit R ((a R).label j lam) l (f j)) ∧
        (𝓕).constantTerm R (E lam) = ∑ j, f j := by
    by_cases hR : R ≤ J
    · obtain ⟨v, l, hv, heq⟩ := hU ⟨R, hR⟩ x (Set.mem_iInter.mp hx ⟨R, hR⟩)
      exact ⟨v, l, fun _ => ⟨hv, heq⟩⟩
    · exact ⟨0, 0, fun h => (hR h).elim⟩
  choose f deg hf using h
  exact ⟨f, Finset.univ.sup deg, fun R hR j => (𝓕).hasPolynomialOrbit_of_degree_le R
    (Finset.le_sup (f := deg) (Finset.mem_univ _)) ((hf R hR).1 j), fun R hR => (hf R hR).2⟩

end Expansion

set_option maxHeartbeats 2000000 in
/-- Generic affine labels for the two individual series imply nondegeneracy of the
paired exponents in general position on the equal-central-component subspace. -/
theorem relativeEisensteinExponentGeneralPosition_of_genericAffineLabels
    (h : RelativeEisensteinGenericAffineLabelsStatement) :
    RelativeEisensteinExponentGeneralPositionStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν fam D hρ K hKmax hK₀ hK hKpos N d rho hsmooth hcalc hrho
    Kinf SQ S₁ S₂ h₁ h₂ hne J I₁ I₂ hI₁ hI₂ ψ₁ ψ₂ hψ₁ hψ₂ t₁ E₁ D₁ hD₁ hmer₁ hreg₁ haut₁
    t₂ E₂ D₂ hD₂ hmer₂ hreg₂ haut₂ n₁ n₂ e₁ e₂ Y
  let J₀ : Langlands.Global.StandardIndex F G i ν :=
    ⟨SQ.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp SQ.2 hα)⟩
  have hJ : J = J₀ := Subtype.ext (inter_eq_left.mpr J₀.property)
  have hlt (S : ArthurTruncation.StandardIndex hG hi ν) (hn : S ≠ SQ)
      (L : Langlands.Global.StandardIndex F G i ν) (hL : L.val = S.roots) (hle : L ≤ J) : L < J := by
    apply lt_of_le_of_ne hle
    intro eq
    apply hn
    apply Subtype.ext
    apply Finset.coe_injective
    exact hL.symm.trans (congrArg Subtype.val (eq.trans hJ))
  have hN : 0 < N := hne.elim
    (fun h => StandardParabolicFamily.positive_matrixRank_of_proper_nestedParabolic (fam := fam) rho (hlt S₁ h I₁ rfl hI₁) hrho)
    (fun h => StandardParabolicFamily.positive_matrixRank_of_proper_nestedParabolic (fam := fam) rho (hlt S₂ h I₂ rfl hI₂) hrho)
  obtain ⟨a₁, ha₁⟩ := h F G T i ν hG hi hν D hρ K hKmax hK₀ hK hKpos rho hsmooth hcalc hrho hN
    SQ S₁ h₁ ψ₁ hψ₁ t₁ E₁ D₁ hD₁ hmer₁ hreg₁ haut₁ n₁ e₁
  obtain ⟨a₂, ha₂⟩ := h F G T i ν hG hi hν D hρ K hKmax hK₀ hK hKpos rho hsmooth hcalc hrho hN
    SQ S₂ h₂ ψ₂ hψ₂ t₂ E₂ D₂ hD₂ hmer₂ hreg₂ haut₂ n₂ e₂
  let X := (Fin n₁ → ℝ) × (Fin n₂ → ℝ)
  let fstParam := e₁.toLinearMap.comp (LinearMap.fst ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ))
  let sndParam := e₂.toLinearMap.comp (LinearMap.snd ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ))
  let Y₀ := (relativeRootSpanReal i).comap
    ((restrictToTorus F i ν S₁.roots).comp fstParam - (restrictToTorus F i ν S₂.roots).comp sndParam)
  let L₁ (R : Langlands.Global.StandardIndex F G i ν) (j : Fin (a₁ R).size) :
      X →ᵃ[ℝ] ComplexCharacterParameter F (fam.P R) :=
    ((((a₁ R).linear j).restrictScalars ℝ).comp
      ((imaginaryParameter F (fam.P I₁)).comp fstParam)).toAffineMap +
      AffineMap.const ℝ X ((a₁ R).offset j)
  let L₂ (R : Langlands.Global.StandardIndex F G i ν) (j : Fin (a₂ R).size) :
      X →ᵃ[ℝ] ComplexCharacterParameter F (fam.P R) :=
    ((((a₂ R).linear j).restrictScalars ℝ).comp
      ((imaginaryParameter F (fam.P I₂)).comp sndParam)).toAffineMap +
      AffineMap.const ℝ X ((a₂ R).offset j)
  have hSQ : (SQ.1 : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
    fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp SQ.2 hα)
  obtain ⟨Z, hZc, hZd, hZ⟩ := exists_pairedRelativeExponentExceptionalSet_of_affine hG hi hν D Y₀
    hSQ (fun R => (a₁ R).size) (fun R => (a₂ R).size) L₁ L₂ (by
      intro R hR j j' α hαQ hαR H hroot hproj hdual
      let := fam.affineP R
      let := fam.finiteTypeP R
      have hsign₁ := (ha₁ R hR).2 j α hαQ hαR H hroot hproj hdual
      have hsign₂ := (ha₂ R hR).2 j' α hαQ hαR H hroot hproj hdual
      let Y₁ := (relativeRootSpanReal i).comap (restrictToTorus F i ν S₁.roots)
      obtain ⟨x, hx, hnx⟩ := exists_nonzero_of_coweight_signs (toCharacterDual F i ν R.1 H) Y₁
        ((((a₁ R).linear j).restrictScalars ℝ).comp (imaginaryParameter F (fam.P I₁)))
        ((a₁ R).offset j) ((a₂ R).offset j') (halfModulusParameter F (fam.P R)) hsign₁ hsign₂.1
      refine ⟨(e₁.symm x, 0), ?_, ?_⟩
      · change restrictToTorus F i ν S₁.roots (e₁ (e₁.symm x)) -
          restrictToTorus F i ν S₂.roots (e₂ 0) ∈ relativeRootSpanReal i
        change restrictToTorus F i ν S₁.roots x ∈ relativeRootSpanReal i at hx
        simpa only [e₁.apply_symm_apply, map_zero, sub_zero] using hx
      · change complexParameterPairingAt (fam.P R)
          (toCharacterDual F i ν R.1 (H - ArthurRelative.levelProjection hG hi ν D SQ.1 H))
          ((a₁ R).label j (imaginaryParameter F (fam.P I₁) (e₁ (e₁.symm x))) +
          parameterConj F (fam.P R) ((a₂ R).label j' (imaginaryParameter F (fam.P I₂) (e₂ 0))) -
          (2 : ℂ) • halfModulusParameter F (fam.P R)) ≠ 0
        have hzero : (a₂ R).label j' (imaginaryParameter F (fam.P I₂) (e₂ 0)) =
            (a₂ R).offset j' := by
          let slope := (((a₂ R).linear j').restrictScalars ℝ).comp
            ((imaginaryParameter F (fam.P I₂)).comp e₂.toLinearMap)
          exact (congrArg (· + (a₂ R).offset j') slope.map_zero).trans (zero_add _)
        rw [hproj, sub_zero, e₁.apply_symm_apply, hzero]
        exact hnx)
  obtain ⟨U, hUo, hUd, hU⟩ := exists_common_trace_of_genericAffineLabels hG hi hν D ha₁
  obtain ⟨U', hU'o, hU'd, hU'⟩ := exists_common_trace_of_genericAffineLabels hG hi hν D ha₂
  let O : Set X := U ×ˢ U'
  have hOo : IsOpen O := hUo.prod hU'o
  have hOd : Dense (Subtype.val ⁻¹' O : Set Y₀) :=
    dense_restrict_equalAmbientParameterProduct i ν hG hi S₁.roots S₂.roots e₁ e₂
      U U' hUo hUd hU'o hU'd
  have hZimage : Subtype.val '' (Subtype.val ⁻¹' Zᶜ : Set Y₀) = (Y₀ : Set X) \ Z := by
    ext x
    simp [and_comm]
  have hZdense : Dense (Subtype.val ⁻¹' Zᶜ : Set Y₀) := by
    intro x
    rw [closure_subtype, hZimage]
    exact hZd x.2
  have hBoth : Dense ((Subtype.val ⁻¹' Zᶜ : Set Y₀) ∩ Subtype.val ⁻¹' O) :=
    hZdense.inter_of_isOpen_right hOd (hOo.preimage continuous_subtype_val)
  refine ⟨Z ∪ Oᶜ, ?_, ?_, ?_⟩
  · change IsClosed ((Y₀ : Set X) ∩ (Z ∪ Oᶜ))
    rw [Set.inter_union_distrib_left]
    exact hZc.union (Y₀.closed_of_finiteDimensional.inter hOo.isClosed_compl)
  · intro x hx
    refine closure_mono ?_ (closure_subtype.mp (hBoth ⟨x, hx⟩))
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, fun hz => hz.elim hy.1 (fun hn => hn hy.2)⟩
  intro y hy hyZ
  have hZ' : y ∉ Z := fun hy' => hyZ (Or.inl hy')
  have hyO : y ∈ O := by
    by_contra hy'
    exact hyZ (Or.inr hy')
  obtain ⟨f, m, hf, heq⟩ := hU y.1 hyO.1
  obtain ⟨f', m', hf', heq'⟩ := hU' y.2 hyO.2
  exact ⟨_, _, fun R j => L₁ R j y, fun R j => L₂ R j y, f, f', max m m',
    fun R hR j => fam.hasPolynomialOrbit_of_degree_le R (le_max_left _ _) (hf R hR j),
    fun R hR j => fam.hasPolynomialOrbit_of_degree_le R (le_max_right _ _) (hf' R hR j),
    heq, heq', hZ y hy hZ'⟩

/-- **Lapid 2011, proof of Proposition 5 (p.323), on the Levi component `M_Q`.** The
constant-term and coweight-sign properties of each relative Eisenstein series separately
(`RelativeEisensteinGenericAffineLabelsStatement`) imply that the paired exponents of two such
series are non-degenerate in general position on the pairs with equal central components
(`RelativeEisensteinExponentGeneralPositionStatement`). -/
def RelativeEisensteinExponentGeneralPositionReductionStatement : Prop :=
  RelativeEisensteinGenericAffineLabelsStatement →
    RelativeEisensteinExponentGeneralPositionStatement

/-- The implication `RelativeEisensteinExponentGeneralPositionReductionStatement`, proved by
`relativeEisensteinExponentGeneralPosition_of_genericAffineLabels`. -/
theorem relativeEisensteinExponentGeneralPositionReduction :
    RelativeEisensteinExponentGeneralPositionReductionStatement :=
  relativeEisensteinExponentGeneralPosition_of_genericAffineLabels

end Langlands.Global
