import Langlands.Global.ArthurSiegelCoveringProof
import Langlands.Global.IntertwiningDifference.Torus
import Langlands.Global.AdelicEisensteinConvergenceStatement
import Langlands.Global.AdelicEisensteinDoubleCosetsProof
import Langlands.Global.PositiveRealTorusLog
import Langlands.GroupScheme.Rational.ParabolicStrictWeylDisplacement
import Langlands.GroupScheme.Rational.ParabolicRootConeEvaluation
import Langlands.GroupScheme.Rational.StandardLeviCharacterAnnihilatorProof
import Langlands.GroupScheme.Rational.StandardLeviTorusFactor
import Langlands.GroupScheme.Rational.StandardLeviNormalizerQuotientProof
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.Representation.Families.InducedTwistExclusionChamber

/-! # A torus point separating the Weyl double cosets -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions RealTorusSpace
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

variable {F : Type u} [Field F] [NumberField F]

section Pairing

variable {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- The real pairing of a parameter with the logarithm of an image point. -/
theorem realParameterPairing_characterLog_map (f : G ⟶ H) (mu : RealCharacterParameter F H)
    (x : AdelicGroupPoints F G) :
    realParameterPairing F H mu (characterLog F H (map F G H f x)) =
      realParameterPairing F G (rationalCharacterRestrictReal f mu) (characterLog F G x) := by
  rw [characterLog_map, Langlands.Global.ArthurTruncation.realParameterPairing_realCharacterDualMap]

omit [NumberField F] in
/-- Real restriction of characters is contravariantly functorial. -/
theorem rationalCharacterRestrictReal_comp {K : GroupScheme (Spec (CommRingCat.of F))}
    (f : K ⟶ G) (g : G ⟶ H) (mu : RealCharacterParameter F H) :
    rationalCharacterRestrictReal (f ≫ g) mu =
      rationalCharacterRestrictReal f (rationalCharacterRestrictReal g mu) := by
  induction mu using TensorProduct.inductionOn with
  | tmul s χ =>
    simp only [rationalCharacterRestrictReal_tmul, characterRestrict_comp]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit [NumberField F] in
/-- The complexification `X^*(G) ⊗ ℝ → X^*(G) ⊗ ℂ` of real parameters. -/
def parameterOfReal : RealCharacterParameter F G →ₗ[ℝ] ComplexCharacterParameter F G :=
  AlgebraTensorModule.map Complex.ofRealCLM.toLinearMap LinearMap.id

omit [NumberField F] in
/-- The complex pairing of a complexified real parameter is the real pairing. -/
theorem complexParameterPairing_parameterOfReal (mu : RealCharacterParameter F G)
    (H : RealCharacterDual F G) :
    complexParameterPairing F G (parameterOfReal mu) H = (realParameterPairing F G mu H : ℂ) := by
  induction mu using TensorProduct.inductionOn with
  | tmul s χ =>
    simp [parameterOfReal]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, Complex.ofReal_add]

omit [NumberField F] in
/-- Evaluation of complex parameters at a fixed real dual vector, a complex linear form. -/
def complexParameterEval (H : RealCharacterDual F G) :
    ComplexCharacterParameter F G →ₗ[ℂ] ℂ where
  toFun lam := complexParameterPairing F G lam H
  map_add' x y := by simp
  map_smul' s x := by simp

omit [NumberField F] in
@[simp] theorem complexParameterEval_apply (H : RealCharacterDual F G)
    (lam : ComplexCharacterParameter F G) :
    complexParameterEval H lam = complexParameterPairing F G lam H := rfl

end Pairing

section SplitComponent

variable {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The real dual vector `ψ ↦ ⟨ψ, ζ⟩` of a cocharacter `ζ` of a commutative group scheme. -/
def cocharacterDual (ζ : cocharacterLattice A) : RealCharacterDual F A.toGrp where
  toFun ψ := ((latticePairing A (rationalCharacters.equivCharacterLattice A ψ) ζ : ℤ) : ℝ)
  map_zero' := by simp
  map_add' ψ ψ' := by simp

omit [NumberField F] in
/-- The pairing of a real character `Z` with `cocharacterDual ζ` is the pairing of `Z` with
`1 ⊗ ζ`. -/
theorem realParameterPairing_cocharacterDual (ζ : cocharacterLattice A) (Z : Vstar A) :
    realParameterPairing F A.toGrp Z (cocharacterDual ζ) =
      (Langlands.GroupScheme.RealTorusSpace.pair A).flip ((1 : ℝ) ⊗ₜ[ℤ] ζ) Z := by
  induction Z using TensorProduct.inductionOn with
  | tmul s χ =>
    simp [cocharacterDual]
    rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- A split torus has a positive adelic point with any prescribed logarithm. -/
theorem exists_intrinsic_characterLog_eq (hA : IsSplitTorus A.toGrp)
    (H : RealCharacterDual F A.toGrp) :
    ∃ x : AdelicGroupPoints F A.toGrp, x ∈ PositiveRealTorus.intrinsicSubgroup F A ∧
      characterLog F A.toGrp x = H := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hA
  let : Fintype I := Fintype.ofFinite I
  let x := (PositiveRealTorus.positiveLogEquiv F A I e).symm (Multiplicative.ofAdd H)
  refine ⟨x.val, x.property, ?_⟩
  have h := (PositiveRealTorus.positiveLogEquiv F A I e).apply_symm_apply
    (Multiplicative.ofAdd H)
  exact congrArg Multiplicative.toAdd h

end SplitComponent

section Weyl

variable {G : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]

omit [NumberField F] in
/-- Restriction along the automorphism through which `u⁻¹` normalizes the torus is the Weyl
action of `u` on real characters. -/
theorem rationalCharacterRestrictReal_eq_relativeWeylFullRealAction (u : normalizerPoints i)
    {σ : T ≅ T} (hσ : IsNormalizingPoint i (u⁻¹ : normalizerPoints i).val σ) (Y : Vstar T) :
    rationalCharacterRestrictReal (CommGroupScheme.groupHom σ.hom) Y =
      relativeWeylFullRealAction i (QuotientGroup.mk u) Y := by
  have hu : IsNormalizingPoint i u σ.symm := by
    have h := hσ.inv
    simpa only [Subgroup.coe_inv, inv_inv] using h
  induction Y using TensorProduct.inductionOn with
  | tmul s χ =>
    rw [rationalCharacterRestrictReal_tmul, relativeWeylFullRealAction_tmul,
      relativeWeylLatticeAction_mk, weylAction_eq i hu]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Weyl

section Separation

variable {G P M Q M' : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {l : M ⟶ P} {a : A.toGrp ⟶ M}
  {q : Q ⟶ G} {l' : M' ⟶ Q}

/-- Bernstein–Lapid §8.5, choice of the regular point `a ∈ 𝔄_Q`: for `G` connected reductive,
`P` with root presentation `r` whose split component `A` is a split torus, and a Weyl conjugation
`(n, c)` from `(P, M)` to `(Q, M')` by a point `n` of `normalizerPoints r.data.i`, there are a
real parameter `μ₀` of `P` and a point `τt` of the intrinsic positive subgroup of the torus whose
image `t` commutes with the image of `M'(𝔸)`, such that for every normalizer point `w` outside
`Q(F) n P(F)` and all `y, y₀ ∈ P(𝔸)` with images `w⁻¹ t w` and `n⁻¹ t n`, the pairing of `μ₀`
with `H(y) - H(y₀)` is nonzero. -/
theorem _root_.Langlands.GroupScheme.ParabolicRootPresentation.exists_separating_torusPoint
    (r : ParabolicRootPresentation p l a) (hG : IsConnectedReductive G)
    (hA : IsSplitTorus A.toGrp)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} (hn : n ∈ normalizerPoints r.data.i)
    {c : M' ⟶ M} (hW : IsWeylConjugation p l q l' n c) :
    ∃ (mu₀ : RealCharacterParameter F P) (τt : AdelicGroupPoints F r.data.T.toGrp),
      τt ∈ PositiveRealTorus.intrinsicSubgroup F r.data.T ∧
      (∀ m' : AdelicGroupPoints F M',
        map F r.data.T.toGrp G r.data.i τt * map F M' G (l' ≫ q) m' =
          map F M' G (l' ≫ q) m' * map F r.data.T.toGrp G r.data.i τt) ∧
      ∀ w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X, w ∈ normalizerPoints r.data.i →
        (¬ ∃ x ∈ rationalImage F q, ∃ y ∈ rationalImage F p,
            innerAdelicPoint F G w = x * innerAdelicPoint F G n * y) →
        ∀ y y₀ : AdelicGroupPoints F P,
          map F P G p y = (innerAdelicPoint F G w)⁻¹ *
            map F r.data.T.toGrp G r.data.i τt * innerAdelicPoint F G w →
          map F P G p y₀ = (innerAdelicPoint F G n)⁻¹ *
            map F r.data.T.toGrp G r.data.i τt * innerAdelicPoint F G n →
          realParameterPairing F P mu₀ (characterLog F P y - characterLog F P y₀) ≠ 0 := by
  classical
  have hi := r.isCompatible.maximalSplit
  have hTs := hi.isSplitSubtorus.1
  have : Mono r.data.i.hom.hom.left := hi.isSplitSubtorus.mono
  -- reflection data and a vector of the open coroot chamber of `J`
  obtain ⟨D, -⟩ := relativeRootReflectionExistence F G hG r.data.T r.data.i hi
  have hfin : (relativeRoots r.data.i).Finite := hTs.finite_relativeRoots r.data.i
  obtain ⟨ζ, hζ⟩ := r.exists_standardCocharacter
  obtain ⟨_, Y, -, hYJ, hYpos⟩ := restrictedCorootChamber_nonempty r.data.i r.data.ν r.data.J
    r.data.f D hfin ζ hζ
  -- the torus inside the Levi `M`
  have hl := r.isCompatible.levi
  have hlp : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp (show IsClosedImmersion p.hom.hom.left from inferInstance)
  have : IsClosedImmersion (l ≫ p).hom.hom.left := hlp
  have hrepL : (standardLevi r.data.i r.data.ν r.data.J).IsRepresentedBy (l ≫ p) :=
    ⟨Over.mono_of_mono_left _, r.isCompatible.levi_eq⟩
  set τM := standardLeviTorusFactor r.data.i r.data.ν r.data.J hrepL with hτMdef
  have hτM : τM ≫ l ≫ p = r.data.i := standardLeviTorusFactor_comp _ _ _ hrepL
  -- a real parameter of `P` restricting to `Y` on the torus
  have hYann : Y ∈ corootAnnihilator r.data.i D r.data.J := by
    rw [mem_corootAnnihilator]
    exact hYJ
  have hrange := standardLeviCharacterAnnihilator F G hG r.data.T r.data.i hi r.data.ν
    r.isCompatible.generic r.data.J r.isCompatible.subset_simpleRoots M (l ≫ p) hlp hrepL τM
    hτM D
  rw [← hrange] at hYann
  obtain ⟨muM, hmuM⟩ := hYann
  obtain ⟨-, -, π, -, -, hπ, -⟩ := hl.exists_unipotentRadical_retraction
  set mu₀ : RealCharacterParameter F P := rationalCharacterRestrictReal π muM with hmu₀
  have hmuY : rationalCharacterRestrictReal (τM ≫ l) mu₀ = Y := by
    rw [hmu₀, ← rationalCharacterRestrictReal_comp, Category.assoc, hπ, Category.comp_id]
    exact hmuM
  -- chamber positivity of `Y`
  have hYnonneg (α : SimpleRoot r.data.i r.data.ν) :
      0 ≤ Langlands.GroupScheme.RealTorusSpace.pair r.data.T Y ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α.val, α.property.1.1⟩) := by
    by_cases hαJ : α.val ∈ r.data.J
    · rw [hYJ _ hαJ]
    · exact (hYpos _ α.property hαJ).le
  have hYstrict (α : SimpleRoot r.data.i r.data.ν) (hαJ : α.val ∉ r.data.J) :
      0 < Langlands.GroupScheme.RealTorusSpace.pair r.data.T Y ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α.val, α.property.1.1⟩) :=
    hYpos _ α.property hαJ
  -- a positive point of `A` with logarithm the evaluation at the split-component cocharacter
  obtain ⟨xA, hxA, hlogA⟩ := exists_intrinsic_characterLog_eq hA
    (cocharacterDual (F := F) r.splitComponentCocharacter)
  set s₀ : AdelicGroupPoints F r.data.T.toGrp :=
    map F A.toGrp r.data.T.toGrp (CommGroupScheme.groupHom r.data.f) xA with hs₀
  obtain ⟨σn, hσn⟩ := hn
  set τt : AdelicGroupPoints F r.data.T.toGrp :=
    map F r.data.T.toGrp r.data.T.toGrp (CommGroupScheme.groupHom σn.hom) s₀ with hτt
  have hs₀pos : s₀ ∈ PositiveRealTorus.intrinsicSubgroup F r.data.T :=
    PositiveRealTorus.map_intrinsicSubgroup_le F A r.data.T r.data.f ⟨xA, hxA, rfl⟩
  have hτtpos : τt ∈ PositiveRealTorus.intrinsicSubgroup F r.data.T :=
    PositiveRealTorus.map_intrinsicSubgroup_le F _ _ σn.hom ⟨s₀, hs₀pos, rfl⟩
  set N := innerAdelicPoint F G n with hN
  have his₀ : map F r.data.T.toGrp G r.data.i s₀ =
      map F M G (l ≫ p) (map F A.toGrp M a xA) := by
    rw [hs₀, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom, r.isCompatible.factor_comp]
  have ht : map F r.data.T.toGrp G r.data.i τt =
      N * map F r.data.T.toGrp G r.data.i s₀ * N⁻¹ :=
    (conj_map_of_isNormalizingPoint hσn s₀).symm
  -- `t` commutes with `M'(𝔸)`
  have hcent : ∀ m' : AdelicGroupPoints F M',
      map F r.data.T.toGrp G r.data.i τt * map F M' G (l' ≫ q) m' =
        map F M' G (l' ≫ q) m' * map F r.data.T.toGrp G r.data.i τt := by
    intro m'
    have hc := hW.adelic_comp_eq m'
    have hm' : map F M' G (l' ≫ q) m' =
        N * map F M G (l ≫ p) (map F M' M c m') * N⁻¹ := by
      rw [map_comp_apply_of_hom, map_comp_apply_of_hom (p := p), hc, ← hN]
      group
    have hcomm : map F A.toGrp M a xA * map F M' M c m' =
        map F M' M c m' * map F A.toGrp M a xA := by
      have h := IsCentral.commute_values r.isCompatible.splitComponent.1.2 (𝟙 M) _ xA
        (map F M' M c m')
      simpa only [map_apply, GroupScheme.affinePointsTarget_apply, Grp.id_hom_hom,
        Category.comp_id] using h.eq
    have hcomm' := congrArg (map F M G (l ≫ p)) hcomm
    rw [map_mul, map_mul] at hcomm'
    rw [ht, his₀, hm']
    calc N * map F M G (l ≫ p) (map F A.toGrp M a xA) * N⁻¹ *
          (N * map F M G (l ≫ p) (map F M' M c m') * N⁻¹)
        = N * (map F M G (l ≫ p) (map F A.toGrp M a xA) *
            map F M G (l ≫ p) (map F M' M c m')) * N⁻¹ := by group
      _ = N * (map F M G (l ≫ p) (map F M' M c m') *
            map F M G (l ≫ p) (map F A.toGrp M a xA)) * N⁻¹ := by rw [hcomm']
      _ = N * map F M G (l ≫ p) (map F M' M c m') * N⁻¹ *
            (N * map F M G (l ≫ p) (map F A.toGrp M a xA) * N⁻¹) := by group
  refine ⟨mu₀, τt, hτtpos, hcent, ?_⟩
  intro w hw hnot y y₀ hy hy₀
  set W := innerAdelicPoint F G w with hWdef
  let u : normalizerPoints r.data.i := ⟨n⁻¹ * w, mul_mem (inv_mem ⟨σn, hσn⟩) hw⟩
  obtain ⟨σu, hσu⟩ := (u⁻¹ : normalizerPoints r.data.i).property
  have hU : innerAdelicPoint F G (u⁻¹ : normalizerPoints r.data.i).val = W⁻¹ * N := by
    change G.constantPoint (n⁻¹ * w)⁻¹ _ = _
    rw [mul_inv_rev, inv_inv, G.constantPoint_mul, G.constantPoint_inv]
  have hwtw : W⁻¹ * map F r.data.T.toGrp G r.data.i τt * W =
      map F r.data.T.toGrp G r.data.i
        (map F r.data.T.toGrp r.data.T.toGrp (CommGroupScheme.groupHom σu.hom) s₀) := by
    rw [← conj_map_of_isNormalizingPoint hσu s₀, hU, ht]
    group
  have hτP : (τM ≫ l) ≫ p = r.data.i := by rw [Category.assoc]; exact hτM
  have hpinj : Function.Injective (map F P G p) := (isClosedEmbedding_map F P G p).injective
  have hyeq : y = map F r.data.T.toGrp P (τM ≫ l)
      (map F r.data.T.toGrp r.data.T.toGrp (CommGroupScheme.groupHom σu.hom) s₀) :=
    hpinj (by rw [hy, hwtw, ← map_comp_apply_of_hom (p := p) (τM ≫ l), hτP])
  have hy₀eq : y₀ = map F r.data.T.toGrp P (τM ≫ l) s₀ :=
    hpinj (by rw [hy₀, ht, ← map_comp_apply_of_hom (p := p) (τM ≫ l), hτP]; group)
  -- `u` lies outside the Levi Weyl group
  have hnotW : (QuotientGroup.mk u : relativeWeylGroup r.data.i) ∉
      standardRelativeWeylGroup r.data.i r.data.ν r.data.J := by
    intro hmem
    have := r.finite_simpleRoots.to_subtype
    let I : Finset (SimpleRoot r.data.i r.data.ν) :=
      (Set.toFinite {α : SimpleRoot r.data.i r.data.ν | α.val ∈ r.data.J}).toFinset
    have hI (α : SimpleRoot r.data.i r.data.ν) : α ∈ I ↔ α.val ∈ r.data.J := by
      simp only [I, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hJ : rootSet r.data.i r.data.ν I = r.data.J := by
      ext α
      constructor
      · rintro ⟨β, hβ, rfl⟩
        exact (hI β).mp hβ
      · intro hα
        exact ⟨⟨α, r.isCompatible.subset_simpleRoots hα⟩, (hI _).mpr hα, rfl⟩
    rw [← hJ] at hmem
    have hlevi := (StandardLeviNormalizerQuotient.mk_mem_standardRelativeWeylGroup_iff
      r.data.i r.data.ν I u).mp hmem
    have hpar := levi_le_parabolic r.data.i r.data.ν I hlevi
    have hp' : (u : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) ∈
        (SubgroupFunctor.range p).carrier (Over.mk (𝟙 _)) := by
      rw [r.isCompatible.parabolic_eq, ← hJ]
      exact hpar
    have hUmem : innerAdelicPoint F G u.val ∈ rationalImage F p := by
      rw [rationalImage_eq_map_range]
      exact ⟨u.val, hp', principalPoint_eq_innerAdelicPoint F G _⟩
    have hUw : innerAdelicPoint F G u.val = N⁻¹ * W := by
      rw [hN, hWdef]
      exact (G.constantPoint_mul _ _ _).trans (by rw [G.constantPoint_inv])
    apply hnot
    refine ⟨1, one_mem _, innerAdelicPoint F G u.val, hUmem, ?_⟩
    rw [hUw]
    group
  -- the pairing is minus the defining evaluation of a restricted displacement
  have hpos := r.evaluation_restrict_displacement_pos hG D Y hYnonneg hYstrict
    (QuotientGroup.mk u) hnotW
  have key (z : AdelicGroupPoints F r.data.T.toGrp) :
      realParameterPairing F P mu₀ (characterLog F P (map F r.data.T.toGrp P (τM ≫ l) z)) =
        realParameterPairing F r.data.T.toGrp Y (characterLog F r.data.T.toGrp z) := by
    rw [realParameterPairing_characterLog_map, hmuY]
  have key2 (Z : Vstar r.data.T) :
      realParameterPairing F r.data.T.toGrp Z (characterLog F r.data.T.toGrp s₀) =
        r.splitComponentEvaluation
          (rationalCharacterRestrictReal (CommGroupScheme.groupHom r.data.f) Z) := by
    rw [hs₀, characterLog_map, Langlands.Global.ArthurTruncation.realParameterPairing_realCharacterDualMap, hlogA,
      realParameterPairing_cocharacterDual]
    rfl
  have key3 : realParameterPairing F r.data.T.toGrp Y (characterLog F r.data.T.toGrp
      (map F r.data.T.toGrp r.data.T.toGrp (CommGroupScheme.groupHom σu.hom) s₀)) =
        realParameterPairing F r.data.T.toGrp
          (relativeWeylFullRealAction r.data.i (QuotientGroup.mk u) Y)
          (characterLog F r.data.T.toGrp s₀) := by
    rw [characterLog_map, Langlands.Global.ArthurTruncation.realParameterPairing_realCharacterDualMap,
      rationalCharacterRestrictReal_eq_relativeWeylFullRealAction u hσu]
  rw [hyeq, hy₀eq, map_sub, key, key, key3, key2, key2, ← map_sub, ← map_sub]
  have hdisp : relativeWeylFullRealAction r.data.i (QuotientGroup.mk u) Y - Y =
      -(relativeWeylDisplacement (QuotientGroup.mk u) Y) := by
    rw [relativeWeylDisplacement_apply]
    abel
  rw [hdisp, map_neg, map_neg]
  exact neg_ne_zero.mpr hpos.ne'

end Separation

end Langlands.Global.AdelicGroupPoints
