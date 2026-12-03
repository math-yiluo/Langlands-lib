import Langlands.Global.ArthurTruncationRelativeFiniteness
import Langlands.Global.ArthurTruncationCentralTranslation
import Langlands.Global.AdelicCuspidalProductVanishing
import Langlands.Global.AdelicParabolicCuspidalVanishingReduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicStandardConstantTerm
import Langlands.Global.AdelicCuspidalExponentFibreBound
import Langlands.Global.AdelicExponentPolynomialIntegral
import Langlands.Global.AdelicStandardPositiveLog
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Representation.Archimedean.RealInductionStagesFamily
import Langlands.Global.ArthurTruncationRadicalInvariance
import Langlands.Global.AdelicCuspidalExponentAscentReduction
import Langlands.Global.AdelicConstantTermTransitivity
import Langlands.Global.ArthurSiegelPartitionPoints
import Langlands.Global.AdelicTruncatedEisensteinAsymptoticsStatement
import Langlands.Global.AdelicInducedInnerProductIntegrable

/-! # Relative truncation along the positive split component

For a standard parabolic subgroup `R` and functions `f_j` on `G(𝔸)` with polynomial orbits
`f_j(a y) = a^{λ_j} p_{j,y}(log a)` under the positive split component `A_R`, the functions
`a ↦ ∑_j a^{λ_j} p_j(log a)` with polynomials `p_j` of degree at most `n` form a
finite-dimensional space `splitOrbitSpace`. This module shows that, when `φ_R = ∑_j f_j`, the
constant terms of `φ_R` along smaller standard parabolic subgroups and the relative truncation
`Λ^{T,R} φ` have their `A_R`-orbits in this space. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν

/-- `conj(x^λ) = x^{λ̄}`. -/
theorem conj_parameterPower {P : GroupScheme (Spec (CommRingCat.of F))}
    (lam : ComplexCharacterParameter F P) (x : AdelicGroupPoints F P) :
    (starRingEnd ℂ) (parameterPower F P lam x) = parameterPower F P (parameterConj F P lam) x := by
  unfold parameterPower
  rw [← Complex.exp_conj]
  congr 1
  induction lam using TensorProduct.inductionOn with
  | tmul s χ =>
    rw [parameterConj_tmul, complexParameterPairing_tmul, complexParameterPairing_tmul, map_mul,
      Complex.conj_ofReal]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]

/-- `|x^{ρ_P}|^{-2} = x^{−2ρ_P}`: the half-modulus is a positive real number. -/
theorem inv_norm_halfModulus_sq (R : Idx) (x : AdelicGroupPoints F (fam.P R)) :
    (((‖fam.halfModulus R x‖ ^ 2)⁻¹ : ℝ) : ℂ) =
      parameterPower F (fam.P R) (-((2 : ℂ) • halfModulusParameter F (fam.P R))) x := by
  set r : ℝ := characterLog F (fam.P R) x (Lie.adjointDeterminantCharacter (fam.P R)) with hr
  have key : complexParameterPairing F (fam.P R) (halfModulusParameter F (fam.P R))
      (characterLog F (fam.P R) x) = ((r / 2 : ℝ) : ℂ) := by
    rw [halfModulusParameter, complexParameterPairing_tmul]
    push_cast
    ring
  unfold halfModulus parameterPower
  rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, key, Complex.norm_exp_ofReal]
  have h1 : (Real.exp (r / 2) ^ 2)⁻¹ = Real.exp (-r) := by
    rw [sq, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  rw [h1, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The map `p ↦ (a ↦ a^λ p(log a))` from functions on `𝔞_R` to functions on the positive split
component `A_R`. -/
def splitOrbitMap (R : Idx) (lam : ComplexCharacterParameter F (fam.P R)) :
    (RealCharacterDual F (fam.P R) → ℂ) →ₗ[ℂ] (fam.positiveSplitComponent R → ℂ) where
  toFun p a := parameterPower F (fam.P R) lam a.val * p (characterLog F (fam.P R) a.val)
  map_add' p q := by
    funext a
    simp only [Pi.add_apply, mul_add]
  map_smul' c p := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The functions `a ↦ ∑_j a^{λ_j} p_j(log a)` on the positive split component `A_R`, with
polynomials `p_j` of degree at most `n` on `𝔞_R`. -/
def splitOrbitSpace (R : Idx) {k : ℕ} (lam : Fin k → ComplexCharacterParameter F (fam.P R))
    (n : ℕ) : Submodule ℂ (fam.positiveSplitComponent R → ℂ) :=
  ⨆ j, (polynomialFunctions (RealCharacterDual F (fam.P R)) n).map (fam.splitOrbitMap R (lam j))

theorem finiteDimensional_splitOrbitSpace (R : Idx) {k : ℕ}
    (lam : Fin k → ComplexCharacterParameter F (fam.P R)) (n : ℕ) :
    FiniteDimensional ℂ (fam.splitOrbitSpace R lam n) := by
  obtain ⟨hDim, -, -⟩ := fam.standardPositiveLog R
  have := hDim
  have := finiteDimensional_polynomialFunctions (V := RealCharacterDual F (fam.P R)) n
  unfold splitOrbitSpace
  infer_instance

/-- `a^λ a^{-λ} = 1`. -/
theorem parameterPower_mul_neg (R : Idx) (lam : ComplexCharacterParameter F (fam.P R))
    (x : AdelicGroupPoints F (fam.P R)) :
    parameterPower F (fam.P R) lam x * parameterPower F (fam.P R) (-lam) x = 1 := by
  simp only [parameterPower, map_neg, LinearMap.neg_apply, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero]

/-- A function with a polynomial orbit of degree at most `n` for `λ` has its orbit through every
point in `splitOrbitMap λ` of a polynomial of degree at most `n`. -/
theorem exists_eq_splitOrbitMap_of_hasPolynomialOrbit (R : Idx)
    {lam : ComplexCharacterParameter F (fam.P R)} {n : ℕ} {f : AdelicGroupPoints F G → ℂ}
    (hf : fam.HasPolynomialOrbit R lam n f) (y : AdelicGroupPoints F G) :
    ∃ p ∈ polynomialFunctions (RealCharacterDual F (fam.P R)) n,
      (fun a : fam.positiveSplitComponent R => f (map F (fam.P R) G (fam.p R) a.val * y)) =
        fam.splitOrbitMap R lam p := by
  obtain ⟨p, hp, hpe⟩ := hf y
  refine ⟨p, hp, funext fun a => ?_⟩
  have h := hpe a.val a.property
  change f (map F (fam.P R) G (fam.p R) a.val * y) =
    parameterPower F (fam.P R) lam a.val * p (characterLog F (fam.P R) a.val)
  rw [← h]
  change f (map F (fam.P R) G (fam.p R) a.val * y) =
    parameterPower F (fam.P R) lam a.val *
      (f (map F (fam.P R) G (fam.p R) a.val * y) * parameterPower F (fam.P R) (-lam) a.val)
  rw [mul_left_comm, fam.parameterPower_mul_neg R lam a.val, mul_one]

/-- Every function in `splitOrbitSpace R λ n` is `∑_j a^{λ_j} p_j(log a)` with polynomials `p_j`
of degree at most `n`. -/
theorem exists_eq_sum_splitOrbitMap_of_mem (R : Idx) {k : ℕ}
    {lam : Fin k → ComplexCharacterParameter F (fam.P R)} {n : ℕ}
    {f : fam.positiveSplitComponent R → ℂ} (hf : f ∈ fam.splitOrbitSpace R lam n) :
    ∃ p : Fin k → (RealCharacterDual F (fam.P R) → ℂ),
      (∀ j, p j ∈ polynomialFunctions (RealCharacterDual F (fam.P R)) n) ∧
        f = ∑ j, fam.splitOrbitMap R (lam j) (p j) := by
  classical
  refine Submodule.iSup_induction
    (fun j => (polynomialFunctions (RealCharacterDual F (fam.P R)) n).map
      (fam.splitOrbitMap R (lam j)))
    (motive := fun f => ∃ p : Fin k → (RealCharacterDual F (fam.P R) → ℂ),
      (∀ j, p j ∈ polynomialFunctions (RealCharacterDual F (fam.P R)) n) ∧
        f = ∑ j, fam.splitOrbitMap R (lam j) (p j)) hf ?_ ?_ ?_
  · intro i x hx
    obtain ⟨q, hq, rfl⟩ := hx
    refine ⟨Pi.single i q, fun j => ?_, ?_⟩
    · by_cases h : j = i
      · subst h
        simpa using hq
      · simp only [Pi.single_apply, h, ite_false]
        exact Submodule.zero_mem _
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
  · exact ⟨0, fun _ => Submodule.zero_mem _, by simp⟩
  · rintro x y ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, fun j => Submodule.add_mem _ (hp j) (hq j),
      by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩

/-- Sums of functions with polynomial orbits have their orbits in `splitOrbitSpace`. -/
theorem sum_mem_splitOrbitSpace (R : Idx) {k n : ℕ}
    {lam : Fin k → ComplexCharacterParameter F (fam.P R)} {f : Fin k → AdelicGroupPoints F G → ℂ}
    (hf : ∀ j, fam.HasPolynomialOrbit R (lam j) n (f j)) (y : AdelicGroupPoints F G) :
    (fun a : fam.positiveSplitComponent R =>
      ∑ j, f j (map F (fam.P R) G (fam.p R) a.val * y)) ∈ fam.splitOrbitSpace R lam n := by
  have hsum : (fun a : fam.positiveSplitComponent R =>
      ∑ j, f j (map F (fam.P R) G (fam.p R) a.val * y)) =
      ∑ j, fun a : fam.positiveSplitComponent R => f j (map F (fam.P R) G (fam.p R) a.val * y) := by
    funext a
    simp only [Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨p, hp, hpe⟩ := fam.exists_eq_splitOrbitMap_of_hasPolynomialOrbit R (hf j) y
  rw [hpe]
  exact Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem hp)

/-- **Constant terms along smaller parabolics.** Let `S ≤ R` and let `g` be invariant under
`U_R(𝔸)` with integrable constant term along `S`. If `g = ∑_j f_j` with polynomial orbits under
`A_R`, then for every `z` the `A_R`-orbit `a ↦ g_S(a z)` of the constant term lies in
`splitOrbitSpace`. -/
theorem constantTerm_mem_splitOrbitSpace {S R : Idx} (hSR : S ≤ R) {k n : ℕ}
    {lam : Fin k → ComplexCharacterParameter F (fam.P R)} {f : Fin k → AdelicGroupPoints F G → ℂ}
    (hf : ∀ j, fam.HasPolynomialOrbit R (lam j) n (f j)) {g : AdelicGroupPoints F G → ℂ}
    (hg : g ∈ fam.radicalIntegrableSubmodule S R) (hdec : g = ∑ j, f j)
    (z : AdelicGroupPoints F G) :
    (fun a : fam.positiveSplitComponent R =>
      fam.constantTerm S g (map F (fam.P R) G (fam.p R) a.val * z)) ∈
        fam.splitOrbitSpace R lam n := by
  have := fam.finiteDimensional_splitOrbitSpace R lam n
  let : IsClosed (AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (fam.iU S ≫ fam.p S)) : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (fam.iU S ≫ fam.p S)
  have key (a : fam.positiveSplitComponent R) :
      fam.constantTerm S g (map F (fam.P R) G (fam.p R) a.val * z) =
        ∫ q, g (map F (fam.P R) G (fam.p R) a.val *
          (((Quotient.out q : AdelicSubgroupPoints.adelicPoints F G
            (SubgroupFunctor.range (fam.iU S ≫ fam.p S))) : AdelicGroupPoints F G) * z))
          ∂AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G
            (SubgroupFunctor.range (fam.iU S ≫ fam.p S)) := by
    have h := congrFun (fam.constantTerm_unnormalizedAction_of_radicalInvariant hSR a hg.1) z
    change fam.constantTerm S (fam.unnormalizedAction R a g) z =
      fam.constantTerm S g (map F (fam.P R) G (fam.p R) a.val * z) at h
    rw [← h]
    rfl
  have hfun : (fun a : fam.positiveSplitComponent R =>
      fam.constantTerm S g (map F (fam.P R) G (fam.p R) a.val * z)) =
      fun a => ∫ q, (fun (q : AdelicSubgroupPoints.RationalQuotient F G
          (SubgroupFunctor.range (fam.iU S ≫ fam.p S)))
          (a : fam.positiveSplitComponent R) => g (map F (fam.P R) G (fam.p R) a.val *
          (((Quotient.out q : AdelicSubgroupPoints.adelicPoints F G
            (SubgroupFunctor.range (fam.iU S ≫ fam.p S))) : AdelicGroupPoints F G) * z))) q a
          ∂AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G
            (SubgroupFunctor.range (fam.iU S ≫ fam.p S)) := by
    funext a
    exact key a
  rw [hfun]
  refine Langlands.Archimedean.InductionStages.integral_mem _ _ (fun q => ?_) (fun a => ?_)
  · have h := fam.sum_mem_splitOrbitSpace R hf
      (((Quotient.out q : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range (fam.iU S ≫ fam.p S))) : AdelicGroupPoints F G) * z)
    convert h using 2 with a
    rw [hdec, Finset.sum_apply]
  · exact (fam.adelicLeftShift_mem_radicalIntegrableSubmodule hSR a hg).2 z

/-- Every point of the positive split component `A_R` is the image in `G(𝔸)` of a point `t` of the
maximal split torus whose logarithm is the functional of a real cocharacter `v ∈ 𝔞_R`, i.e. `v` is
annihilated by the simple roots of `R`. -/
theorem exists_torus_of_positiveSplitComponent (R : Idx) (a : fam.positiveSplitComponent R) :
    ∃ (t : AdelicGroupPoints F fam.T.toGrp) (v : RealTorusSpace.V fam.T),
      v ∈ RealTorusSpace.rootAnnihilator fam.T R.1 ∧
      map F (fam.P R) G (fam.p R) a.val = map F fam.T.toGrp G fam.i t ∧
      characterLog F fam.T.toGrp t = PositiveRealTorus.cocharacterFunctional v := by
  have hc := fam.isCompatible R
  have : IsAffineHom (fam.M R).X.hom := hc.levi.isConnectedReductive.isAffineHom
  have hjc : IsClosedSubgroup (fam.l R ≫ fam.p R) :=
    hc.levi.isClosedSubgroup.comp hc.parabolic.isClosedSubgroup
  let : IsClosedImmersion (fam.l R ≫ fam.p R).hom.hom.left := hjc
  have hrep : (standardLevi fam.i fam.ν R.1).IsRepresentedBy (fam.l R ≫ fam.p R) :=
    ⟨Over.mono_of_mono_left _, hc.levi_eq⟩
  obtain ⟨_, f, hf, _, _, hrange, _⟩ :=
    (standardLeviCentralDirections.2 F G fam.connectedReductive fam.T fam.i fam.maximalSplit fam.ν
      fam.generic R.1 R.2 (fam.M R) (fam.l R ≫ fam.p R) hjc hrep).2 (fam.A R) (fam.a R)
      hc.splitComponent
  have hA : IsSplitTorus (fam.A R).toGrp := hc.splitComponent.1.1.1
  obtain ⟨a', -, ha'⟩ := a.2
  obtain ⟨w, hw⟩ := PositiveRealTorus.exists_cocharacterFunctional_eq hA
    (characterLog F (fam.A R).toGrp a')
  refine ⟨map F (fam.A R).toGrp fam.T.toGrp (CommGroupScheme.groupHom f) a',
    RealTorusSpace.cocharacterMapReal f w, ?_, ?_, ?_⟩
  · rw [← hrange]
    exact ⟨w, rfl⟩
  · change map F (fam.A R).toGrp (fam.P R) (fam.a R ≫ fam.l R) a' =
      (a : AdelicGroupPoints F (fam.P R)) at ha'
    rw [← ha']
    simp only [map_apply, GroupScheme.affinePointsTarget_apply]
    rw [Category.assoc, Category.assoc]
    congr 1
    have h := congrArg (fun z : (fam.A R).toGrp ⟶ G => z.hom.hom) hf
    simpa [Category.assoc] using h.symm
  · rw [characterLog_map, ← hw, PositiveRealTorus.cocharacterFunctional_cocharacterMapReal]

/-- For a point `x` of `P_R(𝔸)` and `a ∈ A_R`, `x a y = u a x y` with `u` in the adelic points of
the unipotent radical `U_R`: the commutator of `x` and `a` lies in `U_R(𝔸)`. -/
theorem exists_radical_mul_splitComponent (R : Idx) (a : fam.positiveSplitComponent R)
    {x : AdelicGroupPoints F G} (hx : x ∈ (SubgroupFunctor.range (fam.p R)).carrier _)
    (y : AdelicGroupPoints F G) :
    ∃ u : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU R ≫ fam.p R)),
      x * (map F (fam.P R) G (fam.p R) a.val * y) =
        (u : AdelicGroupPoints F G) * (map F (fam.P R) G (fam.p R) a.val * (x * y)) := by
  obtain ⟨a', -, ha'⟩ := a.2
  have hcomm := fam.commutator_mem_radical_of_splitComponent R _ a' hx
  let b := map F (fam.P R) G (fam.p R) a.val
  have haG : b = map F (fam.A R).toGrp G (fam.a R ≫ fam.l R ≫ fam.p R) a' := by
    change map F (fam.A R).toGrp (fam.P R) (fam.a R ≫ fam.l R) a' =
      (a : AdelicGroupPoints F (fam.P R)) at ha'
    change map F (fam.P R) G (fam.p R) a = _
    rw [← ha', ← map_comp_apply_of_hom, Category.assoc]
  refine ⟨⟨x * b * x⁻¹ * b⁻¹, by rw [haG]; exact hcomm⟩, ?_⟩
  change x * (b * y) = x * b * x⁻¹ * b⁻¹ * (b * (x * y))
  group

end StandardParabolicFamily

namespace ArthurTruncation

open RealTorusSpace ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G

omit [NumberField F] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
private theorem toA0_add' (hT : IsSplitTorus T.toGrp)
    (a b : RealCharacterDual F (Standard.parabolicScheme i ν ∅)) :
    toA0 hT hρ (a + b) = toA0 hT hρ a + toA0 hT hρ b := by
  apply (isPerfPair_of_isSplitTorus hT).bijective_right.injective
  apply LinearMap.ext
  intro m
  obtain ⟨m, rfl⟩ := hρ.surjective m
  change pair T (restrictToTorus F i ν ∅ m) (toA0 hT hρ (a + b)) =
    pair T (restrictToTorus F i ν ∅ m) (toA0 hT hρ a + toA0 hT hρ b)
  rw [map_add, pair_toA0, pair_toA0, pair_toA0, map_add]

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- `H_0(t x) = H_0(t) + H_0(x)` for points `t` of the maximal split torus. -/
theorem height_torus_mul (t : AdelicGroupPoints F T.toGrp) (x : Points) :
    height hi hK hρ (map F T.toGrp G i t * x) =
      height hi hK hρ (map F T.toGrp G i t) + height hi hK hρ x := by
  have hp : map F (Standard.parabolicScheme i ν ∅) G (Standard.parabolicHom i ν ∅)
      (map F T.toGrp (Standard.parabolicScheme i ν ∅) (torusToParabolic F i ν ∅) t) =
        map F T.toGrp G i t := by
    rw [← map_comp_apply_of_hom, torusToParabolic_comp]
  rw [← hp]
  simp only [height, hK.height_map_mul, hK.height_map]
  exact toA0_add' hρ _ _ _

omit [NumberField F] in
private theorem realParameterPairing_cocharacterFunctional' (v : Vstar T) (H : V T) :
    realParameterPairing F T.toGrp v (PositiveRealTorus.cocharacterFunctional H) = pair T v H := by
  induction v using TensorProduct.inductionOn with
  | tmul s χ =>
    rw [realParameterPairing_tmul, PositiveRealTorus.cocharacterFunctional_apply,
      show s ⊗ₜ[ℤ] χ = s • ((1 : ℝ) ⊗ₜ[ℤ] χ) by rw [TensorProduct.smul_tmul', smul_eq_mul,
        mul_one], map_smul, LinearMap.smul_apply, smul_eq_mul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- The height of the image of a torus point whose logarithm is a real cocharacter `v ∈ 𝔞_P`
lies in `𝔞_P`. -/
theorem height_torus_mem_rootAnnihilator {J : Set Roots} (t : AdelicGroupPoints F T.toGrp)
    {v : V T} (hv : v ∈ rootAnnihilator T J)
    (ht : characterLog F T.toGrp t = PositiveRealTorus.cocharacterFunctional v) :
    height hi hK hρ (map F T.toGrp G i t) ∈ rootAnnihilator T J := by
  apply (mem_rootAnnihilator _ _).mpr
  intro α hα
  rw [eval_height_torus, ht, realParameterPairing_cocharacterFunctional', ← eval_eq_pair]
  exact (mem_rootAnnihilator _ _).mp hv α hα

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- The height of the image of a torus point whose logarithm is the functional of a real
cocharacter `v` is `v`. -/
theorem height_torus_eq (t : AdelicGroupPoints F T.toGrp) {v : V T}
    (ht : characterLog F T.toGrp t = PositiveRealTorus.cocharacterFunctional v) :
    height hi hK hρ (map F T.toGrp G i t) = v := by
  have heval (α : Roots) : pair T ((1 : ℝ) ⊗ₜ[ℤ] α) (height hi hK hρ (map F T.toGrp G i t)) =
      pair T ((1 : ℝ) ⊗ₜ[ℤ] α) v := by
    rw [← eval_eq_pair, eval_height_torus, ht,
      realParameterPairing_cocharacterFunctional', ← eval_eq_pair]
  apply (isPerfPair_of_isSplitTorus hi.isSplitSubtorus.1).bijective_right.injective
  apply LinearMap.ext
  intro ξ
  change pair T ξ (height hi hK hρ (map F T.toGrp G i t)) = pair T ξ v
  induction ξ using TensorProduct.inductionOn with
  | tmul s α =>
    rw [show s ⊗ₜ[ℤ] α = s • ((1 : ℝ) ⊗ₜ[ℤ] α) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, heval]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]

omit [IsAffineHom G.X.hom] in
/-- Constant terms along closed subgroups depend only on the closed immersion. -/
private theorem subgroupConstantTerm_congr [IsAffine G.X.left]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] {j j' : H ⟶ G}
    {hj : IsClosedImmersion j.hom.hom.left} {hj' : IsClosedImmersion j'.hom.hom.left} (h : j = j') :
    subgroupConstantTerm F j = subgroupConstantTerm F j' := by
  subst h
  rfl

local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

/-- The constant term along the standard parabolic `Δ_0^P = S ⊆ Δ_0` is the constant term of the
canonical standard parabolic family. -/
theorem constantTerm_eq_familyConstantTerm [IsAffine G.X.left] {S : Finset Roots}
    (hS : S ⊆ simpleFinset ν hG hi) (φ : Points → ℂ) :
    constantTerm F i ν (S : Set Roots) φ = (𝓕).constantTerm ((𝓕).finsetIndex S) φ := by
  have hSΔ : (S : Set Roots) ∩ Δ = S :=
    Set.inter_eq_left.mpr fun _ h => (mem_simpleFinset hG hi).mp (hS h)
  have h1 : (𝓕).constantTerm ((𝓕).finsetIndex S) φ =
      constantTerm F i ν ((S : Set Roots) ∩ Δ) φ := by
    have e : ((𝓕).iU ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S) :
        (𝓕).U ((𝓕).finsetIndex S) ⟶ G) =
        Standard.unipotentHom i ν ((S : Set Roots) ∩ Δ) :=
      Standard.unipotentToParabolic_comp i ν _
    unfold StandardParabolicFamily.constantTerm
    exact congrFun (subgroupConstantTerm_congr e) φ
  rw [h1, hSΔ]

/-- Rational points of the standard parabolic subgroup `P` with `Δ_0^P = SP ⊆ Δ_0` are adelic
points of the parabolic subgroup `P` of the canonical standard parabolic family. -/
theorem mem_range_familyParabolic [IsAffine G.X.left] {SP : Finset Roots}
    (hSP : SP ⊆ simpleFinset ν hG hi) (c : rationalSubgroup F G)
    (hc : c ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (SP : Set Roots))) :
    (c : Points) ∈ (SubgroupFunctor.range ((𝓕).p ((𝓕).finsetIndex SP))).carrier _ := by
  have hSPΔ : (SP : Set Roots) ∩ Δ = SP :=
    Set.inter_eq_left.mpr fun _ h => (mem_simpleFinset hG hi).mp (hSP h)
  have key : ∀ J : Set Roots, (SP : Set Roots) = J →
      (c : Points) ∈ (SubgroupFunctor.range (Standard.parabolicHom i ν J)).carrier _ := by
    rintro J rfl
    rw [mem_parabolicRationalSubgroup_iff] at hc
    obtain ⟨y, hy⟩ := hc
    exact SubgroupFunctor.mem_range.mpr
      ⟨_, by simpa [map_apply, GroupScheme.affinePointsTarget_apply] using hy⟩
  exact key _ hSPΔ.symm

omit [Mono (Over.Hom.left i.hom.hom)] in
/-- The logarithm of a point `a` of the parabolic `P_J` of the canonical family is the image of
`H_0(a)` in `Hom(X(P_J), ℝ)`. -/
theorem characterLog_eq_toCharacterDual_height [IsAffine G.X.left]
    (J : Langlands.Global.StandardIndex F G i ν) (a : AdelicGroupPoints F ((𝓕).P J)) :
    characterLog F ((𝓕).P J) a =
      toCharacterDual F i ν J.1 (height hi hK hρ (map F ((𝓕).P J) G ((𝓕).p J) a)) := by
  have : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
  rw [toCharacterDual_height hG hi hν hK hρ J.2]
  exact ((isIwasawaCompact_standard hG hi hν hK J.2).height_map a).symm

omit [Mono (Over.Hom.left i.hom.hom)] in
/-- `H_0` is unchanged by left multiplication with adelic points of the unipotent radical of a
standard parabolic subgroup of the canonical family. -/
theorem height_familyRadical_mul [IsAffine G.X.left] {SR : Finset Roots}
    (u : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU ((𝓕).finsetIndex SR) ≫ (𝓕).p ((𝓕).finsetIndex SR))))
    (z : Points) :
    height hi hK hρ ((u : Points) * z) = height hi hK hρ z := by
  have e : ((𝓕).iU ((𝓕).finsetIndex SR) ≫ (𝓕).p ((𝓕).finsetIndex SR) :
      (𝓕).U ((𝓕).finsetIndex SR) ⟶ G) =
      Standard.unipotentHom i ν ((SR : Set Roots) ∩ Δ) :=
    Standard.unipotentToParabolic_comp i ν _
  have hu : (u : Points) ∈ AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (Standard.unipotentHom i ν ((SR : Set Roots) ∩ Δ))) := by
    have h := u.2
    generalize (u : Points) = w at h ⊢
    rw [e] at h
    exact h
  exact Idempotence.height_radical_mul hG hi hν hK hρ Set.inter_subset_right ⟨u, hu⟩ z

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
/-- `τ̂_{P_1}^{P_2}(v + H) = τ̂_{P_1}^{P_2}(H)` for `v ∈ 𝔞_{P_2}`. -/
theorem tauHat_add_of_mem_rootAnnihilator {J₁ J₂ : Set Roots} (hJ₂ : J₂ ⊆ Δ) {v : V T}
    (hv : v ∈ rootAnnihilator T J₂) (H : V T) :
    ArthurRelative.tauHat hG hi ν D J₁ J₂ (v + H) = ArthurRelative.tauHat hG hi ν D J₁ J₂ H := by
  classical
  have hw (β : Roots) : ArthurRelative.weight hG hi ν D J₂ β (v + H) =
      ArthurRelative.weight hG hi ν D J₂ β H := by
    rw [map_add, ArthurRelative.weight_eq_zero_of_mem_rootAnnihilator hG hi ν D J₂ β hv, zero_add]
  rw [ArthurRelative.tauHat_eq hG hi D J₁ hJ₂ (v + H), ArthurRelative.tauHat_eq hG hi D J₁ hJ₂ H]
  exact if_congr (forall₂_congr fun β _ => by rw [hw β]) rfl rfl

/-- **One term of the relative truncation along `A_R`.** Let `S ⊆ R ⊆ Q` be standard parabolic
subgroups (`Δ_0^S = S`, `Δ_0^R = SR`, `Δ_0^Q = SQ`), `φ` a continuous function on
`U_Q(𝔸) M_Q(F) \ G(𝔸)`, `δ ∈ R(F)`, `a ∈ A_R` and `y ∈ G(𝔸)`. Then
`φ_S(δ a y) τ̂_S^R(H_0(δ a y) − T) = φ_S(a δ y) τ̂_S^R(H_0(δ y) − T)`. -/
theorem relativeTruncation_term_splitComponent [IsAffine G.X.left] {S SR SQ : Finset Roots}
    (hS : S ⊆ SR) (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    {φ : Points → ℂ} (hc : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p ((𝓕).finsetIndex SQ))
      ((𝓕).iU ((𝓕).finsetIndex SQ)) ((𝓕).l ((𝓕).finsetIndex SQ))) φ)
    (δ : rationalSubgroup F G)
    (hδ : δ ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (SR : Set Roots)))
    (a : (𝓕).positiveSplitComponent ((𝓕).finsetIndex SR)) (y : Points) :
    constantTerm F i ν (S : Set Roots) φ ((δ : Points) *
        (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val * y)) *
      (ArthurRelative.tauHat hG hi ν D (S : Set Roots) (SR : Set Roots)
        (height hi hK hρ ((δ : Points) *
          (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val * y)) -
            Tp) : ℂ) =
    (𝓕).constantTerm ((𝓕).finsetIndex S) φ
        (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val *
          ((δ : Points) * y)) *
      (ArthurRelative.tauHat hG hi ν D (S : Set Roots) (SR : Set Roots)
        (height hi hK hρ ((δ : Points) * y) - Tp) : ℂ) := by
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hSS : S ⊆ simpleFinset ν hG hi := hS.trans hSR
  have hSRΔ : (SR : Set Roots) ∩ Δ = SR :=
    Set.inter_eq_left.mpr fun _ h => (mem_simpleFinset hG hi).mp (hSR h)
  have hle (A B : Finset Roots) (h : A ⊆ B) : (𝓕).finsetIndex A ≤ (𝓕).finsetIndex B := by
    change (A : Set Roots) ∩ Δ ⊆ (B : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr h)
  obtain ⟨u, hu⟩ := (𝓕).exists_radical_mul_splitComponent ((𝓕).finsetIndex SR) a
    (mem_range_familyParabolic hG hi hν hSR δ hδ) y
  rw [hu, constantTerm_eq_familyConstantTerm hG hi hν hSS]
  obtain ⟨-, hφSinv⟩ :=
    (𝓕).constantTerm_continuous_and_invariant (hle S SQ (hS.trans hRQ)) hc hinv
  have h1 : (𝓕).constantTerm ((𝓕).finsetIndex S) φ ((u : Points) *
      (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val *
        ((δ : Points) * y))) =
      (𝓕).constantTerm ((𝓕).finsetIndex S) φ
        (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val *
          ((δ : Points) * y)) := by
    apply hφSinv
    apply Subgroup.mem_sup_left
    have hmem := (𝓕).radical_le_of_le (hle S SR hS) _ u.2
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp hmem
    exact ⟨v, by simpa [map_apply] using hv⟩
  obtain ⟨t, v, hv, hat, htv⟩ :=
    (𝓕).exists_torus_of_positiveSplitComponent ((𝓕).finsetIndex SR) a
  have hv' : v ∈ rootAnnihilator T (SR : Set Roots) := by
    have h : v ∈ rootAnnihilator T ((SR : Set Roots) ∩ Δ) := hv
    rwa [hSRΔ] at h
  have h2 : height hi hK hρ ((u : Points) *
      (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val *
        ((δ : Points) * y))) =
      height hi hK hρ (map F T.toGrp G i t) + height hi hK hρ ((δ : Points) * y) := by
    rw [height_familyRadical_mul hG hi hν hK hρ, hat]
    exact height_torus_mul hi hK hρ t _
  rw [h1, h2, add_sub_assoc, tauHat_add_of_mem_rootAnnihilator hG hi D
    (fun _ h => (mem_simpleFinset hG hi).mp (hSR h))
    (height_torus_mem_rootAnnihilator hi hK hρ t hv' htv)]

omit [NumberField F] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- A pointwise finite sum of functions in a submodule lies in the submodule. -/
theorem fun_sum_mem {Ix Dom : Type*} {M : Submodule ℂ (Dom → ℂ)} (s : Finset Ix) (h : Ix → Dom → ℂ)
    (hh : ∀ j ∈ s, h j ∈ M) : (fun a => ∑ j ∈ s, h j a) ∈ M := by
  have e : (fun a => ∑ j ∈ s, h j a) = ∑ j ∈ s, h j := (Finset.sum_fn s h).symm
  rw [e]
  exact Submodule.sum_mem _ hh

/-- **The relative truncation along `A_R`.** Let `R ⊆ Q` be standard parabolic subgroups
(`Δ_0^R = SR ⊆ SQ = Δ_0^Q`) and `φ` a continuous function on `U_Q(𝔸) M_Q(F) \ G(𝔸)` whose
constant term along `R` is `φ_R = ∑_j f_j` with `A_R`-orbits `f_j(a y) = a^{λ_j} p_{j,y}(log a)`,
`deg p_{j,y} ≤ n`. Then for every `y ∈ G(𝔸)` the function `a ↦ Λ^{T,R} φ(a y)` on `A_R` lies in
`splitOrbitSpace R λ n`. -/
theorem relativeTruncation_mem_splitOrbitSpace [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    {φ : Points → ℂ} (hc : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p ((𝓕).finsetIndex SQ))
      ((𝓕).iU ((𝓕).finsetIndex SQ)) ((𝓕).l ((𝓕).finsetIndex SQ))) φ)
    {k n : ℕ} {lam : Fin k → ComplexCharacterParameter F ((𝓕).P ((𝓕).finsetIndex SR))}
    {f : Fin k → Points → ℂ}
    (hf : ∀ j, (𝓕).HasPolynomialOrbit ((𝓕).finsetIndex SR) (lam j) n (f j))
    (hdec : (𝓕).constantTerm ((𝓕).finsetIndex SR) φ = ∑ j, f j) (y : Points) :
    (fun a : (𝓕).positiveSplitComponent ((𝓕).finsetIndex SR) =>
      relativeTruncation hG hi D hK hρ SR Tp φ
        (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val * y)) ∈
      (𝓕).splitOrbitSpace ((𝓕).finsetIndex SR) lam n := by
  classical
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hle (A B : Finset Roots) (h : A ⊆ B) : (𝓕).finsetIndex A ≤ (𝓕).finsetIndex B := by
    change (A : Set Roots) ∩ Δ ⊆ (B : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr h)
  obtain ⟨hgc, hginv⟩ := (𝓕).constantTerm_continuous_and_invariant (hle SR SQ hRQ) hc hinv
  have hrad : (𝓕).IsRadicalInvariant ((𝓕).finsetIndex SR)
      ((𝓕).constantTerm ((𝓕).finsetIndex SR) φ) := by
    intro u g
    apply hginv
    apply Subgroup.mem_sup_left
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp u.2
    exact ⟨v, by simpa [AdelicGroupPoints.map_apply] using hv⟩
  unfold relativeTruncation
  refine fun_sum_mem _ _ fun S hS => ?_
  have hS' : S ⊆ SR := Finset.mem_powerset.mp hS
  have hSle := hle S SR hS'
  refine Submodule.smul_mem _ ((-1 : ℂ) ^ (SR.card - S.card)) ?_
  -- finitely many cosets contribute
  set s := (relative_tauHat_finite hG hi hν D hK hρ hS' hSR Tp y).toFinset with hs_def
  have hterm (a : (𝓕).positiveSplitComponent ((𝓕).finsetIndex SR)) :
      (∑' c : RelativeCosets (F := F) (i := i) (ν := ν) (S : Set Roots) (SR : Set Roots),
        constantTerm F i ν (S : Set Roots) φ
            ((((Quotient.out c : parabolicRationalSubgroup F
              (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points) *
              (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val * y)) *
          (ArthurRelative.tauHat hG hi ν D (S : Set Roots) (SR : Set Roots)
            (height hi hK hρ ((((Quotient.out c : parabolicRationalSubgroup F
              (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points) *
              (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val * y))
              - Tp) : ℂ)) =
      ∑ c ∈ s, (𝓕).constantTerm ((𝓕).finsetIndex S) ((𝓕).constantTerm ((𝓕).finsetIndex SR) φ)
          (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val *
            ((((Quotient.out c : parabolicRationalSubgroup F
              (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points) * y)) *
        (ArthurRelative.tauHat hG hi ν D (S : Set Roots) (SR : Set Roots)
          (height hi hK hρ ((((Quotient.out c : parabolicRationalSubgroup F
            (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points) * y)
            - Tp) : ℂ) := by
    have htrans : (𝓕).constantTerm ((𝓕).finsetIndex S)
        ((𝓕).constantTerm ((𝓕).finsetIndex SR) φ) = (𝓕).constantTerm ((𝓕).finsetIndex S) φ :=
      (𝓕).constantTerm_constantTerm_of_le_of_rationalParabolicInvariant hSle hc
        (fun x hx g => hinv x
          ((𝓕).rationalImage_le_parabolicQuotientSubgroup_of_le (hle S SQ (hS'.trans hRQ)) hx) g)
    rw [htrans]
    rw [tsum_congr fun c => relativeTruncation_term_splitComponent hG hi hν D hK hρ hS' hRQ hSQ Tp
      hc hinv _ (Quotient.out c).2 a y]
    apply tsum_eq_sum
    intro c hc'
    have h0 : ArthurRelative.tauHat hG hi ν D (S : Set Roots) (SR : Set Roots)
        (height hi hK hρ ((((Quotient.out c : parabolicRationalSubgroup F
          (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points) * y)
          - Tp) = 0 := by
      by_contra hne
      exact hc' ((Set.Finite.mem_toFinset _).mpr (Function.mem_support.mpr hne))
    rw [h0, Int.cast_zero, mul_zero]
  have hfun : (fun a : (𝓕).positiveSplitComponent ((𝓕).finsetIndex SR) =>
      ∑' c : RelativeCosets (F := F) (i := i) (ν := ν) (S : Set Roots) (SR : Set Roots),
        constantTerm F i ν (S : Set Roots) φ
            ((((Quotient.out c : parabolicRationalSubgroup F
              (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points) *
              (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val * y)) *
          (ArthurRelative.tauHat hG hi ν D (S : Set Roots) (SR : Set Roots)
            (height hi hK hρ ((((Quotient.out c : parabolicRationalSubgroup F
              (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points) *
              (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val * y))
              - Tp) : ℂ)) =
      fun a => ∑ c ∈ s, (𝓕).constantTerm ((𝓕).finsetIndex S)
          ((𝓕).constantTerm ((𝓕).finsetIndex SR) φ)
          (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val *
            ((((Quotient.out c : parabolicRationalSubgroup F
              (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points) * y)) *
        (ArthurRelative.tauHat hG hi ν D (S : Set Roots) (SR : Set Roots)
          (height hi hK hρ ((((Quotient.out c : parabolicRationalSubgroup F
            (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points) * y)
            - Tp) : ℂ) :=
    funext hterm
  rw [hfun]
  refine fun_sum_mem _ _ fun c _ => ?_
  have hmem := (𝓕).constantTerm_mem_splitOrbitSpace hSle hf
    (g := (𝓕).constantTerm ((𝓕).finsetIndex SR) φ)
    ⟨hrad, fun g => (𝓕).integrable_constantTermIntegrand_of_le _ _ hSle hgc hginv g⟩ hdec
    ((((Quotient.out c : parabolicRationalSubgroup F
      (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points) * y)
  have hsm := Submodule.smul_mem _ ((ArthurRelative.tauHat hG hi ν D (S : Set Roots)
    (SR : Set Roots) (height hi hK hρ ((((Quotient.out c : parabolicRationalSubgroup F
      (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points) * y)
        - Tp) : ℂ)) hmem
  convert hsm using 1
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The relative truncation is left invariant under `N_R(𝔸)`.** For `R ⊆ Q` and a continuous
function `φ` on `U_Q(𝔸) M_Q(F) \ G(𝔸)`, `Λ^{T,R} φ(u x) = Λ^{T,R} φ(x)` for every adelic point `u`
of the unipotent radical of `R`. -/
theorem relativeTruncation_familyRadical_mul [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    {φ : Points → ℂ} (hc : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p ((𝓕).finsetIndex SQ))
      ((𝓕).iU ((𝓕).finsetIndex SQ)) ((𝓕).l ((𝓕).finsetIndex SQ))) φ)
    (u : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU ((𝓕).finsetIndex SR) ≫ (𝓕).p ((𝓕).finsetIndex SR))))
    (x : Points) :
    relativeTruncation hG hi D hK hρ SR Tp φ ((u : Points) * x) =
      relativeTruncation hG hi D hK hρ SR Tp φ x := by
  classical
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hle (A B : Finset Roots) (h : A ⊆ B) : (𝓕).finsetIndex A ≤ (𝓕).finsetIndex B := by
    change (A : Set Roots) ∩ Δ ⊆ (B : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr h)
  unfold relativeTruncation
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S ⊆ SR := Finset.mem_powerset.mp hS
  have hSS : S ⊆ simpleFinset ν hG hi := hS'.trans hSR
  obtain ⟨-, hφSinv⟩ :=
    (𝓕).constantTerm_continuous_and_invariant (hle S SQ (hS'.trans hRQ)) hc hinv
  have key : ∀ δ : Points,
      δ ∈ (SubgroupFunctor.range ((𝓕).p ((𝓕).finsetIndex SR))).carrier _ →
      constantTerm F i ν (S : Set Roots) φ (δ * ((u : Points) * x)) *
          (ArthurRelative.tauHat hG hi ν D (S : Set Roots) (SR : Set Roots)
            (height hi hK hρ (δ * ((u : Points) * x)) - Tp) : ℂ) =
        constantTerm F i ν (S : Set Roots) φ (δ * x) *
          (ArthurRelative.tauHat hG hi ν D (S : Set Roots) (SR : Set Roots)
            (height hi hK hρ (δ * x) - Tp) : ℂ) := by
    intro δ hδ
    obtain ⟨xP, hxP⟩ := SubgroupFunctor.mem_range.mp hδ
    have hδ' : δ = map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) xP := by
      rw [← hxP]
      simp [map_apply, GroupScheme.affinePointsTarget_apply]
    have hw := conj_mem_adelicPoints_range ((𝓕).p ((𝓕).finsetIndex SR))
      ((𝓕).iU ((𝓕).finsetIndex SR)) ((𝓕).isUnipotentRadical ((𝓕).finsetIndex SR)).1.isNormal xP u.2
    let w : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range ((𝓕).iU ((𝓕).finsetIndex SR) ≫ (𝓕).p ((𝓕).finsetIndex SR))) :=
      ⟨_, hw⟩
    have hdec : δ * ((u : Points) * x) = (w : Points) * (δ * x) := by
      change δ * ((u : Points) * x) =
        map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) xP * (u : Points) *
          (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) xP)⁻¹ * (δ * x)
      rw [hδ']
      group
    rw [hdec, constantTerm_eq_familyConstantTerm hG hi hν hSS,
      height_familyRadical_mul hG hi hν hK hρ w]
    congr 1
    apply hφSinv
    apply Subgroup.mem_sup_left
    have hmem := (𝓕).radical_le_of_le (hle S SR hS') _ hw
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp hmem
    exact ⟨v, by simpa [map_apply, w] using hv⟩
  congr 1
  exact tsum_congr fun c => key _ (mem_range_familyParabolic hG hi hν hSR _ (Quotient.out c).2)

/-- **Expansion of the split-component integrand.** Under the hypotheses of
`relativeTruncation_mem_splitOrbitSpace`, and with `ψ_R = ∑_{j'} f'_{j'}` for functions with
polynomial orbits of degree at most `n` and exponents `λ'_{j'}`, for every `y` there are
polynomials `p_j`, `q_{j'}` of degree at most `n` on `𝔞_R` such that for all `a ∈ A_R`
`Λ^{T,R} φ(a y) conj(ψ_R(a y)) a^{−2ρ_R} = ∑_{j,j'} a^{λ_j + λ̄'_{j'} − 2ρ_R} p_j(log a) conj(q_{j'}(log a))`. -/
theorem relativeTruncation_mul_conj_constantTerm_expansion [IsAffine G.X.left]
    {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    {φ ψ : Points → ℂ} (hc : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p ((𝓕).finsetIndex SQ))
      ((𝓕).iU ((𝓕).finsetIndex SQ)) ((𝓕).l ((𝓕).finsetIndex SQ))) φ)
    {k k' n : ℕ} {lam : Fin k → ComplexCharacterParameter F ((𝓕).P ((𝓕).finsetIndex SR))}
    {lam' : Fin k' → ComplexCharacterParameter F ((𝓕).P ((𝓕).finsetIndex SR))}
    {f : Fin k → Points → ℂ} {f' : Fin k' → Points → ℂ}
    (hf : ∀ j, (𝓕).HasPolynomialOrbit ((𝓕).finsetIndex SR) (lam j) n (f j))
    (hf' : ∀ j, (𝓕).HasPolynomialOrbit ((𝓕).finsetIndex SR) (lam' j) n (f' j))
    (hdec : (𝓕).constantTerm ((𝓕).finsetIndex SR) φ = ∑ j, f j)
    (hdec' : (𝓕).constantTerm ((𝓕).finsetIndex SR) ψ = ∑ j, f' j) (y : Points) :
    ∃ (p : Fin k → (RealCharacterDual F ((𝓕).P ((𝓕).finsetIndex SR)) → ℂ))
      (q : Fin k' → (RealCharacterDual F ((𝓕).P ((𝓕).finsetIndex SR)) → ℂ)),
      (∀ j, p j ∈ polynomialFunctions (RealCharacterDual F ((𝓕).P ((𝓕).finsetIndex SR))) n) ∧
      (∀ j, q j ∈ polynomialFunctions (RealCharacterDual F ((𝓕).P ((𝓕).finsetIndex SR))) n) ∧
      ∀ a : (𝓕).positiveSplitComponent ((𝓕).finsetIndex SR),
        relativeTruncation hG hi D hK hρ SR Tp φ
            (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val * y) *
          (starRingEnd ℂ) ((𝓕).constantTerm ((𝓕).finsetIndex SR) ψ
            (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val * y)) *
          parameterPower F ((𝓕).P ((𝓕).finsetIndex SR))
            (-((2 : ℂ) • halfModulusParameter F ((𝓕).P ((𝓕).finsetIndex SR)))) a.val =
        ∑ j, ∑ j', parameterPower F ((𝓕).P ((𝓕).finsetIndex SR))
            (lam j + parameterConj F ((𝓕).P ((𝓕).finsetIndex SR)) (lam' j') -
              (2 : ℂ) • halfModulusParameter F ((𝓕).P ((𝓕).finsetIndex SR))) a.val *
          (p j (characterLog F ((𝓕).P ((𝓕).finsetIndex SR)) a.val) *
            (starRingEnd ℂ) (q j' (characterLog F ((𝓕).P ((𝓕).finsetIndex SR)) a.val))) := by
  classical
  obtain ⟨p, hp, hpe⟩ := (𝓕).exists_eq_sum_splitOrbitMap_of_mem _
    (relativeTruncation_mem_splitOrbitSpace hG hi hν D hK hρ hRQ hSQ Tp hc hinv hf hdec y)
  choose q hq hqe using fun j => (𝓕).exists_eq_splitOrbitMap_of_hasPolynomialOrbit _ (hf' j) y
  refine ⟨p, q, hp, hq, fun a => ?_⟩
  have h1 := congrFun hpe a
  have h2 : (𝓕).constantTerm ((𝓕).finsetIndex SR) ψ
      (map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) a.val * y) =
      ∑ j', (𝓕).splitOrbitMap _ (lam' j') (q j') a := by
    rw [hdec', Finset.sum_apply]
    exact Finset.sum_congr rfl fun j' _ => congrFun (hqe j') a
  simp only [Finset.sum_apply] at h1
  rw [h1, h2, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp only [StandardParabolicFamily.splitOrbitMap, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
    StandardParabolicFamily.conj_parameterPower]
  rw [sub_eq_add_neg, InducedInnerProductIntegrable.parameterPower_add,
    InducedInnerProductIntegrable.parameterPower_add]
  ring

end ArthurTruncation

end Langlands.Global
