import Langlands.Global.LocalWavePacketMainTermWallStatement
import Langlands.Global.AdelicStandardIntertwiningWallShiftStatement
import Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionStatement
import Langlands.Global.AdelicIntertwiningCocycleStatement
import Langlands.Global.AdelicIntertwiningImaginaryUnitarityStatement
import Langlands.Global.AdelicIntertwiningRepresentativeProof
import Langlands.Global.AdelicSymmetricFamilyGram
import Langlands.Global.AdelicWavePacketIsometryReduction
import Langlands.Global.AdelicInducedInnerProductIntegrableProof
import Langlands.Global.AdelicWavePacketStandardChamber
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Global.AdelicWeylFamilyCounting
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Analysis.Meromorphic.RootFactorization
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicIntertwiningElementaryChainStatement
import Langlands.Global.LocalWavePacketStandardRegularity

/-! # The wall relation of Lapid's main-term inner products from four inputs

Lapid 2011, §8, p.328, after Arthur 1982, §§1–2, pp.1298–1299: the inner products of the main
term agree along a wall, by the cocycle relation, the invariance of `M(s, ·)` along the wall and
the unitarity of `M(s, ·)` on the imaginary axis.

* `WavePacketMainTermWallReductionStatement`: the expansion, cocycle, unitarity and wall-shift
  inputs imply `WavePacketMainTermWallStatement`.
* `wavePacketMainTermWallReduction`: its proof.

The lemmas of the namespace `Langlands.Global.MainTermWall` are the steps of the proof:
`side_a` and `side_b` (expansions of the two sides), `wall_step` (invariance along the wall),
`gram_step` (unitarity on finite combinations) and `main_identity` (their combination). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Filter Set
open scoped CategoryTheory.MonObj TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Global.MainTermWall

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

section Generic

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

omit [AddCommGroup X] [Module ℂ X] in
/-- Finitely many thresholds of a monotone family of regions have a common threshold. -/
theorem exists_common_threshold {Ix : Type*} [Fintype Ix] (reg : ℝ → X → Prop)
    (hmono : ∀ ⦃R R' : ℝ⦄, R ≤ R' → ∀ ⦃x⦄, reg R' x → reg R x) {Q : Ix → X → Prop}
    (h : ∀ l, ∃ R : ℝ, ∀ x, reg R x → Q l x) :
    ∃ R : ℝ, ∀ x, reg R x → ∀ l, Q l x := by
  classical
  choose R hR using h
  refine ⟨∑ l, |R l|, fun x hx l => hR l x (hmono ?_ hx)⟩
  exact (le_abs_self (R l)).trans
    (Finset.single_le_sum (f := fun l => |R l|) (fun l _ => abs_nonneg (R l))
      (Finset.mem_univ l))

/-- A finite family meromorphic in coordinates on `D` is meromorphic in coordinates on a domain
`D' ⊇ D` open and dense in coordinates. -/
theorem exists_openDense_domain' {Ix : Type*} [Fintype Ix] {c : Ix → X → ℂ} {D : Set X}
    (h : ∀ a, IsMeromorphicInCoordinatesOn (c a) D) :
    ∃ D' : Set X, D ⊆ D' ∧ IsOpenDenseInCoordinates D' ∧
      ∀ a, IsMeromorphicInCoordinatesOn (c a) D' := by
  rcases isEmpty_or_nonempty Ix with hIx | ⟨⟨a₀⟩⟩
  · exact ⟨univ, subset_univ _, isOpenDenseInCoordinates_univ, fun a => isEmptyElim a⟩
  · exact ⟨D, subset_rfl, (h a₀).isOpenDenseInCoordinates, h⟩

/-- `λ ↦ ∑ a, c a λ * y a` is meromorphic in coordinates on an open dense common domain. -/
theorem isMeromorphic_sum_mul_const [FiniteDimensional ℂ X] {Ix : Type*} [Fintype Ix]
    {c : Ix → X → ℂ} {D : Set X} (hD : IsOpenDenseInCoordinates D)
    (h : ∀ a, IsMeromorphicInCoordinatesOn (c a) D) (y : Ix → ℂ) :
    IsMeromorphicInCoordinatesOn (fun x => ∑ a, c a x * y a) D :=
  isMeromorphicInCoordinatesOn_sum' Finset.univ hD fun a _ => (h a).mul_const' hD (y a)

/-- `λ ↦ ∑ l, ∑ a, b l λ * c l a λ * y l a` is meromorphic in coordinates on an open dense common
domain of the `c l a` when the `b l` are entire. -/
theorem isMeromorphic_weighted_sum [FiniteDimensional ℂ X] {κ Ix : Type*} [Fintype κ]
    [Fintype Ix] {b : κ → X → ℂ} {c : κ → Ix → X → ℂ} {D : Set X}
    (hD : IsOpenDenseInCoordinates D) (hb : ∀ l, IsMeromorphicInCoordinatesOn (b l) univ)
    (h : ∀ l a, IsMeromorphicInCoordinatesOn (c l a) D) (y : κ → Ix → ℂ) :
    IsMeromorphicInCoordinatesOn (fun x => ∑ l, ∑ a, b l x * c l a x * y l a) D := by
  refine isMeromorphicInCoordinatesOn_sum' Finset.univ hD fun l _ =>
    isMeromorphicInCoordinatesOn_sum' Finset.univ hD fun a _ => ?_
  have hm : IsMeromorphicInCoordinatesOn (fun x => b l x * c l a x) D :=
    ((hb l).mul (h l a)).congr_mono hD (fun x hx => ⟨mem_univ x, hx⟩) fun _ _ => rfl
  exact hm.mul_const' hD (y l a)

/-- Expansions of the members of a finite family, with a uniform domain, can be rewritten with one
shared family of vectors: the vectors of all members are indexed together and each member's
coefficients are padded by zero. -/
theorem exists_shared_expansions {Y Ix : Type*} [Fintype Ix] [DecidableEq Ix]
    (Z : Set X) (Pr : (Y → ℂ) → Prop) (Mv : Ix → X → Y → ℂ) (reg : ℝ → X → Prop)
    (h : ∀ s, ∃ (k : ℕ) (ψ : Fin k → Y → ℂ) (coeff : Fin k → X → ℂ) (D : Set X),
      (∀ q, Pr (ψ q)) ∧ Z ⊆ D ∧ (∀ q, IsMeromorphicInCoordinatesOn (coeff q) D) ∧
        ∃ R : ℝ, ∀ lam, reg R lam → ∀ g, Mv s lam g = ∑ q, coeff q lam * ψ q g) :
    ∃ (m : ℕ) (χ : Fin m → Y → ℂ) (coeff : Ix → Fin m → X → ℂ) (D : Set X),
      (∀ q, Pr (χ q)) ∧ Z ⊆ D ∧ (∀ s q, IsMeromorphicInCoordinatesOn (coeff s q) D) ∧
        ∀ s, ∃ R : ℝ, ∀ lam, reg R lam → ∀ g, Mv s lam g = ∑ q, coeff s q lam * χ q g := by
  obtain ⟨m, ψ, coeff, D, hPr, hZ, hmero, hagree⟩ :=
    Langlands.Global.exists_uniform_expansions Z Pr Mv reg h
  let E := Fintype.equivFin (Ix × Fin m)
  refine ⟨Fintype.card (Ix × Fin m), fun q => ψ (E.symm q).1 (E.symm q).2,
    fun s q lam => if (E.symm q).1 = s then coeff s (E.symm q).2 lam else 0, D,
    fun q => hPr _ _, hZ, fun s q => ?_, fun s => ?_⟩
  · by_cases hq : (E.symm q).1 = s
    · simp only [hq, ite_true]
      exact hmero s _
    · simp only [hq, ite_false]
      exact Langlands.Global.isMeromorphicInCoordinatesOn_const_zero (hmero s (E.symm q).2)
  · obtain ⟨R, hR⟩ := hagree s
    refine ⟨R, fun lam hlam g => ?_⟩
    have hE := Equiv.sum_comp E.symm
      (fun p : Ix × Fin m => (if p.1 = s then coeff s p.2 lam else 0) * ψ p.1 p.2 g)
    dsimp only at hE ⊢
    rw [hR lam hlam g, hE, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'
      simp [hs']
    · intro hs
      exact absurd (Finset.mem_univ s) hs

end Generic

section Group

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)

local notation "I" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" S "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) S)
local notation "L[" S "]" => Standard.leviScheme i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) S)
local notation "U[" S "]" => Standard.unipotentScheme i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) S)
local notation "p[" S "]" => Standard.parabolicHom i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) S)
local notation "l[" S "]" => Standard.leviToParabolic i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) S)
local notation "u[" S "]" => Standard.unipotentToParabolic i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) S)

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The roots of a standard index are simple roots. -/
theorem roots_subset_simple (S : I) : S.roots ⊆ simpleRelativeRoots i ν := fun _ hα =>
  (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hα)

include hG hi in
omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Two functions meromorphic in coordinates that agree on a standard chamber
`⟨Re λ, α^∨⟩ > R` (`α ∈ Δ_0 ∖ J`) agree on their common domain of holomorphy. -/
theorem eqOn_of_standardRegular (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    (J : I) (πJ : P[J] ⟶ L[J]) (hπJ : l[J] ≫ πJ = 𝟙 L[J])
    {f₁ f₂ : ComplexCharacterParameter F P[J] → ℂ}
    {D₁ D₂ : Set (ComplexCharacterParameter F P[J])}
    (h₁ : IsMeromorphicInCoordinatesOn f₁ D₁) (h₂ : IsMeromorphicInCoordinatesOn f₂ D₂)
    (h : ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → f₁ lam = f₂ lam) :
    EqOn f₁ f₂ (D₁ ∩ D₂) := by
  obtain ⟨R, hR⟩ := h
  have := h₁.1
  let e := (Module.finBasis ℂ (ComplexCharacterParameter F P[J])).equivFun.symm
  obtain ⟨lam, hlam⟩ := exists_standardRegularParameter hG hi D J.roots hν
    (roots_subset_simple hG hi J) πJ hπJ R
  refine h₁.eqOn_of_eqOn_open h₂ e (isOpen_standardRegularRegion hG hi D J.roots R e)
    ⟨e.symm lam, by simpa using hlam⟩ ?_
  intro z hz
  exact hR _ hz.1

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Standard regularity is monotone in the depth. -/
theorem isStandardRegularParameter_mono (D : RelativeRootReflectionData i)
    (J : Set (characterLattice T)) {R R' : ℝ} (hRR' : R ≤ R')
    {lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)}
    (h : IsStandardRegularParameter D J R' lam) : IsStandardRegularParameter D J R lam :=
  fun α hα hαJ => hRR'.trans_lt (h α hα hαJ)

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Standard regularity depends only on the real part, so it is unchanged by imaginary
translations. -/
theorem isStandardRegularParameter_add_imaginary (D : RelativeRootReflectionData i)
    (J : Set (characterLattice T)) (R : ℝ)
    (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J))
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J)) :
    IsStandardRegularParameter D J R (lam + imaginaryParameter F _ y) ↔
      IsStandardRegularParameter D J R lam := by
  unfold IsStandardRegularParameter
  rw [map_add, parameterRealPart_imaginaryParameter, add_zero]

variable (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {A : ArthurTruncation.StandardIndex hG hi ν → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
    (A S).toGrp ⟶ Standard.leviScheme i ν S.roots}
  (r : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
    ParabolicRootPresentation (Standard.parabolicHom i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (a S))
  [∀ S, Mono (r S).data.i.hom.hom.left] [∀ S, Fintype (relativeWeylGroup (r S).data.i)]
  [∀ S, Mono (CommGroupScheme.groupHom (r S).data.f).hom.hom.left]
  (hA : ∀ S, IsSplitTorus (A S).toGrp) (hT : ∀ S, IsSplitTorus (r S).data.T.toGrp)
  (hcompare : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (R : ℝ), ∃ R' : ℝ, ∀ lam,
    IsStandardRegularParameter D S.roots R' lam → (r S).IsRegularParameter (hA S) (hT S) R lam)
  (π : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
    Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)
  (hπ : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
    Standard.leviToParabolic i ν S.roots ≫ π S = 𝟙 (Standard.leviScheme i ν S.roots))
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
    IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  (hKmax : IsMaximalCompactSubgroup F G K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (hρ : IsClosedSubgroup rho)

include hν D r hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ

-- The lemmas below share one parameter list; not every lemma uses every parameter.
set_option linter.unusedSectionVars false

/-- Sesquilinearity of the inner product `(·,·)_S` of `A^2_S` on finite spans. -/
theorem sesq (S : I) (μS : Measure (AdelicGroupPoints F L[S])) [μS.IsHaarMeasure]
    (hμS : IsIwasawaCompatibleMeasure K (hK S).isCompact p[S] u[S] l[S] μS)
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[S]) (β : (Fin n → ℝ) → ℝ)
    (hβc : Continuous β) (hβs : HasCompactSupport β)
    {X Y : Type*} [Fintype X] [Fintype Y] (x : X → ℂ) (f : X → AdelicGroupPoints F G → ℂ)
    (y : Y → ℂ) (h : Y → AdelicGroupPoints F G → ℂ)
    (hf : ∀ a, IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc p[S] u[S] l[S]
      (f a))
    (hh : ∀ b, IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc p[S] u[S] l[S]
      (h b)) :
    inducedInnerProduct K (hK S).isCompact p[S] l[S] μS e β (fun g => ∑ a, x a * f a g)
        (fun g => ∑ b, y b * h b g) =
      ∑ a, ∑ b, x a * (starRingEnd ℂ) (y b) *
        inducedInnerProduct K (hK S).isCompact p[S] l[S] μS e β (f a) (h b) := by
  have hU := (Standard.parabolicStructure i ν hG hi hν S.roots (roots_subset_simple hG hi S)).2.2.1
  have hInt := inducedInnerProductIntegrable F G P[S] L[S] U[S] (A S) p[S] u[S] l[S] (a S) (r S)
    (hA S) (hT S) (π S) hG hU (hπ S) K (hK S) rho hsmooth hcalc hKmax hρ μS hμS e β hβc hβs
  exact AdelicGroupPoints.inducedInnerProduct_sum_sum K (hK S).isCompact p[S] l[S] μS e β x f y h
    (fun a b => hInt (f a) (h b) (hf a) (hh b))

/-- Per-vector expansions of `M(w, λ)` applied to a finite family of square-integrable forms,
with one shared family of vectors, from the expansion input. -/
theorem exists_vector_expansions (hExp : IntertwiningSquareIntegrableExpansionStatement)
    (S S₂ : I) (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : L[S₂] ⟶ L[S])
    (hw : IsWeylConjugation p[S] l[S] p[S₂] l[S₂] w c)
    {Ix : Type*} [Fintype Ix] (φ : Ix → AdelicGroupPoints F G → ℂ)
    (hφ : ∀ x, IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc p[S] u[S] l[S]
      (φ x)) :
    ∃ (m : ℕ) (χ : Fin m → AdelicGroupPoints F G → ℂ)
      (coeff : Ix → Fin m → ComplexCharacterParameter F P[S] → ℂ)
      (DM : Set (ComplexCharacterParameter F P[S])),
      (∀ q, IsSquareIntegrableInducedForm K (hK S₂).isCompact rho hsmooth hcalc p[S₂] u[S₂] l[S₂]
        (χ q)) ∧
      range (imaginaryParameter F P[S]) ⊆ DM ∧
      (∀ x q, IsMeromorphicInCoordinatesOn (coeff x q) DM) ∧
      ∀ x, ∃ R : ℝ, ∀ lam, (r S).IsRegularParameter (hA S) (hT S) R lam → ∀ g,
        (hK S).intertwiningOperator (hK S₂) u[S] l[S] u[S₂] c (π S₂) w (φ x) lam g =
          ∑ q, coeff x q lam * χ q g := by
  classical
  have hst (S' : I) := Standard.parabolicStructure i ν hG hi hν S'.roots (roots_subset_simple hG hi S')
  exact exists_shared_expansions (range (imaginaryParameter F P[S]))
    (IsSquareIntegrableInducedForm K (hK S₂).isCompact rho hsmooth hcalc p[S₂] u[S₂] l[S₂])
    (fun x => (hK S).intertwiningOperator (hK S₂) u[S] l[S] u[S₂] c (π S₂) w (φ x))
    (fun R lam => (r S).IsRegularParameter (hA S) (hT S) R lam) fun x =>
    hExp F G P[S] L[S] U[S] P[S₂] L[S₂] U[S₂] (A S) (A S₂) p[S] u[S] l[S] (a S) (r S) (hA S) (hT S)
      p[S₂] u[S₂] l[S₂] (a S₂) (r S₂) (π S₂) w c hG (hst S).2.2.1 (hst S₂).2.2.1 (hst S₂).2.2.2
      (hπ S₂) hw K (hK S) (hK S₂) rho hsmooth hcalc (φ x) hKmax hρ (hφ x)

/-- On the common domain, the expansion of `∑_l b_l(λ) M(w, λ) v_l` given by the data agrees with
the one obtained from per-vector expansions `M(w, λ) v_l = ∑_a c1_{l,a}(λ) ψ1_a`. -/
theorem side_a (J S : I) (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : L[S] ⟶ L[J])
    {q : ℕ} (v : Fin q → AdelicGroupPoints F G → ℂ)
    (b : Fin q → ComplexCharacterParameter F P[J] → ℂ)
    (hb : ∀ l, IsMeromorphicInCoordinatesOn (b l) univ)
    {mS : ℕ} (ψS : Fin mS → AdelicGroupPoints F G → ℂ)
    (cS : Fin mS → ComplexCharacterParameter F P[J] → ℂ)
    {DMS : Set (ComplexCharacterParameter F P[J])}
    (hcS : ∀ a, IsMeromorphicInCoordinatesOn (cS a) DMS)
    (hexpS : ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      ∑ l, b l lam * (hK J).intertwiningOperator (hK S) u[J] l[J] u[S] c (π S) w (v l) lam g =
        ∑ a, cS a lam * ψS a g)
    {m1 : ℕ} (ψ1 : Fin m1 → AdelicGroupPoints F G → ℂ)
    (c1 : Fin q → Fin m1 → ComplexCharacterParameter F P[J] → ℂ)
    {D1 : Set (ComplexCharacterParameter F P[J])}
    (hc1 : ∀ l a, IsMeromorphicInCoordinatesOn (c1 l a) D1)
    (hexp1 : ∀ l, ∃ R : ℝ, ∀ lam, (r J).IsRegularParameter (hA J) (hT J) R lam → ∀ g,
      (hK J).intertwiningOperator (hK S) u[J] l[J] u[S] c (π S) w (v l) lam g =
        ∑ a, c1 l a lam * ψ1 a g) :
    ∀ lam ∈ DMS ∩ D1, ∀ g,
      ∑ a, cS a lam * ψS a g = ∑ a, (∑ l, b l lam * c1 l a lam) * ψ1 a g := by
  classical
  have := finiteDimensional_complexCharacterParameter (r J) hG
  intro lam hlam g
  obtain ⟨DS', hDS, hDS'o, hcS'⟩ := exists_openDense_domain' hcS
  obtain ⟨D1', hD1, hD1'o, hc1'⟩ := exists_openDense_domain'
    (c := fun p : Fin q × Fin m1 => c1 p.1 p.2) (fun p => hc1 p.1 p.2)
  have hf₁ := isMeromorphic_sum_mul_const hDS'o hcS' (fun a => ψS a g)
  have hf₂ := isMeromorphic_weighted_sum hD1'o hb (fun l a => hc1' (l, a)) (fun _ a => ψ1 a g)
  have key : ∑ a, cS a lam * ψS a g = ∑ l, ∑ a, b l lam * c1 l a lam * ψ1 a g :=
    eqOn_of_standardRegular hG hi hν D J (π J) (hπ J) hf₁ hf₂ (by
      obtain ⟨R₀, hR₀⟩ := hexpS
      obtain ⟨R₁, hR₁⟩ := exists_common_threshold
        (fun R lam => (r J).IsRegularParameter (hA J) (hT J) R lam)
        (fun _ _ h _ hx => isRegularParameter_mono (r J) (hA J) (hT J) h hx) hexp1
      obtain ⟨R', hR'⟩ := hcompare J R₁
      refine ⟨max R₀ R', fun lam hlam => ?_⟩
      have h0 := hR₀ lam (isStandardRegularParameter_mono D J.roots (le_max_left _ _) hlam) g
      have h1 := hR₁ lam (hR' lam (isStandardRegularParameter_mono D J.roots
        (le_max_right _ _) hlam))
      rw [← h0]
      simp only [fun l => h1 l g, Finset.mul_sum, mul_assoc]) ⟨hDS hlam.1, hD1 hlam.2⟩
  rw [key, Finset.sum_comm]
  simp only [Finset.sum_mul]

open scoped Classical in
/-- **Wall shift of expansion coefficients.** If `M(s, λ)φ = ∑_m c2_m(λ) χ_m` on a regular region
and `s` fixes the wall `⟨μ, α^∨⟩ = 0`, then the meromorphic continuation
`λ ↦ ∑_m c2_m(λ) χ_m(g)` is invariant on its domain under translation by imaginary
parameters `δ` with `⟨δ, α^∨⟩ = 0`. -/
theorem wall_step (hWall : StandardIntertwiningWallShiftStatement)
    (S S₂ : I) (ws : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (cs : L[S₂] ⟶ L[S])
    (hws : IsWeylConjugation p[S] l[S] p[S₂] l[S₂] ws cs)
    (α : characterLattice T) (hα : α ∈ simpleFinset ν hG hi \ S.1)
    (hfix : ∀ mu : RealCharacterParameter F P[S],
      pair T (restrictToTorus F i ν S.roots mu) (corootVector D α) = 0 →
        restrictToTorus F i ν S₂.roots (realWeylParameter l[S] cs (π S₂) mu) =
          restrictToTorus F i ν S.roots mu)
    (φ : AdelicGroupPoints F G → ℂ)
    (hφ : IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc p[S] u[S] l[S] φ)
    {m2 : ℕ} (χ : Fin m2 → AdelicGroupPoints F G → ℂ)
    (c2 : Fin m2 → ComplexCharacterParameter F P[S] → ℂ)
    {D2 : Set (ComplexCharacterParameter F P[S])}
    (hc2 : ∀ m, IsMeromorphicInCoordinatesOn (c2 m) D2)
    (hexp2 : ∃ R : ℝ, ∀ lam, (r S).IsRegularParameter (hA S) (hT S) R lam → ∀ g,
      (hK S).intertwiningOperator (hK S₂) u[S] l[S] u[S₂] cs (π S₂) ws φ lam g =
        ∑ m, c2 m lam * χ m g)
    (mu : ComplexCharacterParameter F P[S]) (y : RealCharacterParameter F P[S])
    (hy : complexParameterPairing F _ (imaginaryParameter F _ y)
      (toCharacterDual F i ν S.roots (corootVector D α)) = 0)
    (hmu : mu ∈ D2) (hmuy : mu + imaginaryParameter F _ y ∈ D2) (g : AdelicGroupPoints F G) :
    ∑ m, c2 m (mu + imaginaryParameter F _ y) * χ m g = ∑ m, c2 m mu * χ m g := by
  classical
  have := finiteDimensional_complexCharacterParameter (r S) hG
  rcases isEmpty_or_nonempty (Fin m2) with h0 | ⟨⟨m₀⟩⟩
  · simp [Finset.univ_eq_empty]
  have hD2 := (hc2 m₀).isOpenDenseInCoordinates
  have hf := isMeromorphic_sum_mul_const hD2 hc2 (fun m => χ m g)
  obtain ⟨R, hR⟩ := hexp2
  obtain ⟨R', hR'⟩ := hcompare S R
  let e := (Module.finBasis ℂ (ComplexCharacterParameter F P[S])).equivFun.symm
  obtain ⟨lam₀, hlam₀⟩ := exists_standardRegularParameter hG hi D S.roots hν
    (roots_subset_simple hG hi S) (π S) (hπ S) R'
  refine hf.translate_invariant_of_open (imaginaryParameter F _ y) e
    (isOpen_standardRegularRegion hG hi D S.roots R' e) ⟨e.symm lam₀, by simpa using hlam₀⟩
    ?_ mu hmu hmuy
  intro z hz _ _
  have hz' : IsStandardRegularParameter D S.roots R' (e z) := hz
  have hzy := (isStandardRegularParameter_add_imaginary D S.roots R' (e z) y).2 hz'
  show ∑ m, c2 m (e z + imaginaryParameter F _ y) * χ m g = ∑ m, c2 m (e z) * χ m g
  rw [← hR _ (hR' _ hzy) g, ← hR _ (hR' _ hz') g]
  exact hWall F G T i ν hG hi hν D S S₂ (π S₂) (hπ S₂) ws cs hws α hα hfix K (hK S) (hK S₂) φ
    hφ.1.1 (e z) (imaginaryParameter F _ y) hy g

/-- **Gram step.** If `M(s, λ)Φ_p = ∑_m c2_{p,m}(λ) χ_m` on a regular region, then at an
imaginary parameter `μ₁` of the domain the continued vectors `∑_m c2_{p,m}(μ₁) χ_m` have the
Gram matrix of the `Φ_p`, for the inner products of `A^2_{S₂}` and `A^2_S` with transported
coordinates: this is the unitarity input, read on finite combinations. -/
theorem gram_step (hUni : IntertwiningImaginaryUnitarityStatement)
    (S S₂ : I) (ws : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (cs : L[S₂] ⟶ L[S])
    (hws : IsWeylConjugation p[S] l[S] p[S₂] l[S₂] ws cs)
    (μS : Measure (AdelicGroupPoints F L[S])) [μS.IsHaarMeasure]
    (hμS : IsIwasawaCompatibleMeasure K (hK S).isCompact p[S] u[S] l[S] μS)
    (μS₂ : Measure (AdelicGroupPoints F L[S₂])) [μS₂.IsHaarMeasure]
    (hμS₂ : IsIwasawaCompatibleMeasure K (hK S₂).isCompact p[S₂] u[S₂] l[S₂] μS₂)
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[S])
    (e₂ : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[S₂])
    (he : ∀ y, e₂ y = realWeylParameter l[S] cs (π S₂) (e y))
    (β : (Fin n → ℝ) → ℝ) (hβc : Continuous β) (hβs : HasCompactSupport β)
    (hβ1 : ∫ y, β y = 1)
    {k : ℕ} (Φ : Fin k → AdelicGroupPoints F G → ℂ)
    (hΦ : ∀ p, IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc p[S] u[S] l[S]
      (Φ p))
    {m2 : ℕ} (χ : Fin m2 → AdelicGroupPoints F G → ℂ)
    (hχ : ∀ m, IsSquareIntegrableInducedForm K (hK S₂).isCompact rho hsmooth hcalc p[S₂] u[S₂]
      l[S₂] (χ m))
    (c2 : Fin k → Fin m2 → ComplexCharacterParameter F P[S] → ℂ)
    {D2 : Set (ComplexCharacterParameter F P[S])}
    (hc2 : ∀ p m, IsMeromorphicInCoordinatesOn (c2 p m) D2)
    (hexp2 : ∀ p, ∃ R : ℝ, ∀ lam, (r S).IsRegularParameter (hA S) (hT S) R lam → ∀ g,
      (hK S).intertwiningOperator (hK S₂) u[S] l[S] u[S₂] cs (π S₂) ws (Φ p) lam g =
        ∑ m, c2 p m lam * χ m g)
    (y₁ : RealCharacterParameter F P[S]) (hy₁ : imaginaryParameter F _ y₁ ∈ D2)
    {X1 X2 : Type*} [Fintype X1] [Fintype X2] (ι₁ : X1 → Fin k) (ι₂ : X2 → Fin k)
    (B : X1 → ℂ) (B' : X2 → ℂ) :
    inducedInnerProduct K (hK S₂).isCompact p[S₂] l[S₂] μS₂ e₂ β
        (fun g => ∑ a, B a * ∑ m, c2 (ι₁ a) m (imaginaryParameter F _ y₁) * χ m g)
        (fun g => ∑ a, B' a * ∑ m, c2 (ι₂ a) m (imaginaryParameter F _ y₁) * χ m g) =
      ∑ a, ∑ a', B a * (starRingEnd ℂ) (B' a') *
        inducedInnerProduct K (hK S).isCompact p[S] l[S] μS e β (Φ (ι₁ a)) (Φ (ι₂ a')) := by
  classical
  have hst (S' : I) :=
    Standard.parabolicStructure i ν hG hi hν S'.roots (roots_subset_simple hG hi S')
  obtain ⟨c', DM', himag, -, hagree, hgram⟩ := hUni F G P[S] L[S] U[S] P[S₂] L[S₂] U[S₂] (A S)
    p[S] u[S] l[S] (a S) (r S) (hA S) (hT S) p[S₂] u[S₂] l[S₂] (π S₂) ws cs hG (hst S).2.2.1
    (hst S₂).1 (hst S₂).2.2.1 (hst S₂).2.1 (hst S₂).2.2.2 (hπ S₂) hws K (hK S) (hK S₂) rho
    hsmooth hcalc hKmax hρ μS μS₂ hμS hμS₂ e e₂ he β β hβc hβs hβ1 hβc hβs hβ1 k m2 Φ
    (fun _ => χ) c2 D2 hΦ (fun _ m => hχ m) hc2 hexp2
  have hμ1 : imaginaryParameter F _ y₁ ∈ D2 ∩ DM' := ⟨hy₁, himag ⟨y₁, rfl⟩⟩
  have hf₁ : (fun g => ∑ a, B a * ∑ m, c2 (ι₁ a) m (imaginaryParameter F _ y₁) * χ m g) =
      fun g => ∑ p : X1 × Fin m2,
        (B p.1 * c' (ι₁ p.1) p.2 (imaginaryParameter F _ y₁)) * χ p.2 g := by
    funext g
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hagree (ι₁ a) _ hμ1 g, Finset.mul_sum]
    simp only [mul_assoc]
  have hf₂ : (fun g => ∑ a, B' a * ∑ m, c2 (ι₂ a) m (imaginaryParameter F _ y₁) * χ m g) =
      fun g => ∑ p : X2 × Fin m2,
        (B' p.1 * c' (ι₂ p.1) p.2 (imaginaryParameter F _ y₁)) * χ p.2 g := by
    funext g
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hagree (ι₂ a) _ hμ1 g, Finset.mul_sum]
    simp only [mul_assoc]
  rw [hf₁, hf₂, sesq hG hi hν D r hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ
    S₂ μS₂ hμS₂ e₂ β hβc hβs
    (fun p : X1 × Fin m2 => B p.1 * c' (ι₁ p.1) p.2 (imaginaryParameter F _ y₁))
    (fun p : X1 × Fin m2 => χ p.2)
    (fun p : X2 × Fin m2 => B' p.1 * c' (ι₂ p.1) p.2 (imaginaryParameter F _ y₁))
    (fun p : X2 × Fin m2 => χ p.2) (fun p => hχ p.2) (fun p => hχ p.2)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← hgram y₁ (ι₁ a) (ι₂ a'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  simp only [map_mul]
  ring

/-- **The composite side.** Let `t₂ = s t` on parameters, with `t : J → S` and `s : S → S₂`. If
`M(t, λ)v_l = ∑_a c1_{l,a}(λ) ψ1_a` and `M(s, μ)ψ1_a = ∑_m c2_{a,m}(μ) χ_m` on regular regions,
then at an imaginary `λ` of the domains the expansion of `∑_l b_l(λ) M(t₂, λ)v_l` given by the
data equals `∑_a (∑_l b_l(λ) c1_{l,a}(λ)) ∑_m c2_{a,m}(tλ) χ_m`: by the identity theorem with the
expansions of `M(s t, λ)v_l` and representative independence, then the cocycle relation. -/
theorem side_b (hExp : IntertwiningSquareIntegrableExpansionStatement)
    (hCoc : IntertwiningCocycleStatement.{0}) (J S S₂ : I)
    (wt : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (ct : L[S] ⟶ L[J])
    (hwt : IsWeylConjugation p[J] l[J] p[S] l[S] wt ct)
    (wt₂ : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (ct₂ : L[S₂] ⟶ L[J])
    (hwt₂ : IsWeylConjugation p[J] l[J] p[S₂] l[S₂] wt₂ ct₂)
    (ws : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (cs : L[S₂] ⟶ L[S])
    (hws : IsWeylConjugation p[S] l[S] p[S₂] l[S₂] ws cs)
    (ht₂ : weylParameter l[J] ct₂ (π S₂) = weylParameter l[S] cs (π S₂) ∘ₗ
      weylParameter l[J] ct (π S))
    {q : ℕ} (v : Fin q → AdelicGroupPoints F G → ℂ)
    (hv : ∀ l, IsSquareIntegrableInducedForm K (hK J).isCompact rho hsmooth hcalc p[J] u[J] l[J]
      (v l))
    (b : Fin q → ComplexCharacterParameter F P[J] → ℂ)
    (hb : ∀ l, IsMeromorphicInCoordinatesOn (b l) univ)
    {mS : ℕ} (ψS : Fin mS → AdelicGroupPoints F G → ℂ)
    (cS : Fin mS → ComplexCharacterParameter F P[J] → ℂ)
    {DMS : Set (ComplexCharacterParameter F P[J])}
    (hcS : ∀ a, IsMeromorphicInCoordinatesOn (cS a) DMS)
    (hexpS : ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      ∑ l, b l lam * (hK J).intertwiningOperator (hK S₂) u[J] l[J] u[S₂] ct₂ (π S₂) wt₂ (v l)
        lam g = ∑ a, cS a lam * ψS a g)
    {m1 : ℕ} (ψ1 : Fin m1 → AdelicGroupPoints F G → ℂ)
    (hψ1 : ∀ a, IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc p[S] u[S] l[S]
      (ψ1 a))
    (c1 : Fin q → Fin m1 → ComplexCharacterParameter F P[J] → ℂ)
    {D1 : Set (ComplexCharacterParameter F P[J])}
    (hc1 : ∀ l a, IsMeromorphicInCoordinatesOn (c1 l a) D1)
    (hexp1 : ∀ l, ∃ R : ℝ, ∀ lam, (r J).IsRegularParameter (hA J) (hT J) R lam → ∀ g,
      (hK J).intertwiningOperator (hK S) u[J] l[J] u[S] ct (π S) wt (v l) lam g =
        ∑ a, c1 l a lam * ψ1 a g)
    {m2 : ℕ} (χ : Fin m2 → AdelicGroupPoints F G → ℂ)
    (c2 : Fin m1 → Fin m2 → ComplexCharacterParameter F P[S] → ℂ)
    {D2 : Set (ComplexCharacterParameter F P[S])}
    (hc2 : ∀ a m, IsMeromorphicInCoordinatesOn (c2 a m) D2)
    (hexp2 : ∀ a, ∃ R : ℝ, ∀ mu, (r S).IsRegularParameter (hA S) (hT S) R mu → ∀ g,
      (hK S).intertwiningOperator (hK S₂) u[S] l[S] u[S₂] cs (π S₂) ws (ψ1 a) mu g =
        ∑ m, c2 a m mu * χ m g)
    (x : RealCharacterParameter F P[J]) (hxS : imaginaryParameter F _ x ∈ DMS)
    (hx1 : imaginaryParameter F _ x ∈ D1)
    (hx2 : weylParameter l[J] ct (π S) (imaginaryParameter F _ x) ∈ D2)
    (g : AdelicGroupPoints F G) :
    ∑ a, cS a (imaginaryParameter F _ x) * ψS a g =
      ∑ a, (∑ l, b l (imaginaryParameter F _ x) * c1 l a (imaginaryParameter F _ x)) *
        ∑ m, c2 a m (weylParameter l[J] ct (π S) (imaginaryParameter F _ x)) * χ m g := by
  classical
  have := finiteDimensional_complexCharacterParameter (r J) hG
  have hst (S' : I) :=
    Standard.parabolicStructure i ν hG hi hν S'.roots (roots_subset_simple hG hi S')
  have hpar : weylParameter l[J] ct₂ (π S₂) = weylParameter l[J] (cs ≫ ct) (π S₂) :=
    ht₂.trans (weylParameter_comp_of_retraction (hπ S) cs (π S₂) ct)
  obtain ⟨m3, χ3, c3, D3, -, hD3, hc3, hexp3⟩ := exists_vector_expansions hG hi hν D r hA hT
    hcompare π hπ hK hKmax rho hsmooth hcalc hρ hExp J S₂ (ws * wt) (cs ≫ ct) (hws.trans hwt) v hv
  set lam := imaginaryParameter F P[J] x with hlamdef
  have hlam3 : lam ∈ D3 := hD3 ⟨x, rfl⟩
  obtain ⟨DS', hDS, hDS'o, hcS'⟩ := exists_openDense_domain' hcS
  obtain ⟨D3', hD3', hD3'o, hc3'⟩ := exists_openDense_domain'
    (c := fun p : Fin q × Fin m3 => c3 p.1 p.2) (fun p => hc3 p.1 p.2)
  have hf₁ := isMeromorphic_sum_mul_const hDS'o hcS' (fun a => ψS a g)
  have hf₃ := isMeromorphic_weighted_sum hD3'o hb (fun l c => hc3' (l, c)) (fun _ c => χ3 c g)
  have hrep (z : ComplexCharacterParameter F P[J]) (l : Fin q) :
      (hK J).intertwiningOperator (hK S₂) u[J] l[J] u[S₂] ct₂ (π S₂) wt₂ (v l) z g =
        (hK J).intertwiningOperator (hK S₂) u[J] l[J] u[S₂] (cs ≫ ct) (π S₂) (ws * wt) (v l) z g :=
    intertwiningRepresentativeIndependence F G P[J] L[J] U[J] P[S₂] L[S₂] U[S₂] p[J] u[J] l[J]
      p[S₂] u[S₂] l[S₂] (π S₂) wt₂ (ws * wt) ct₂ (cs ≫ ct) hG (hst J).1 (hst J).2.2.1 (hst J).2.1
      (hst J).2.2.2 (hst S₂).1 (hst S₂).2.2.1 (hst S₂).2.1 (hst S₂).2.2.2 (hπ S₂) hwt₂
      (hws.trans hwt) hpar K (hK J) (hK S₂) rho hsmooth hcalc (v l) hKmax hρ (hv l).1 z g
  have key : ∑ a, cS a lam * ψS a g = ∑ l, ∑ c, b l lam * c3 l c lam * χ3 c g :=
    eqOn_of_standardRegular hG hi hν D J (π J) (hπ J) hf₁ hf₃ (by
      obtain ⟨R₀, hR₀⟩ := hexpS
      obtain ⟨R₁, hR₁⟩ := exists_common_threshold
        (fun R z => (r J).IsRegularParameter (hA J) (hT J) R z)
        (fun _ _ h _ hx => isRegularParameter_mono (r J) (hA J) (hT J) h hx) hexp3
      obtain ⟨R', hR'⟩ := hcompare J R₁
      refine ⟨max R₀ R', fun z hz => ?_⟩
      have h0 := hR₀ z (isStandardRegularParameter_mono D J.roots (le_max_left _ _) hz) g
      have h1 := hR₁ z (hR' z (isStandardRegularParameter_mono D J.roots
        (le_max_right _ _) hz))
      rw [← h0]
      simp only [hrep z, fun l => h1 l g, Finset.mul_sum, mul_assoc]) ⟨hDS hxS, hD3' hlam3⟩
  rw [key]
  have step (l : Fin q) : ∑ c, b l lam * c3 l c lam * χ3 c g =
      ∑ a, b l lam * c1 l a lam *
        ∑ m, c2 a m (weylParameter l[J] ct (π S) lam) * χ m g := by
    have h := hCoc F G P[J] L[J] U[J] P[S] L[S] U[S] P[S₂] L[S₂] U[S₂] (A J) (A S) p[J] u[J] l[J]
      (a J) (r J) (hA J) (hT J) p[S] u[S] l[S] (a S) (r S) (hA S) (hT S) (π S) p[S₂] u[S₂] l[S₂]
      (π S₂) wt ws ct cs hG (hst J).2.2.1 (hst S).2.2.1 (hst S₂).1 (hst S₂).2.2.1 (hst S₂).2.1
      (hst S₂).2.2.2 (hπ S) (hπ S₂) hwt hws K (hK J) (hK S) (hK S₂) rho hsmooth hcalc (v l) hKmax
      hρ (hv l).1 m1 ψ1 (c1 l) D1 (fun a => (hψ1 a).1) (hc1 l) (hexp1 l) m2 χ c2 D2 hc2 hexp2
      m3 χ3 (c3 l) D3 (hc3 l) (hexp3 l) lam ⟨hx1, hlam3⟩ hx2 g
    calc ∑ c, b l lam * c3 l c lam * χ3 c g = b l lam * ∑ c, c3 l c lam * χ3 c g := by
          rw [Finset.mul_sum]; simp only [mul_assoc]
      _ = b l lam * ∑ a, c1 l a lam * ∑ m, c2 a m (weylParameter l[J] ct (π S) lam) * χ m g := by
          rw [h]
      _ = ∑ a, b l lam * c1 l a lam *
            ∑ m, c2 a m (weylParameter l[J] ct (π S) lam) * χ m g := by
          rw [Finset.mul_sum]; simp only [mul_assoc]
  rw [Finset.sum_congr rfl fun l _ => step l, Finset.sum_comm]
  simp only [Finset.sum_mul]

open scoped Classical in
/-- **The wall relation for one pair of sides.** With the data of
`WavePacketMainTermFamilyStatement` read at `(S, t, t')` (expansions `ψa`, `ca`, `ψa'`, `ca'`) and
at `(S₂, t₂, t₂')` (expansions `ψb`, `cb`, `ψb'`, `cb'`), and with `s ∈ Ω(S, S₂)` fixing the wall
of `α`, the two finite inner products agree at imaginary `λ = i x`, `λ' = i x'` with
`⟨tλ + t'λ̄', α^∨⟩ = 0`. -/
theorem main_identity (hExp : IntertwiningSquareIntegrableExpansionStatement)
    (hCoc : IntertwiningCocycleStatement.{0}) (hUni : IntertwiningImaginaryUnitarityStatement)
    (hWall : StandardIntertwiningWallShiftStatement) (J J' S S₂ : I)
    (μS : Measure (AdelicGroupPoints F L[S])) [μS.IsHaarMeasure]
    (hμS : IsIwasawaCompatibleMeasure K (hK S).isCompact p[S] u[S] l[S] μS)
    (μS₂ : Measure (AdelicGroupPoints F L[S₂])) [μS₂.IsHaarMeasure]
    (hμS₂ : IsIwasawaCompatibleMeasure K (hK S₂).isCompact p[S₂] u[S₂] l[S₂] μS₂)
    {k q : ℕ} (v : Fin k → Fin q → AdelicGroupPoints F G → ℂ)
    (b : Fin k → Fin q → ComplexCharacterParameter F P[J] → ℂ)
    (hv : ∀ j l, IsSquareIntegrableInducedForm K (hK J).isCompact rho hsmooth hcalc p[J] u[J]
      l[J] (v j l))
    (hb : ∀ j l, IsMeromorphicInCoordinatesOn (b j l) univ)
    {k' q' : ℕ} (v' : Fin k' → Fin q' → AdelicGroupPoints F G → ℂ)
    (b' : Fin k' → Fin q' → ComplexCharacterParameter F P[J'] → ℂ)
    (hv' : ∀ j l, IsSquareIntegrableInducedForm K (hK J').isCompact rho hsmooth hcalc p[J'] u[J']
      l[J'] (v' j l))
    (hb' : ∀ j l, IsMeromorphicInCoordinatesOn (b' j l) univ)
    (wt : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (ct : L[S] ⟶ L[J])
    (hwt : IsWeylConjugation p[J] l[J] p[S] l[S] wt ct)
    (wt₂ : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (ct₂ : L[S₂] ⟶ L[J])
    (hwt₂ : IsWeylConjugation p[J] l[J] p[S₂] l[S₂] wt₂ ct₂)
    {mS : ℕ} (ψa ψb : Fin k → Fin mS → AdelicGroupPoints F G → ℂ)
    (ca cb : Fin k → Fin mS → ComplexCharacterParameter F P[J] → ℂ)
    {DMS : Set (ComplexCharacterParameter F P[J])}
    (hψa : ∀ j a, IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc p[S] u[S]
      l[S] (ψa j a))
    (hψb : ∀ j a, IsSquareIntegrableInducedForm K (hK S₂).isCompact rho hsmooth hcalc p[S₂] u[S₂]
      l[S₂] (ψb j a))
    (hca : ∀ j a, IsMeromorphicInCoordinatesOn (ca j a) DMS)
    (hcb : ∀ j a, IsMeromorphicInCoordinatesOn (cb j a) DMS)
    (hexpa : ∀ j, ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      ∑ l, b j l lam * (hK J).intertwiningOperator (hK S) u[J] l[J] u[S] ct (π S) wt (v j l)
        lam g = ∑ a, ca j a lam * ψa j a g)
    (hexpb : ∀ j, ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      ∑ l, b j l lam * (hK J).intertwiningOperator (hK S₂) u[J] l[J] u[S₂] ct₂ (π S₂) wt₂
        (v j l) lam g = ∑ a, cb j a lam * ψb j a g)
    (wt' : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (ct' : L[S] ⟶ L[J'])
    (hwt' : IsWeylConjugation p[J'] l[J'] p[S] l[S] wt' ct')
    (wt₂' : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (ct₂' : L[S₂] ⟶ L[J'])
    (hwt₂' : IsWeylConjugation p[J'] l[J'] p[S₂] l[S₂] wt₂' ct₂')
    {mS' : ℕ} (ψa' ψb' : Fin k' → Fin mS' → AdelicGroupPoints F G → ℂ)
    (ca' cb' : Fin k' → Fin mS' → ComplexCharacterParameter F P[J'] → ℂ)
    {DMS' : Set (ComplexCharacterParameter F P[J'])}
    (hψa' : ∀ j a, IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc p[S] u[S]
      l[S] (ψa' j a))
    (hψb' : ∀ j a, IsSquareIntegrableInducedForm K (hK S₂).isCompact rho hsmooth hcalc p[S₂]
      u[S₂] l[S₂] (ψb' j a))
    (hca' : ∀ j a, IsMeromorphicInCoordinatesOn (ca' j a) DMS')
    (hcb' : ∀ j a, IsMeromorphicInCoordinatesOn (cb' j a) DMS')
    (hexpa' : ∀ j, ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J'.roots R lam → ∀ g,
      ∑ l, b' j l lam * (hK J').intertwiningOperator (hK S) u[J'] l[J'] u[S] ct' (π S) wt'
        (v' j l) lam g = ∑ a, ca' j a lam * ψa' j a g)
    (hexpb' : ∀ j, ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J'.roots R lam → ∀ g,
      ∑ l, b' j l lam * (hK J').intertwiningOperator (hK S₂) u[J'] l[J'] u[S₂] ct₂' (π S₂) wt₂'
        (v' j l) lam g = ∑ a, cb' j a lam * ψb' j a g)
    (ws : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (cs : L[S₂] ⟶ L[S])
    (hws : IsWeylConjugation p[S] l[S] p[S₂] l[S₂] ws cs)
    (α : characterLattice T) (hα : α ∈ simpleFinset ν hG hi \ S.1)
    (hfix : ∀ mu : RealCharacterParameter F P[S],
      pair T (restrictToTorus F i ν S.roots mu) (corootVector D α) = 0 →
        restrictToTorus F i ν S₂.roots (realWeylParameter l[S] cs (π S₂) mu) =
          restrictToTorus F i ν S.roots mu)
    (ht₂ : weylParameter l[J] ct₂ (π S₂) = weylParameter l[S] cs (π S₂) ∘ₗ
      weylParameter l[J] ct (π S))
    (ht₂' : weylParameter l[J'] ct₂' (π S₂) = weylParameter l[S] cs (π S₂) ∘ₗ
      weylParameter l[J'] ct' (π S))
    (x : RealCharacterParameter F P[J]) (x' : RealCharacterParameter F P[J'])
    (hx : imaginaryParameter F _ x ∈ DMS) (hx' : imaginaryParameter F _ x' ∈ DMS')
    (hpair : complexParameterPairing F _
        (weylParameter l[J] ct (π S) (imaginaryParameter F _ x) +
          weylParameter l[J'] ct' (π S) (parameterConj F _ (imaginaryParameter F _ x')))
        (toCharacterDual F i ν S.roots (corootVector D α)) = 0)
    (j : Fin k) (j' : Fin k') {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[S])
    (e₂ : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[S₂])
    (he : ∀ y, e₂ y = realWeylParameter l[S] cs (π S₂) (e y))
    (β : (Fin n → ℝ) → ℝ) (hβc : Continuous β) (hβs : HasCompactSupport β)
    (hβ1 : ∫ y, β y = 1) :
    ∑ a, ∑ a', ca j a (imaginaryParameter F _ x) *
        (starRingEnd ℂ) (ca' j' a' (imaginaryParameter F _ x')) *
        inducedInnerProduct K (hK S).isCompact p[S] l[S] μS e β (ψa j a) (ψa' j' a') =
      ∑ a, ∑ a', cb j a (imaginaryParameter F _ x) *
        (starRingEnd ℂ) (cb' j' a' (imaginaryParameter F _ x')) *
        inducedInnerProduct K (hK S₂).isCompact p[S₂] l[S₂] μS₂ e₂ β (ψb j a) (ψb' j' a') := by
  -- Shared expansions of `M(t, λ) v_{j,l}`, `M(t', λ') v'_{j,l}` and of `M(s, μ)` on both.
  obtain ⟨m1, ψ1, c1, D1, hψ1, hD1, hc1, hexp1⟩ := exists_vector_expansions hG hi hν D r hA hT
    hcompare π hπ hK hKmax rho hsmooth hcalc hρ hExp J S wt ct hwt
    (fun p : Fin k × Fin q => v p.1 p.2) (fun p => hv p.1 p.2)
  obtain ⟨m1', ψ1', c1', D1', hψ1', hD1', hc1', hexp1'⟩ := exists_vector_expansions hG hi hν D r
    hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ hExp J' S wt' ct' hwt'
    (fun p : Fin k' × Fin q' => v' p.1 p.2) (fun p => hv' p.1 p.2)
  have hΦ : ∀ p, IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc p[S] u[S]
      l[S] (Fin.append ψ1 ψ1' p) := fun p =>
    Fin.addCases (fun a => by rw [Fin.append_left]; exact hψ1 a)
      (fun a => by rw [Fin.append_right]; exact hψ1' a) p
  obtain ⟨m2, χ, c2, D2, hχ, hD2, hc2, hexp2⟩ := exists_vector_expansions hG hi hν D r hA hT
    hcompare π hπ hK hKmax rho hsmooth hcalc hρ hExp S S₂ ws cs hws (Fin.append ψ1 ψ1') hΦ
  -- The parameters `tλ = i y`, `t'λ' = i y'` and the wall translation `i (y' - y)`.
  obtain ⟨y, hτ⟩ : ∃ y, weylParameter l[J] ct (π S) (imaginaryParameter F _ x) =
      imaginaryParameter F P[S] y := ⟨_, weylParameter_imaginaryParameter _ _ _ x⟩
  obtain ⟨y', hτ'⟩ : ∃ y', weylParameter l[J'] ct' (π S) (imaginaryParameter F _ x') =
      imaginaryParameter F P[S] y' := ⟨_, weylParameter_imaginaryParameter _ _ _ x'⟩
  have hyD2 : imaginaryParameter F P[S] y ∈ D2 := hD2 ⟨y, rfl⟩
  have hy'D2 : imaginaryParameter F P[S] y' ∈ D2 := hD2 ⟨y', rfl⟩
  have hδ : complexParameterPairing F _ (imaginaryParameter F P[S] (y' - y))
      (toCharacterDual F i ν S.roots (corootVector D α)) = 0 := by
    rw [parameterConj_imaginaryParameter, map_neg, hτ, hτ', map_add, map_neg,
      LinearMap.add_apply, LinearMap.neg_apply] at hpair
    rw [map_sub, map_sub, LinearMap.sub_apply]
    linear_combination -hpair
  have hshift : imaginaryParameter F P[S] y + imaginaryParameter F P[S] (y' - y) =
      imaginaryParameter F P[S] y' := by
    rw [map_sub]
    abel
  -- The `S` side.
  have hA1 : (fun g => ∑ a, ca j a (imaginaryParameter F _ x) * ψa j a g) =
      fun g => ∑ a, (∑ l, b j l (imaginaryParameter F _ x) *
        c1 (j, l) a (imaginaryParameter F _ x)) * ψ1 a g :=
    funext fun g => side_a hG hi hν D r hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ J S wt ct
      (v j) (b j) (hb j) (ψa j) (ca j) (hca j) (hexpa j) ψ1 (fun l => c1 (j, l))
      (fun l a => hc1 (j, l) a) (fun l => hexp1 (j, l)) _ ⟨hx, hD1 ⟨x, rfl⟩⟩ g
  have hA1' : (fun g => ∑ a, ca' j' a (imaginaryParameter F _ x') * ψa' j' a g) =
      fun g => ∑ a, (∑ l, b' j' l (imaginaryParameter F _ x') *
        c1' (j', l) a (imaginaryParameter F _ x')) * ψ1' a g :=
    funext fun g => side_a hG hi hν D r hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ J' S wt'
      ct' (v' j') (b' j') (hb' j') (ψa' j') (ca' j') (hca' j') (hexpa' j') ψ1'
      (fun l => c1' (j', l)) (fun l a => hc1' (j', l) a) (fun l => hexp1' (j', l)) _
      ⟨hx', hD1' ⟨x', rfl⟩⟩ g
  -- The `S₂` side.
  have hB1 : (fun g => ∑ a, cb j a (imaginaryParameter F _ x) * ψb j a g) =
      fun g => ∑ a, (∑ l, b j l (imaginaryParameter F _ x) *
        c1 (j, l) a (imaginaryParameter F _ x)) *
          ∑ m, c2 (Fin.castAdd m1' a) m (imaginaryParameter F P[S] y) * χ m g := by
    funext g
    have h := side_b hG hi hν D r hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ hExp hCoc J S
      S₂ wt ct hwt wt₂ ct₂ hwt₂ ws cs hws ht₂ (v j) (fun l => hv j l) (b j) (hb j) (ψb j) (cb j)
      (hcb j) (hexpb j) ψ1 hψ1 (fun l => c1 (j, l)) (fun l a => hc1 (j, l) a)
      (fun l => hexp1 (j, l)) χ (fun a => c2 (Fin.castAdd m1' a)) (fun a m => hc2 _ m)
      (fun a => by simpa only [Fin.append_left] using hexp2 (Fin.castAdd m1' a)) x hx
      (hD1 ⟨x, rfl⟩) (by rw [hτ]; exact hyD2) g
    rw [hτ] at h
    exact h
  have hB1' : (fun g => ∑ a, cb' j' a (imaginaryParameter F _ x') * ψb' j' a g) =
      fun g => ∑ a, (∑ l, b' j' l (imaginaryParameter F _ x') *
        c1' (j', l) a (imaginaryParameter F _ x')) *
          ∑ m, c2 (Fin.natAdd m1 a) m (imaginaryParameter F P[S] y) * χ m g := by
    funext g
    have h := side_b hG hi hν D r hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ hExp hCoc J'
      S S₂ wt' ct' hwt' wt₂' ct₂' hwt₂' ws cs hws ht₂' (v' j') (fun l => hv' j' l) (b' j')
      (hb' j') (ψb' j') (cb' j') (hcb' j') (hexpb' j') ψ1' hψ1' (fun l => c1' (j', l))
      (fun l a => hc1' (j', l) a) (fun l => hexp1' (j', l)) χ (fun a => c2 (Fin.natAdd m1 a))
      (fun a m => hc2 _ m)
      (fun a => by simpa only [Fin.append_right] using hexp2 (Fin.natAdd m1 a)) x' hx'
      (hD1' ⟨x', rfl⟩) (by rw [hτ']; exact hy'D2) g
    rw [hτ'] at h
    rw [h]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have hw := wall_step hG hi hν D r hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ hWall S S₂
      ws cs hws α hα hfix (Fin.append ψ1 ψ1' (Fin.natAdd m1 a)) (hΦ _) χ (c2 (Fin.natAdd m1 a))
      (hc2 _) (hexp2 _) (imaginaryParameter F P[S] y) (y' - y) hδ hyD2 (hshift ▸ hy'D2) g
    rw [hshift] at hw
    exact hw
  rw [← sesq hG hi hν D r hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ S μS hμS e β hβc hβs
      (fun a => ca j a (imaginaryParameter F _ x)) (ψa j)
      (fun a => ca' j' a (imaginaryParameter F _ x')) (ψa' j') (hψa j) (hψa' j'), hA1, hA1',
    sesq hG hi hν D r hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ S μS hμS e β hβc hβs
      (fun a => ∑ l, b j l (imaginaryParameter F _ x) * c1 (j, l) a (imaginaryParameter F _ x)) ψ1
      (fun a => ∑ l, b' j' l (imaginaryParameter F _ x') *
        c1' (j', l) a (imaginaryParameter F _ x')) ψ1' hψ1 hψ1',
    ← sesq hG hi hν D r hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ S₂ μS₂ hμS₂ e₂ β hβc
      hβs (fun a => cb j a (imaginaryParameter F _ x)) (ψb j)
      (fun a => cb' j' a (imaginaryParameter F _ x')) (ψb' j') (hψb j) (hψb' j'), hB1, hB1',
    gram_step hG hi hν D r hA hT hcompare π hπ hK hKmax rho hsmooth hcalc hρ hUni S S₂ ws cs hws μS
      hμS μS₂ hμS₂ e e₂ he β hβc hβs hβ1 (Fin.append ψ1 ψ1') hΦ χ hχ c2 hc2 hexp2 y hyD2
      (Fin.castAdd m1') (Fin.natAdd m1)
      (fun a => ∑ l, b j l (imaginaryParameter F _ x) * c1 (j, l) a (imaginaryParameter F _ x))
      (fun a => ∑ l, b' j' l (imaginaryParameter F _ x') *
        c1' (j', l) a (imaginaryParameter F _ x'))]
  simp only [Fin.append_left, Fin.append_right]

end Group

end Langlands.Global.MainTermWall

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

/-- **Reduction of the wall relation of the main-term inner products.** The expansion of
intertwining operators applied to square-integrable forms
(`IntertwiningSquareIntegrableExpansionStatement`), the cocycle relation
(`IntertwiningCocycleStatement`), unitarity on the imaginary axis
(`IntertwiningImaginaryUnitarityStatement`) and the invariance of standard intertwining operators
under translations of the parameter by `δ` with `⟨δ, α^∨⟩ = 0`
(`StandardIntertwiningWallShiftStatement`) imply
the wall relation `WavePacketMainTermWallStatement`, the first clause of
`WavePacketMainTermFamilyStatement`. -/
def WavePacketMainTermWallReductionStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement → IntertwiningCocycleStatement.{0} →
    IntertwiningImaginaryUnitarityStatement → StandardIntertwiningWallShiftStatement →
      WavePacketMainTermWallStatement

/-- The wall relation of the main-term inner products follows from the four inputs of
`WavePacketMainTermWallReductionStatement`. -/
theorem wavePacketMainTermWallReduction : WavePacketMainTermWallReductionStatement := by
  classical
  intro hExp hCoc hUni hWall F _ _ G _ _ _ T i _ ν hG hi hν K hKmax hK D N d rho hsmooth hcalc
    hρ π hπ μM hμM J J' π' hπ' μM' _ hμM' k q v b hv hb k' q' v' b' hv' hb' Ω _ w cw hw mψ ψ
    coeff DM hψ hcoeff hexp ΩS _ wS cwS hwS mS ψS coeffS DMS hψS hcoeffS hexpS ΩS' _ wS' cwS'
    hwS' mS' ψS' coeffS' DMS' hψS' hcoeffS' hexpS' innerS S S₂ t t₂ t' t₂' ws cs hws α hα hfix
    ht₂ ht₂' x x' hx hx' hpair j j' n e e₂ he β hβc hβs hβ1
  -- The standard parabolic family of `(i, ν)` supplies root presentations of the `P_S`.
  let fam : StandardParabolicFamily F G := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let idx : ArthurTruncation.StandardIndex hG hi ν → Langlands.Global.StandardIndex F G fam.i fam.ν :=
    fun S => ⟨S.roots, MainTermWall.roots_subset_simple hG hi S⟩
  have hmonoF : ∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left := by
    intro J
    let := (fam.isCompatible J).splitComponent.1.isSplitSubtorus.mono
    let := (fam.isCompatible J).levi.isClosedSubgroup.mono
    let := (fam.isCompatible J).parabolic.isClosedSubgroup.mono
    have : Mono (fam.a J ≫ fam.l J ≫ fam.p J).hom.hom.left := by
      change Mono ((fam.a J).hom.hom.left ≫ (fam.l J).hom.hom.left ≫ (fam.p J).hom.hom.left)
      infer_instance
    exact mono_of_mono_fac
      (congrArg (fun z => z.hom.hom.left) (fam.isCompatible J).factor_comp)
  let instW : Fintype (relativeWeylGroup fam.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  have htorus (J : Langlands.Global.StandardIndex F G fam.i fam.ν) :
      restrictToTorus F fam.i fam.ν J.val = fam.torusRestrictReal J := by
    have h : torusToParabolic F fam.i fam.ν J.val = fam.torus J ≫ fam.l J := by
      have : Mono (fam.p J) := by
        let : Mono (fam.p J).hom.hom.left := (fam.isCompatible J).parabolic.isClosedSubgroup.mono
        have hpOver : Mono (fam.p J).hom.hom := Over.mono_of_mono_left _
        exact (Grp.forget _).mono_of_mono_map (f := fam.p J) hpOver
      apply (cancel_mono (fam.p J)).mp
      exact (torusToParabolic_comp F fam.i fam.ν J.val).trans (by
        rw [Category.assoc]
        exact (fam.torus_comp J).symm)
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [h]
    rfl
  let r : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      ParabolicRootPresentation (Standard.parabolicHom i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) (fam.a (idx S)) :=
    fun S => fam.rootPresentation (idx S)
  have : ∀ S, Mono (r S).data.i.hom.hom.left := fun _ => ‹Mono i.hom.hom.left›
  let _ : ∀ S, Fintype (relativeWeylGroup (r S).data.i) := fun _ => instW
  have : ∀ S, Mono (CommGroupScheme.groupHom (r S).data.f).hom.hom.left :=
    fun S => hmonoF (idx S)
  have hA : ∀ S, IsSplitTorus (fam.A (idx S)).toGrp :=
    fun S => (fam.isCompatible (idx S)).splitComponent.isCentralSplitTorus.1.1
  have hT : IsSplitTorus T.toGrp := hi.1.1
  have hcompare : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (R : ℝ), ∃ R' : ℝ, ∀ lam,
      IsStandardRegularParameter D S.roots R' lam → (r S).IsRegularParameter (hA S) hT R lam := by
    intro S R
    obtain ⟨R', hR'⟩ := fam.exists_isRegularParameter_of_coroot_lt D (idx S) (hA S) hT R
    refine ⟨R', fun lam hlam => hR' lam fun α hα hαJ => ?_⟩
    rw [← htorus (idx S)]
    exact hlam α hα hαJ
  have := (hμM S).1
  have := (hμM S₂).1
  exact MainTermWall.main_identity hG hi hν D r hA (fun _ => hT) hcompare π hπ hK hKmax rho
    hsmooth hcalc hρ hExp hCoc hUni hWall J J' S S₂ (μM S) (hμM S).2 (μM S₂) (hμM S₂).2 v b hv
    hb v' b' hv' hb' (wS S t) (cwS S t) (hwS S t) (wS S₂ t₂) (cwS S₂ t₂) (hwS S₂ t₂) (ψS S t)
    (ψS S₂ t₂) (coeffS S t) (coeffS S₂ t₂) (hψS S t) (hψS S₂ t₂) (hcoeffS S t) (hcoeffS S₂ t₂)
    (hexpS S t) (hexpS S₂ t₂) (wS' S t') (cwS' S t') (hwS' S t') (wS' S₂ t₂') (cwS' S₂ t₂')
    (hwS' S₂ t₂') (ψS' S t') (ψS' S₂ t₂') (coeffS' S t') (coeffS' S₂ t₂') (hψS' S t')
    (hψS' S₂ t₂') (hcoeffS' S t') (hcoeffS' S₂ t₂') (hexpS' S t') (hexpS' S₂ t₂') ws cs hws α
    hα hfix ht₂ ht₂' x x' hx hx' hpair j j' e e₂ he β hβc hβs hβ1

end Langlands.Global
