import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSides
import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzEulerCharacteristicReduction

/-!
# The `λ`-adic Hecke trace on the Harris CM tower through Matsushima's formula

The local trace `cmHarrisTowerFixedHeckeLocalTrace` is the trace of `h ∘ f` on the `K_U`-fixed
vectors of the `λ`-adic cohomology tower, where `f` is a rational spherical function at a prime
`p₀` with `K_U = L_p × K^{p₀}` and `h = ∑_{g ∈ s} c(g) [K_U g K_U]`. Given a complex
uniformization by copies indexed by `I`, the `λ`-adic–Betti comparison and Matsushima's formula,
this module proves that its image under any embedding `K_λ → ℂ` over `K` is `|I|` times the
trace of `h ∘ f` on the `K_U`-fixed vectors of `⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`. This is the
trace analogue of `finrank_cmHarrisLambdaTowerHeckeMultiplicity_eq_card_mul`.
-/

noncomputable section

universe wS wR

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open Langlands.Shimura.LevelHecke Langlands.Shimura.KottwitzUnramified
open Langlands.Cohomology (baseChangeRepresentation)
open Langlands.Global

/-! ## The operator `h ∘ f` on fixed vectors -/

section Generic

variable {p₀ : ℕ} [Fact p₀.Prime]
variable {A : Type} [Ring A] [Algebra ℚ A] {τ : AlgebraInvolution ℚ A} [Module.Finite ℚ A]
variable {Kc : CompactOpenLevel τ.FiniteAdelicPoints}
  {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
  {Kaway : Subgroup (τ.PrimeToPoints p₀)}
  (hsplit : Kc.subgroup.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)

/-- The endomorphism `h ∘ f` of the `K_c`-fixed vectors of a representation `ρ` of `G(𝔸_f)`
over a field `R` of characteristic zero: the local spherical Hecke operator of
`f ∈ H(G(ℚ_{p₀}), L_p)` (`splitLocalHeckeAction`) followed by the Hecke element
`h = ∑_{g ∈ s} c(g) [K_c g K_c]` with coefficients `c` in a field `K₀` mapping to `R`. -/
def heckeLocalOperator {K₀ R : Type*} [Field K₀] [Field R] [CharZero R] [Algebra K₀ R]
    {V : Type*} [instV : AddCommGroup V] [Module R V] (ρ : Representation R τ.FiniteAdelicPoints V)
    (s : Finset τ.FiniteAdelicPoints) (c : τ.FiniteAdelicPoints → K₀)
    (f : LevelHeckeAlgebra ℚ Lp) : Module.End R (fixedVectors ρ Kc.subgroup) :=
  DistribSMul.toLinearMap R (fixedVectors ρ Kc.subgroup) (levelHeckeCombination Kc R s c) ∘ₗ
    splitLocalHeckeAction ρ hsplit f

variable {K₀ R : Type*} [Field K₀] [Field R] [CharZero R] [Algebra K₀ R]
  (s : Finset τ.FiniteAdelicPoints) (c : τ.FiniteAdelicPoints → K₀) (f : LevelHeckeAlgebra ℚ Lp)

/-- Intertwiners commute with the local spherical Hecke operators. -/
theorem fixedVectorsMap_splitLocalHeckeAction {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {ρ : Representation R τ.FiniteAdelicPoints V}
    {σ : Representation R τ.FiniteAdelicPoints W} (φ : ρ.IntertwiningMap σ)
    (v : fixedVectors ρ Kc.subgroup) :
    fixedVectorsMap φ Kc.subgroup (splitLocalHeckeAction ρ hsplit f v) =
      splitLocalHeckeAction σ hsplit f (fixedVectorsMap φ Kc.subgroup v) := by
  let φ' : Representation.IntertwiningMap (ρ.comp (localInclusion p₀ τ))
      (σ.comp (localInclusion p₀ τ)) :=
    { toLinearMap := φ.toLinearMap
      isIntertwining' := fun g => φ.isIntertwining' (localInclusion p₀ τ g) }
  have h := congrArg Subtype.val (fixedVectorsMap_heckeAct φ' Lp Lp
    (KottwitzLocal.rationalHeckeCoefficients f)
    (Submodule.inclusion (fixedVectors_le_localInclusion ρ hsplit) v))
  exact Subtype.ext h

/-- Intertwiners commute with `h ∘ f`. -/
theorem fixedVectorsMap_heckeLocalOperator {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {ρ : Representation R τ.FiniteAdelicPoints V}
    {σ : Representation R τ.FiniteAdelicPoints W} (φ : ρ.IntertwiningMap σ)
    (v : fixedVectors ρ Kc.subgroup) :
    fixedVectorsMap φ Kc.subgroup (heckeLocalOperator hsplit ρ s c f v) =
      heckeLocalOperator hsplit σ s c f (fixedVectorsMap φ Kc.subgroup v) := by
  simp only [heckeLocalOperator, LinearMap.comp_apply, DistribSMul.toLinearMap_apply]
  rw [← fixedVectorsMap_splitLocalHeckeAction]
  exact fixedVectorsMap_heckeAct φ Kc.subgroup Kc.subgroup (levelHeckeCombination Kc R s c) _

/-- Equivalent representations have the same trace of `h ∘ f` on fixed vectors. -/
theorem trace_heckeLocalOperator_of_equiv {V W : Type*} [AddCommGroup V] [Module R V]
    [instW : AddCommGroup W] [Module R W] {ρ : Representation R τ.FiniteAdelicPoints V}
    {σ : Representation R τ.FiniteAdelicPoints W} (e : ρ.Equiv σ) :
    LinearMap.trace R _ (heckeLocalOperator hsplit σ s c f) =
      LinearMap.trace R _ (heckeLocalOperator hsplit ρ s c f) := by
  rw [← LinearMap.trace_conj' (heckeLocalOperator hsplit ρ s c f)
    (fixedVectorsEquiv e Kc.subgroup)]
  congr 1
  refine LinearMap.ext fun w => ?_
  rw [LinearEquiv.conj_apply_apply]
  change _ = fixedVectorsMap e.toIntertwiningMap Kc.subgroup
    (heckeLocalOperator hsplit ρ s c f ((fixedVectorsEquiv e Kc.subgroup).symm w))
  rw [fixedVectorsMap_heckeLocalOperator]
  exact congrArg _ ((fixedVectorsEquiv e Kc.subgroup).apply_symm_apply w).symm

/-! ## Scalar extension -/

/-- An endomorphism of a module that is not finitely generated has trace zero. -/
theorem trace_eq_zero_of_not_finite {R' N : Type*} [Field R'] [AddCommGroup N] [Module R' N]
    (hN : ¬ Module.Finite R' N) (S : Module.End R' N) : LinearMap.trace R' N S = 0 := by
  classical
  have h : ¬ ∃ t : Finset N, Nonempty (Module.Basis t R' N) :=
    fun ⟨_, ⟨b⟩⟩ => hN (Module.Finite.of_basis b)
  simp only [LinearMap.trace, h, ↓reduceDIte, LinearMap.zero_apply]

/-- Over fields, the trace of a scalar extension is the image of the trace, with no finiteness
hypothesis: both sides vanish for modules that are not finitely generated. -/
theorem trace_baseChange_of_field {k L M : Type*} [Field k] [Field L] [Algebra k L]
    [AddCommGroup M] [Module k M] (T : Module.End k M) :
    LinearMap.trace L (L ⊗[k] M) (T.baseChange L) = algebraMap k L (LinearMap.trace k M T) := by
  by_cases hM : Module.Finite k M
  · exact LinearMap.trace_baseChange T L
  · have hML : ¬ Module.Finite L (L ⊗[k] M) := fun h => hM (by
      rw [← Module.rank_lt_aleph0_iff] at h ⊢
      rwa [Module.rank_baseChange, Cardinal.lift_lt_aleph0] at h)
    rw [trace_eq_zero_of_not_finite hML, trace_eq_zero_of_not_finite hM, map_zero]

/-- The coefficients of a rational Hecke function viewed over a field `R'` of characteristic
zero are the images of its rational coefficients. -/
theorem rationalHeckeCoefficients_coe {G R' : Type*} [Group G] {J : Subgroup G} [Field R']
    [CharZero R'] (g : LevelHeckeAlgebra ℚ J) :
    ((KottwitzLocal.rationalHeckeCoefficients (L := R') g : HeckeSpace R' J J) : G ⧸ J →₀ R') =
      Finsupp.mapRange (algebraMap ℚ R') (map_zero _) g.1 :=
  rfl

/-- Rational combinations commute with tensoring by a fixed scalar. -/
theorem sum_mapRange_tmul {k L V X : Type*} [Field k] [Field L] [CharZero k] [CharZero L]
    [Algebra k L] [AddCommGroup V] [Module k V] (x : X →₀ ℚ) (a : L) (E : X → V) :
    (Finsupp.mapRange (algebraMap ℚ L) (map_zero _) x).sum (fun q r => r • (a ⊗ₜ[k] E q)) =
      a ⊗ₜ[k] (Finsupp.mapRange (algebraMap ℚ k) (map_zero _) x).sum (fun q r => r • E q) := by
  rw [Finsupp.sum_mapRange_index (h := fun q r => r • (a ⊗ₜ[k] E q)) (fun _ => zero_smul _ _),
    Finsupp.sum_mapRange_index (h := fun q r => r • E q) (fun _ => zero_smul _ _)]
  simp only [Finsupp.sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [TensorProduct.tmul_smul, ← algebraMap_smul L (algebraMap ℚ k (x q)), eq_ratCast (algebraMap ℚ k),
    eq_ratCast (algebraMap ℚ L), map_ratCast]

/-! ## Copies of a direct sum -/

/-- On the fixed vectors of `|I|` copies of a direct sum of representations, `h ∘ f` has `|I|`
times the trace it has on one copy. Both sides vanish when the fixed vectors of one copy are not
finite-dimensional. -/
theorem trace_heckeLocalOperator_directSum_copies {I Z : Type*} [Fintype I] {Y : Z → Type*} [∀ z, AddCommGroup (Y z)] [∀ z, Module R (Y z)]
    (σ : ∀ z, Representation R τ.FiniteAdelicPoints (Y z)) :
    LinearMap.trace R _
        (heckeLocalOperator hsplit (Representation.directSum fun p : I × Z => σ p.2) s c f) =
      Fintype.card I •
        LinearMap.trace R _ (heckeLocalOperator hsplit (Representation.directSum σ) s c f) := by
  classical
  let pr : I → fixedVectors (Representation.directSum fun p : I × Z => σ p.2) Kc.subgroup →ₗ[R]
      fixedVectors (Representation.directSum σ) Kc.subgroup :=
    fun i => fixedVectorsMap (copyProjection σ i) Kc.subgroup
  let inc : I → fixedVectors (Representation.directSum σ) Kc.subgroup →ₗ[R]
      fixedVectors (Representation.directSum fun p : I × Z => σ p.2) Kc.subgroup :=
    fun i => fixedVectorsMap (copyInclusion σ i) Kc.subgroup
  have hpi : ∀ i m, pr i (inc i m) = m := fun i m => Subtype.ext (by
    have h := LinearMap.congr_fun (copyProjection_comp_copyInclusion σ i i) (m : DirectSum Z Y)
    simp only [↓reduceIte] at h
    exact h)
  have hv : ∀ v, ∑ i, inc i (pr i v) = v := fun v => Subtype.ext (by
    have h := LinearMap.congr_fun (sum_copyInclusion_comp_copyProjection (I := I) σ)
      (v : DirectSum (I × Z) fun p => Y p.2)
    rw [LinearMap.sum_apply] at h
    rw [Submodule.coe_sum]
    exact h)
  set T := heckeLocalOperator hsplit (Representation.directSum fun p : I × Z => σ p.2) s c f
  set T' := heckeLocalOperator hsplit (Representation.directSum σ) s c f
  have hTsum : T = ∑ i, inc i ∘ₗ (T' ∘ₗ pr i) := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    conv_lhs => rw [← hv v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (fixedVectorsMap_heckeLocalOperator hsplit s c f (copyInclusion σ i) _).symm
  by_cases hM : Module.Finite R (fixedVectors (Representation.directSum σ) Kc.subgroup)
  · let F : (I → fixedVectors (Representation.directSum σ) Kc.subgroup) →ₗ[R]
        fixedVectors (Representation.directSum fun p : I × Z => σ p.2) Kc.subgroup :=
      ∑ i, inc i ∘ₗ LinearMap.proj i
    have : Module.Finite R
        (fixedVectors (Representation.directSum fun p : I × Z => σ p.2) Kc.subgroup) :=
      Module.Finite.of_surjective F fun v => ⟨fun i => pr i v, by
        simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        exact hv v⟩
    rw [hTsum, map_sum]
    trans ∑ _i : I, LinearMap.trace R _ T'
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
      congr 1
      refine LinearMap.ext fun m => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hpi]
    · rw [Finset.sum_const, Finset.card_univ]
  · rw [trace_eq_zero_of_not_finite hM, smul_zero]
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
    · rw [hTsum, Finset.univ_eq_empty, Finset.sum_empty, map_zero]
    · have hN : ¬ Module.Finite R
          (fixedVectors (Representation.directSum fun p : I × Z => σ p.2) Kc.subgroup) :=
        fun h => hM (Module.Finite.of_surjective (pr i₀) fun m => ⟨inc i₀ m, hpi i₀ m⟩)
      exact trace_eq_zero_of_not_finite hN T

/-- The operator `h ∘ f` on the fixed vectors of a direct sum `⨁_z σ_z` of representations on
quotient modules `M_z ⧸ p_z`, for the additive group structure `quotientDirectSumAddCommGroup`
of the direct sum. -/
def quotientDirectSumHeckeLocalOperator {Z : Type*} {M : Z → Type*} [∀ z, AddCommGroup (M z)]
    [∀ z, Module R (M z)] {p : ∀ z, Submodule R (M z)}
    (σ : ∀ z, Representation R τ.FiniteAdelicPoints (M z ⧸ p z)) :
    Module.End R (quotientDirectSumFixedVectors σ Kc.subgroup) :=
  heckeLocalOperator (instV := quotientDirectSumAddCommGroup p) hsplit
    (Representation.directSum σ) s c f

/-- If `ρ` is equivalent to `|I|` copies of a direct sum of representations on quotient modules,
`h ∘ f` has on the fixed vectors of `ρ` `|I|` times the trace it has on the fixed vectors of one
copy. -/
theorem trace_heckeLocalOperator_of_equiv_quotientDirectSum_copies {I Z : Type*} [Finite I]
    {M : Z → Type*} [∀ z, AddCommGroup (M z)] [∀ z, Module R (M z)]
    {p : ∀ z, Submodule R (M z)} (σ : ∀ z, Representation R τ.FiniteAdelicPoints (M z ⧸ p z))
    {V : Type*} [AddCommGroup V] [Module R V] {ρ : Representation R τ.FiniteAdelicPoints V}
    (e : ρ.Equiv (Representation.directSum fun q : I × Z => σ q.2)) :
    LinearMap.trace R _ (heckeLocalOperator hsplit ρ s c f) =
      (Nat.card I : R) *
        LinearMap.trace R _ (quotientDirectSumHeckeLocalOperator hsplit s c f σ) := by
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul]
  exact (trace_heckeLocalOperator_of_equiv
    (instW := quotientDirectSumAddCommGroup fun q : I × Z => p q.2)
    hsplit s c f e).symm.trans (trace_heckeLocalOperator_directSum_copies hsplit s c f σ)

variable {k L : Type*} [Field k] [Field L] [CharZero k] [CharZero L] [Algebra k L]
  [Algebra K₀ k] [Algebra K₀ L] [IsScalarTower K₀ k L]
  {V : Type*} [AddCommGroup V] [Module k V] (π : Representation k τ.FiniteAdelicPoints V)
  (hπ : IsSmooth π)

/-- Scalar extension of fixed vectors intertwines the local spherical Hecke operators. -/
theorem splitLocalHeckeAction_baseChange (t : L ⊗[k] fixedVectors π Kc.subgroup) :
    splitLocalHeckeAction (baseChangeRepresentation L π) hsplit f
        (fixedVectorsBaseChangeEquiv L π hπ Kc.subgroup t) =
      fixedVectorsBaseChangeEquiv L π hπ Kc.subgroup
        ((splitLocalHeckeAction π hsplit f).baseChange L t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    apply Subtype.ext
    rw [coe_fixedVectorsBaseChangeEquiv, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      Submodule.subtype_apply, splitLocalHeckeAction_coe, splitLocalHeckeAction_coe]
    unfold KottwitzLocal.sphericalHeckeAction
    rw [heckeAct_apply, heckeAct_apply, rationalHeckeCoefficients_coe,
      rationalHeckeCoefficients_coe]
    refine (Finsupp.sum_congr fun q _ => ?_).trans (sum_mapRange_tmul _ a
      (fun q => (π.comp (localInclusion p₀ τ)) (Quotient.out q)
        ((Submodule.inclusion (fixedVectors_le_localInclusion π hsplit) v :
          fixedVectors (π.comp (localInclusion p₀ τ)) Lp) : V)))
    rfl

omit [CharZero k] [CharZero L] in
/-- Scalar extension of fixed vectors intertwines the Hecke element `h`. -/
theorem levelHeckeCombination_smul_baseChange (t : L ⊗[k] fixedVectors π Kc.subgroup) :
    levelHeckeCombination Kc L s c • fixedVectorsBaseChangeEquiv L π hπ Kc.subgroup t =
      fixedVectorsBaseChangeEquiv L π hπ Kc.subgroup
        ((DistribSMul.toLinearMap k (fixedVectors π Kc.subgroup)
          (levelHeckeCombination Kc k s c)).baseChange L t) := by
  have hcomb : DistribSMul.toLinearMap k (fixedVectors π Kc.subgroup)
      (levelHeckeCombination Kc k s c) =
      ∑ g ∈ s, algebraMap K₀ k (c g) • doubleCosetOperator k Kc (fixedVectors π Kc.subgroup) g := by
    refine LinearMap.ext fun v => ?_
    simp only [DistribSMul.toLinearMap_apply, levelHeckeCombination, Finset.sum_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, doubleCosetOperator_apply, smul_assoc]
  rw [hcomb, ← LinearMap.baseChangeHom_apply, map_sum, LinearMap.sum_apply, map_sum,
    levelHeckeCombination, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LinearMap.baseChangeHom_apply, LinearMap.baseChange_smul, LinearMap.smul_apply,
    ← algebraMap_smul L (algebraMap K₀ k (c g))
      ((doubleCosetOperator k Kc (fixedVectors π Kc.subgroup) g).baseChange L t),
    LinearEquiv.map_smul,
    fixedVectorsBaseChangeEquiv_doubleCoset, smul_assoc, IsScalarTower.algebraMap_apply K₀ k L]

/-- Scalar extension of fixed vectors intertwines `h ∘ f`. -/
theorem heckeLocalOperator_baseChange (t : L ⊗[k] fixedVectors π Kc.subgroup) :
    heckeLocalOperator hsplit (baseChangeRepresentation L π) s c f
        (fixedVectorsBaseChangeEquiv L π hπ Kc.subgroup t) =
      fixedVectorsBaseChangeEquiv L π hπ Kc.subgroup
        ((heckeLocalOperator hsplit π s c f).baseChange L t) := by
  simp only [heckeLocalOperator]
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    splitLocalHeckeAction_baseChange hsplit f π hπ t]
  exact levelHeckeCombination_smul_baseChange s c π hπ _

include hπ in
/-- The trace of `h ∘ f` is compatible with extension of scalars. -/
theorem trace_heckeLocalOperator_baseChange :
    LinearMap.trace L _ (heckeLocalOperator hsplit (baseChangeRepresentation L π) s c f) =
      algebraMap k L (LinearMap.trace k _ (heckeLocalOperator hsplit π s c f)) := by
  rw [← trace_baseChange_of_field, ← LinearMap.trace_conj'
    (N := fixedVectors (baseChangeRepresentation L π) Kc.subgroup) _
    (fixedVectorsBaseChangeEquiv L π hπ Kc.subgroup)]
  congr 1
  refine LinearMap.ext fun w => ?_
  rw [LinearEquiv.conj_apply_apply, ← heckeLocalOperator_baseChange hsplit s c f π hπ,
    LinearEquiv.apply_symm_apply]

end Generic

/-! ## The trace on the Harris CM tower and Matsushima's formula -/

section Tower

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.AlgebraicGeometry KottwitzReal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

set_option hygiene false in
local notation "uniformization" => CMHarrisComplexUniformization D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q

set_option hygiene false in
local notation "levelSheaf(" ℓ ", " U' ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U')
      (HarrisCoefficientIntegers K ℓ)

set_option hygiene false in
/-- The representation of `GG(𝔸_f)` on `H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`. -/
local notation "automorphicCohomology(" χ ", " i ")" =>
  D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ
    (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ i


set_option hygiene false in
local notation "localTrace(" i ", " s ", " c ", " hs ", " f ")" =>
  cmHarrisTowerFixedHeckeLocalTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c hs f

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" =>
  ∀ U' : SmallCMLevel D, HasDerivedCategory.{wS} (levelSheaf(ℓ, U'))

set_option hygiene false in
/-- The Betti tower `colim_U H^i(S_U(ℂ)^I, W)` over `K`, for an index type `I`. -/
local notation "bettiRep(" I ", " i ")" =>
  (towerAction (cmHarrisBettiComponentLevelCohomology D C ρ I i ⋙ trivialModuleAction K)
    (isLevelTrivial_trivialModuleAction _
      (isLevelTrivial_cmHarrisBettiComponentLevelCohomology D C ρ I i))).V.representation

set_option hygiene false in
/-- The complex Betti tower `colim_U H^i(S_U(ℂ)^I, ℂ ⊗_K W)`. -/
local notation "complexRep(" I ", " i ")" =>
  (towerAction (cmHarrisComplexBettiLevelCohomology D C ρ I i)
    (isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ I i)).V.representation

/- `hsplit`: the level `K_U` splits at `p₀` as `L_p × K^{p₀}`. -/
variable (s : Finset D.rationalInvolution.FiniteAdelicPoints)
  (c : D.rationalInvolution.FiniteAdelicPoints → K) {p₀ : ℕ} [Fact p₀.Prime]
  {Lp : Subgroup (D.rationalInvolution.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
  {Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀)}
  (hsplit : (inverseOpposite U.obj).subgroup.map
      (D.rationalInvolution.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
    (Lp.comap (D.rationalInvolution.dividingLocalMap p₀
      ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
  (f : LevelHeckeAlgebra ℚ Lp)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Given the `λ`-adic–Betti comparison for the copies indexed by `I`, `tr(h_λ ∘ f | N^i_λ)` is
the image in `K_λ` of the trace of `h ∘ f` on the `K_U`-fixed vectors of the Betti tower over
`K`. -/
theorem cmHarrisTowerFixedHeckeLocalTrace_eq_algebraMap
    (u : uniformization) (hdiv : D.IsDivision)
    (hnat : CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid)
    (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (i : ℕ) :
    localTrace(i, s, c, hsplit, f) = algebraMap K (FiniteCompletion K lam.1)
      (LinearMap.trace K _ (heckeLocalOperator hsplit bettiRep(u.index, i) s c f)) := by
  have : CharZero (FiniteCompletion K lam.1) :=
    charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K lam.1)).injective
  let B := cmHarrisBettiComponentLevelCohomology D C ρ u.index i
  let hB := isLevelTrivial_cmHarrisBettiComponentLevelCohomology D C ρ u.index i
  let H := cmHarrisLambdaLevelCohomology.{wS, wR} D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam i
  let hH := isLevelTrivial_cmHarrisLambdaLevelCohomology.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
    lam i
  let α : B ⋙ ModuleCat.extendScalars (algebraMap K (FiniteCompletion K lam.1)) ≅
      H ⋙ Action.forget (ModuleCat.{0} (FiniteCompletion K lam.1))
        (Field.absoluteGaloisGroup F) := (hnat u hdiv ℓ lam i).some.symm
  let X := (towerAction H hH).V.representation
  let eS : (baseChangeRepresentation (FiniteCompletion K lam.1) X).Equiv X :=
    Representation.Equiv.mk (TensorProduct.lid (FiniteCompletion K lam.1) _)
      (fun g => LinearMap.ext (EquivariantForms.lid_baseChangeRepresentation X g))
  have h₁ : localTrace(i, s, c, hsplit, f) =
      LinearMap.trace (FiniteCompletion K lam.1) _
        (heckeLocalOperator hsplit (baseChangeRepresentation (FiniteCompletion K lam.1) X) s c f) :=
    rfl
  rw [h₁, ← trace_heckeLocalOperator_of_equiv hsplit s c f eS,
    trace_heckeLocalOperator_of_equiv hsplit s c f
      (towerRepresentationBaseChangeEquivOfIso B H hB hH α)]
  exact trace_heckeLocalOperator_baseChange hsplit s c f bettiRep(u.index, i)
    (towerAction (B ⋙ trivialModuleAction K) (isLevelTrivial_trivialModuleAction B hB)).V.isSmooth

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The trace of `h ∘ f` on the `K_U`-fixed vectors of the complex Betti tower is the image in
`ℂ` of its trace on the Betti tower over `K`. -/
theorem trace_heckeLocalOperator_complexBetti [Algebra K ℂ] (I : Type) (i : ℕ) :
    LinearMap.trace ℂ _ (heckeLocalOperator hsplit complexRep(I, i) s c f) =
      algebraMap K ℂ (LinearMap.trace K _ (heckeLocalOperator hsplit bettiRep(I, i) s c f)) := by
  let B := cmHarrisBettiComponentLevelCohomology D C ρ I i
  let hB := isLevelTrivial_cmHarrisBettiComponentLevelCohomology D C ρ I i
  let HC := cmHarrisComplexBettiLevelCohomology D C ρ I i
  let hHC := isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ I i
  let αC : B ⋙ ModuleCat.extendScalars (algebraMap K ℂ) ≅
      HC ⋙ Action.forget (ModuleCat.{0} ℂ) (PUnit : Type) :=
    eqToIso (congrArg (fun T => B ⋙ T) (extensionUsingAlgebra_eq (k := K) (L := ℂ)).symm)
  rw [trace_heckeLocalOperator_of_equiv hsplit s c f
    (towerRepresentationBaseChangeEquivOfIso B HC hB hHC αC)]
  exact trace_heckeLocalOperator_baseChange hsplit s c f bettiRep(I, i)
    (towerAction (B ⋙ trivialModuleAction K) (isLevelTrivial_trivialModuleAction B hB)).V.isSmooth

/-- **Matsushima's formula for traces.** The trace of `h ∘ f` on the `K_U`-fixed vectors of the
complex Betti tower of `|I|` copies is `|I|` times its trace on the `K_U`-fixed vectors of
`⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`. -/
theorem trace_heckeLocalOperator_complexBetti_eq_card_mul (hdiv : D.IsDivision)
    (hMat : CMHarrisBettiTowerMatsushimaStatement D C ρ) [Algebra K ℂ] (I : Type) [Finite I]
    (i : ℕ) :
    LinearMap.trace ℂ _ (heckeLocalOperator hsplit complexRep(I, i) s c f) =
      Nat.card I * LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hsplit s c f
        fun χ : positiveRealScalars →* ℂˣ => automorphicCohomology(χ, i)) := by
  exact trace_heckeLocalOperator_of_equiv_quotientDirectSum_copies hsplit s c f
    (fun χ : positiveRealScalars →* ℂˣ => automorphicCohomology(χ, i)) (hMat hdiv I i).some

/-- **The trace form of Matsushima's formula on the Harris CM tower.** Given the complex
uniformization by copies indexed by `I`, the `λ`-adic–Betti comparison and Matsushima's formula,
for every embedding `ι : K_λ → ℂ` over `K`, `ι(tr(h_λ ∘ f | N^i_λ))` is `|I|` times the trace
of `h ∘ f` on the `K_U`-fixed vectors of `⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`. -/
theorem cmHarrisTowerFixedHeckeLocalTrace_eq_card_mul
    (u : uniformization) (hdiv : D.IsDivision)
    (hnat : CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid)
    (hMat : CMHarrisBettiTowerMatsushimaStatement D C ρ) [Algebra K ℂ]
    (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (ι : FiniteCompletion K lam.1 →+* ℂ)
    (hι : ι.comp (algebraMap K (FiniteCompletion K lam.1)) = algebraMap K ℂ) (i : ℕ) :
    ι (localTrace(i, s, c, hsplit, f)) =
      Nat.card u.index * LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hsplit s c f
        fun χ : positiveRealScalars →* ℂˣ => automorphicCohomology(χ, i)) := by
  have := u.finite_index
  exact (congrArg ι (cmHarrisTowerFixedHeckeLocalTrace_eq_algebraMap D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U
      s c hsplit f u hdiv hnat ℓ lam i)).trans ((RingHom.congr_fun hι _).trans
    ((trace_heckeLocalOperator_complexBetti D C ρ U s c hsplit f u.index i).symm.trans
      (trace_heckeLocalOperator_complexBetti_eq_card_mul D C ρ U s c hsplit f hdiv hMat u.index i)))

end Tower

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
