import Langlands.Galois.QuadraticFrobeniusPatching.Polynomial
import Langlands.Shimura.Unitary.KottwitzSphericalTrace
import Langlands.Shimura.Unitary.KottwitzMinusculeCount
import Langlands.Shimura.LevelHeckeScalarExtension
import Langlands.Representation.Compact.CharZeroAverage
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The trace of the right-frame spherical test function -/

noncomputable section

set_option autoImplicit false

universe u v w uU uL uV uΩ

namespace Langlands.Shimura.KottwitzLocal

open Langlands.Cohomology.Weights LevelHecke KottwitzUnramified KottwitzDual

private theorem rootPowerSum_map {F M : Type*} [Field F] [Field M]
    {P : Polynomial F} (hP : P.Splits) (ι : F →+* M) (j : ℕ) :
    rootPowerSum (P.map ι) j = ι (rootPowerSum P j) := by
  rw [rootPowerSum, hP.roots_map ι, Multiset.map_map, rootPowerSum, map_multiset_sum,
    Multiset.map_map]
  simp only [Function.comp_apply, map_pow]

private theorem trace_pow_eq_rootPowerSum {F V α : Type*} [Field F] [IsAlgClosed F]
    [AddCommGroup V] [Module F V] [Fintype α] [DecidableEq α]
    (b : Module.Basis α F V) (f : Module.End F V) (j : ℕ) :
    LinearMap.trace F V (f ^ j) = rootPowerSum (LinearMap.toMatrix b b f).charpoly j := by
  let : Module.Finite F V := Module.Finite.of_basis b
  rw [LinearMap.trace_eq_matrix_trace F b, Matrix.trace_eq_sum_roots_charpoly,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix,
    GaloisRepresentation.QuadraticFrobeniusPatching.charpoly_pow]
  simpa only [GaloisRepresentation.frobeniusRootPower, rootPowerSum,
    Multiset.map_map, Function.comp_apply] using
    congrArg Multiset.sum (Polynomial.roots_multiset_prod_X_sub_C (f.charpoly.roots.map (· ^ j)))

private theorem trace_identity_of_algClosure {L M : Type*} [Field L] [Field M]
    {P : Polynomial L} {a : L} {j : ℕ}
    (h : algebraMap L (AlgebraicClosure L) a =
      rootPowerSum (P.map (algebraMap L (AlgebraicClosure L))) j)
    (ι : L →+* M) (hs : (P.map ι).Splits) :
    ι a = rootPowerSum (P.map ι) j := by
  let η : M →+* AlgebraicClosure M := algebraMap M (AlgebraicClosure M)
  let : Algebra L (AlgebraicClosure M) := (η.comp ι).toAlgebra
  let φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure M := IsAlgClosed.lift
  have hφ : φ.toRingHom.comp (algebraMap L (AlgebraicClosure L)) = η.comp ι :=
    RingHom.ext φ.commutes
  apply η.injective
  calc
    η (ι a) = φ (algebraMap L (AlgebraicClosure L) a) :=
      (RingHom.congr_fun hφ a).symm
    _ = φ (rootPowerSum (P.map (algebraMap L (AlgebraicClosure L))) j) := congrArg φ h
    _ = rootPowerSum ((P.map (algebraMap L (AlgebraicClosure L))).map φ.toRingHom) j :=
      (rootPowerSum_map (IsAlgClosed.splits _) φ.toRingHom j).symm
    _ = η (rootPowerSum (P.map ι) j) := by
      rw [Polynomial.map_map, hφ, ← Polynomial.map_map, rootPowerSum_map hs]

section Induction

variable {G F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field F]
  {J P : Subgroup G} (χ : Representation F P F)

private def evalAtOne :
    fixedVectors (Induction.smoothInduced P χ) J →ₗ[F] F where
  toFun f := Induction.eval P χ f.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem eval_mul_of_fixed
    (f : fixedVectors (Induction.smoothInduced P χ) J) (x : G) (k : J) :
    Induction.eval P χ f.1 (x * (k : G)) = Induction.eval P χ f.1 x :=
  congrArg (fun z => Induction.eval P χ z x) (f.property k)

private theorem eval_eq_of_coset
    (f : fixedVectors (Induction.smoothInduced P χ) J) {x y : G}
    (h : (x : G ⧸ J) = (y : G ⧸ J)) :
    Induction.eval P χ f.1 x = Induction.eval P χ f.1 y := by
  let k : J := ⟨x⁻¹ * y, QuotientGroup.eq.mp h⟩
  have hy : x * (k : G) = y := by change x * (x⁻¹ * y) = y; group
  rw [← hy, eval_mul_of_fixed χ f x k]

private theorem eval_eq_line
    (f : fixedVectors (Induction.smoothInduced P χ) J) (b : P) :
    Induction.eval P χ f.1 b = χ b 1 * evalAtOne χ f := by
  have hb := f.1.1.property b 1
  change Induction.eval P χ f.1 ((b : G) * 1) = χ b (evalAtOne χ f) at hb
  rw [mul_one] at hb
  calc
    _ = χ b (evalAtOne χ f) := hb
    _ = χ b (evalAtOne χ f • (1 : F)) := by rw [smul_eq_mul, mul_one]
    _ = _ := by rw [map_smul, smul_eq_mul, mul_comm]

private theorem evalAtOne_injective
    (b : G ⧸ J → P) (hb : ∀ q, q = (b q : G)) :
    Function.Injective (evalAtOne (J := J) χ) := by
  intro v w h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change Induction.eval P χ v.1 x = Induction.eval P χ w.1 x
  rw [eval_eq_of_coset χ v (hb (x : G ⧸ J)), eval_eq_of_coset χ w (hb (x : G ⧸ J)),
    eval_eq_line, eval_eq_line, h]

private theorem induction_hecke_scalar
    (b : G ⧸ J → P) (hb : ∀ q, q = (b q : G)) (a : HeckeSpace F J J)
    (f : fixedVectors (Induction.smoothInduced P χ) J) :
    heckeAct (Induction.smoothInduced P χ) J J a f =
      (a.val.sum fun q r => r * χ (b q) 1) • f := by
  apply evalAtOne_injective χ b hb
  let ev : Induction.SmoothFunctions P χ →ₗ[F] F :=
    { toFun := fun v => Induction.eval P χ v 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (heckeAct (Induction.smoothInduced P χ) J J a f : Induction.SmoothFunctions P χ) = _
  rw [heckeAct_apply, Finsupp.sum, map_sum, map_smul, Finsupp.sum, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul]
  change _ * Induction.eval P χ f.1 (1 * (Quotient.out q : G)) =
    _ * χ (b q) 1 * evalAtOne χ f
  rw [one_mul, eval_eq_of_coset χ f ((QuotientGroup.out_eq' q).trans (hb q)), eval_eq_line,
    mul_assoc]

private def subrepresentationInclusion {V : Type*} [AddCommGroup V] [Module F V]
    {ρ : Representation F G V} (S : Subrepresentation ρ) :
    S.toRepresentation.IntertwiningMap ρ where
  toLinearMap := S.toSubmodule.subtype
  isIntertwining' _ := rfl

private theorem quotient_induction_hecke [CharZero F]
    {V : Type*} [AddCommGroup V] [Module F V] (ρ : Representation F G V)
    (hρ : IsSmooth ρ) (K : CompactOpenLevel G) (b : G ⧸ K.subgroup → P)
    (hb : ∀ q, q = (b q : G))
    (hsub : IsSubquotientOf (Induction.smoothInduced P χ) ρ) (a : HeckeSpace F K.subgroup K.subgroup) :
    Module.finrank F (fixedVectors ρ K.subgroup) ≤ 1 ∧
      heckeAct ρ K.subgroup K.subgroup a =
        (a.val.sum fun q r => r * χ (b q) 1) • 1 := by
  obtain ⟨S, f, hf⟩ := hsub
  let i := subrepresentationInclusion S
  have hi : Function.Injective i := Subtype.val_injective
  have hS : IsSmooth S.toRepresentation :=
    isSmooth_of_injective i hi (Induction.smoothInduced_smooth P χ)
  have hsurj : Function.Surjective (fixedVectorsMap f K.subgroup) :=
    Compact.CharZero.fixedVectorMap_surjective _ _ hS hρ K.openSubgroup K.isCompact f hf
  have hiJ : Function.Injective (fixedVectorsMap i K.subgroup) := by
    intro x y h
    apply Subtype.ext
    apply hi
    exact congrArg (fun z => z.1) h
  let e := (evalAtOne χ).comp (fixedVectorsMap i K.subgroup)
  have he : Function.Injective e := (evalAtOne_injective χ b hb).comp hiJ
  let : Module.Finite F (fixedVectors S.toRepresentation K.subgroup) :=
    Module.Finite.of_injective e he
  refine ⟨(LinearMap.finrank_le_finrank_of_surjective hsurj).trans ?_, ?_⟩
  · simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective he
  · ext v
    obtain ⟨x, rfl⟩ := hsurj v
    have hx : heckeAct S.toRepresentation K.subgroup K.subgroup a x =
        (a.val.sum fun q r => r * χ (b q) 1) • x := by
      apply hiJ
      rw [fixedVectorsMap_heckeAct, map_smul, induction_hecke_scalar χ b hb]
    rw [← fixedVectorsMap_heckeAct, hx, map_smul]
    rfl

end Induction

private theorem grouped_coefficients {ι α F : Type*} [Field F] [CharZero F]
    (f : ι →₀ ℚ) (e : ι → α) (w : α → F) (a : α) :
    (f.sum fun q z => Finsupp.single (e q) ((z : F) * w (e q))) a =
      ((f.mapDomain e a : ℚ) : F) * w a := by
  classical
  rw [Finsupp.sum_apply, Finsupp.mapDomain_apply, Rat.cast_finsupp_sum]
  simp only [Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : e q = a
  · rw [h, Finsupp.single_eq_same, Finsupp.single_eq_same]
  · simp [Finsupp.single_eq_of_ne' h]

private theorem weighted_sum_mapDomain {ι α F : Type*} [Field F] [CharZero F]
    (f : ι →₀ ℚ) (e : ι → α) (w : α → F) :
    (f.mapDomain e).sum (fun a z => (z : F) * w a) =
      f.sum fun q z => (z : F) * w (e q) := by
  refine Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => ?_)
  rw [Rat.cast_add, add_mul]

section BaseField

open NumberField IsDedekindDomain Langlands.Global.AdelicFunctoriality
open scoped NumberField TensorProduct

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)
variable (C : GeometricChart c θ)

private theorem residuePrime_rationalPlace (p : ℕ) [Fact p.Prime] :
    residuePrime (rationalPrimePlace p) = p :=
  congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, Fact.out⟩)

private theorem prime_zpow_injective (F : Type*) [Field F] [CharZero F] :
    Function.Injective (fun z : ℤ => (p : F) ^ z) := by
  intro a b hab
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  apply zpow_right_injective₀ (lt_trans zero_lt_one hp) (ne_of_gt hp)
  apply (algebraMap ℚ F).injective
  change (algebraMap ℚ F) ((p : ℚ) ^ a) = (algebraMap ℚ F) ((p : ℚ) ^ b)
  simp only [map_zpow₀, map_natCast]
  exact hab

omit [Module.Finite ℚ A] in
private theorem pointMatrices_base (g : LocalPoints σ (rationalPrimePlace p)) (i : K →+* ℂ) :
    pointMatrices C (baseEmbedding p) g i =
      ((pointUnit c.charts g : MatrixProduct K (rationalPrimePlace p) n)
        (harrisPlace p θ i)).map (C.placeEmbedding i) := by
  rw [pointUnit_val]
  exact C.extendsChart _ i

omit [Module.Finite ℚ A] in
private theorem baseCocharPoint {a : Cocharacter E n} {t : LocalPoints σ (rationalPrimePlace p)}
    (ht : IsCocharacterPoint hΦ C (baseEmbedding p) a t) :
    ∃ m : localCocharacters E K (rationalPrimePlace p) n,
      embeddingCochar θ Φ m = a ∧
      (c.cocharHom (Multiplicative.ofAdd m) : LocalPoints σ (rationalPrimePlace p)) = t := by
  classical
  let e := cmFactorEmbeddingEquiv Φ hΦ
  let pick (w : FinitePlacesAbove K (rationalPrimePlace p)) :=
    (harrisPlace_surjective p θ w).choose
  have hpick (w : FinitePlacesAbove K (rationalPrimePlace p)) :
      harrisPlace p θ (pick w) = w := (harrisPlace_surjective p θ w).choose_spec
  let m₀ (w : FinitePlacesAbove K (rationalPrimePlace p)) (k : Fin n) :=
    cocharExtend a (e.symm (pick w)) k
  let M := (pointUnit c.charts t : MatrixProduct K (rationalPrimePlace p) n)
  have htM (x : (E →+* ℝ) × Bool) :
      M (harrisPlace p θ (e x)) =
        Matrix.diagonal fun k =>
          (p : (harrisPlace p θ (e x)).1.adicCompletion K) ^ cocharExtend a x k := by
    have h := ht.2 x
    change pointMatrices C (baseEmbedding p) t (e x) = _ at h
    rw [pointMatrices_base C] at h
    apply Matrix.ext
    intro k l
    apply (C.placeEmbedding (e x)).injective
    have hkl := congrArg (fun d : Matrix (Fin n) (Fin n) (PadicAlgCl p) => d k l) h
    change (C.placeEmbedding (e x)) (M (harrisPlace p θ (e x)) k l) = _ at hkl
    rw [hkl]
    by_cases h : k = l
    · simp only [Matrix.diagonal_apply, h, ↓reduceIte, map_zpow₀, map_natCast]
    · simp only [Matrix.diagonal_apply, h, ↓reduceIte, map_zero]
  have hM (w : FinitePlacesAbove K (rationalPrimePlace p)) :
      M w = Matrix.diagonal fun k => (p : w.1.adicCompletion K) ^ m₀ w k := by
    have h := htM (e.symm (pick w))
    have hw : harrisPlace p θ (e (e.symm (pick w))) = w := by rw [e.apply_symm_apply, hpick]
    generalize harrisPlace p θ (e (e.symm (pick w))) = w' at h hw
    subst w'
    exact h
  have hmult : (t.1.2 : BaseField p) = (p : BaseField p) ^ a.1 := by
    apply (baseEmbedding p).injective
    change (baseEmbedding p) (t.1.2 : BaseField p) = (baseEmbedding p) ((p : BaseField p) ^ a.1)
    rw [map_zpow₀, map_natCast]
    exact ht.1
  have hrel (w : FinitePlacesAbove K (rationalPrimePlace p)) (k : Fin n) :
      m₀ w k + m₀ (placeConj (E := E) (rationalPrimePlace p) w) (Fin.rev k) = a.1 := by
    have h := congrArg (fun (x : MatrixProduct K (rationalPrimePlace p) n) => x w k k)
      (pointUnit_similitude c.charts t)
    change (M w * transportedInvolution σ c.charts M w) k k =
      chartEquiv c.charts (algebraMap (BaseField p) _ (t.1.2 : BaseField p)) w k k at h
    simp only [hmult, chartEquiv_algebraMap, Matrix.algebraMap_matrix_apply, ↓reduceIte,
      Algebra.algebraMap_self, map_zpow₀, map_natCast] at h
    have hdiag := congrArg
      (fun N => (N * transportedInvolution σ c.charts M w) k k) (hM w)
    rw [Matrix.diagonal_mul, c.transportedInvolution_apply, hM (placeConj (E := E) _ w),
      Matrix.diagonal_apply_eq, map_zpow₀, map_natCast] at hdiag
    obtain ⟨i, rfl⟩ := harrisPlace_surjective p θ w
    have he := congrArg (C.placeEmbedding i) (hdiag.symm.trans h)
    have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    simp only [map_mul, map_zpow₀, map_natCast,
      ← zpow_add₀ hp] at he
    exact prime_zpow_injective (p := p) _ he
  let m : localCocharacters E K (rationalPrimePlace p) n := ⟨(m₀, a.1), hrel⟩
  refine ⟨m, Prod.ext rfl ?_, ?_⟩
  · funext τ k
    change m₀ (harrisPlace p θ (Φ τ)) k = a.2 τ k
    apply prime_zpow_injective (p := p) (F := PadicAlgCl p)
    have h := congrArg (fun d => (C.placeEmbedding (Φ τ)) (d k k))
      ((hM (harrisPlace p θ (Φ τ))).symm.trans (htM (τ, true)))
    change (C.placeEmbedding (Φ τ)) (Matrix.diagonal (fun l =>
      (p : (harrisPlace p θ (Φ τ)).1.adicCompletion K) ^ m₀ (harrisPlace p θ (Φ τ)) l) k k) =
      (C.placeEmbedding (Φ τ)) (Matrix.diagonal (fun l =>
        (p : (harrisPlace p θ (Φ τ)).1.adicCompletion K) ^ a.2 τ l) k k) at h
    simpa only [Matrix.diagonal_apply_eq, map_zpow₀, map_natCast] using h
  · apply points_ext c.charts
    · change (pointUnit c.charts (c.cocharPoint m).1 : MatrixProduct K (rationalPrimePlace p) n) = M
      rw [c.pointUnit_cocharPoint]
      funext w
      rw [cocharMatrixUnit_val, hM]
      simp only [Units.val_zpow_eq_zpow_val, primeUnit, Units.val_mk0, residuePrime_rationalPlace]
      rfl
    · change (c.cocharPoint m).1.1.2 = t.1.2
      apply Units.ext
      rw [c.cocharPoint_multiplier, hmult, Units.val_zpow_eq_zpow_val,
        rationalPrimeUnit, Units.val_mk0, residuePrime_rationalPlace]

omit [Module.Finite ℚ A] in
private theorem baseUnipotent_projection {g : LocalPoints σ (rationalPrimePlace p)}
    (hg : IsUpperUnipotent C (baseEmbedding p) g) :
    ∃ b : c.borel, (b : LocalPoints σ (rationalPrimePlace p)) = g ∧ c.torusProjection b = 1 := by
  let M := (pointUnit c.charts g : MatrixProduct K (rationalPrimePlace p) n)
  have hM (w : FinitePlacesAbove K (rationalPrimePlace p)) (k : Fin n) :
      M w k k = 1 := by
    obtain ⟨i, rfl⟩ := harrisPlace_surjective p θ w
    apply (C.placeEmbedding i).injective
    simpa only [pointMatrices_base C, Matrix.map_apply, map_one] using hg.2.1 i k
  have hb : g ∈ c.borel := by
    intro w k l hlk
    obtain ⟨i, rfl⟩ := harrisPlace_surjective p θ w
    apply (C.placeEmbedding i).injective
    simpa only [pointMatrices_base C, Matrix.map_apply, map_zero] using hg.2.2 i k l hlk
  refine ⟨⟨g, hb⟩, rfl, ?_⟩
  apply Subtype.ext
  apply points_ext c.charts
  · change (pointUnit c.charts (c.torusPart ⟨g, hb⟩).1 : MatrixProduct K (rationalPrimePlace p) n) =
      (pointUnit c.charts (1 : LocalPoints σ (rationalPrimePlace p)) : MatrixProduct K (rationalPrimePlace p) n)
    rw [c.pointUnit_torusPart, map_one, Units.val_one, ← diagPart_one (K := K)]
    refine funext fun w => congrArg Matrix.diagonal (funext fun k => ?_)
    simpa only [Pi.one_apply, Matrix.one_apply_eq] using hM w k
  · exact hg.1

omit [Module.Finite ℚ A] in
private theorem baseBorelRepresentative
    (I : IwasawaExponents hΦ C (baseEmbedding p) c.level)
    (q : LocalPoints σ (rationalPrimePlace p) ⧸ c.level) :
    ∃ b : c.borel, ∃ m : localCocharacters E K (rationalPrimePlace p) n,
      q = (b : LocalPoints σ (rationalPrimePlace p)) ∧
      embeddingCochar θ Φ m = I.exponent q ∧
      c.torusProjection b = c.cocharHom (Multiplicative.ofAdd m) := by
  obtain ⟨t, u, ht, hu, hq⟩ := (I.exponent_spec q (I.exponent q)).mp rfl
  obtain ⟨m, hm, rfl⟩ := baseCocharPoint hΦ C ht
  obtain ⟨b, rfl, hb⟩ := baseUnipotent_projection C hu
  let t' := c.cocharHom (Multiplicative.ofAdd m)
  let b' : c.borel := ⟨t', t'.property.1⟩
  refine ⟨b' * b, m, hq, hm, ?_⟩
  rw [map_mul, hb, mul_one]
  exact Subtype.ext (c.torusProjection_of_mem_torus b' t'.property)

private theorem sphericalTrace_base_sum
    {L : Type uL} [Field L] [CharZero L] {Ω : Type uΩ} [Field Ω] [Algebra L Ω]
    (π : SmoothRep.{uL, w, uV} L (LocalPoints σ (rationalPrimePlace p)))
    (hπ : π.IsAdmissible) (J : CompactOpenLevel (LocalPoints σ (rationalPrimePlace p)))
    (hJ : J.subgroup = c.level)
    (ξ : c.torus →* Ωˣ) (hξ : c.HasPrincipalSeriesParameter π ξ)
    (s : SqrtPrime (rationalPrimePlace p) Ω) (t : Ωˣ × ((E →+* ℝ) → Fin n → Ωˣ))
    (ht : IsNormalizedLift c θ (Φ := Φ) s ξ t)
    (I : IwasawaExponents hΦ C (baseEmbedding p) c.level)
    (f : LevelHeckeAlgebra ℚ c.level) :
    algebraMap L Ω (sphericalHeckeTrace π.representation f) =
      f.val.sum fun q z => (z : Ω) * (s.1 : Ω) ^ (-twoRhoPairing (I.exponent q)) *
        (cocharPairing t (I.exponent q) : Ω) := by
  classical
  rcases J with ⟨⟨J, hOpen⟩, hCompact⟩
  change J = c.level at hJ
  subst J
  let J := (⟨⟨c.level, hOpen⟩, hCompact⟩ : CompactOpenLevel (LocalPoints σ (rationalPrimePlace p)))
  let : CharZero Ω := Algebra.charZero_of_charZero L Ω
  let ρ := Cohomology.baseChangeRepresentation Ω π.representation
  let e := fixedVectorsBaseChangeEquiv Ω π.representation π.isSmooth c.level
  have hρ : IsSmooth ρ := Cohomology.isSmooth_baseChangeRepresentation Ω π.isSmooth
  choose b m hb hm hproj using baseBorelRepresentative hΦ C I
  have ha : IsSubquotientOf (Induction.smoothInduced c.borel (c.borelLine ξ)) ρ := hξ.2.2
  have hsum := quotient_induction_hecke (c.borelLine ξ) ρ hρ J b hb ha
    (rationalHeckeCoefficients f : HeckeSpace Ω c.level c.level)
  let : Module.Finite L (fixedVectors π.representation c.level) := hπ.2 J.openSubgroup
  have hdimle : Module.finrank L (fixedVectors π.representation c.level) ≤ 1 := by
    rw [← Module.finrank_baseChange (R := Ω), e.finrank_eq]
    exact hsum.1
  have hdimpos : 0 < Module.finrank L (fixedVectors π.representation c.level) := by
    have : Nontrivial (fixedVectors π.representation c.level) :=
      Submodule.nontrivial_iff_ne_bot.mpr hξ.1.2.2
    exact Module.finrank_pos
  have hdim : Module.finrank Ω (fixedVectors ρ c.level) = 1 := by
    rw [← e.finrank_eq, Module.finrank_baseChange]
    exact le_antisymm hdimle hdimpos
  let F : LevelHeckeAlgebra L c.level := rationalHeckeCoefficients f
  let FΩ : LevelHeckeAlgebra Ω c.level := rationalHeckeCoefficients f
  have hF : changeCoefficientRing c.level (algebraMap L Ω) F = FΩ := by
    apply Subtype.ext
    apply Finsupp.ext
    intro q
    change (Finsupp.mapRange (algebraMap L Ω) (map_zero _) F.val) q =
      (algebraMap ℚ Ω) (f.val q)
    simp only [Finsupp.mapRange_apply, F, rationalHeckeCoefficients]
    exact (IsScalarTower.algebraMap_apply ℚ L Ω _).symm
  have he : e.conj ((sphericalHeckeAction π.representation f).baseChange Ω) =
      heckeAct ρ c.level c.level (rationalHeckeCoefficients f) := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    change e ((sphericalHeckeAction π.representation f).baseChange Ω (e.symm (e z))) = _
    rw [e.symm_apply_apply]
    change e ((heckeAct π.representation c.level c.level F).baseChange Ω z) = FΩ • e z
    rw [← hF]
    exact fixedVectorsBaseChangeEquiv_hecke c.level π.representation π.isSmooth F z
  let : Module.Finite Ω (fixedVectors ρ c.level) := Module.Finite.of_surjective e.toLinearMap e.surjective
  let : Module.Free Ω (fixedVectors ρ c.level) :=
    Module.Free.of_divisionRing Ω (fixedVectors ρ c.level)
  have htrace : LinearMap.trace Ω (fixedVectors ρ c.level) 1 = 1 := by
    simpa only [hdim, Nat.cast_one] using LinearMap.trace_one Ω (fixedVectors ρ c.level)
  rw [← sphericalHeckeTrace_baseChange,
    ← LinearMap.trace_conj' (N := fixedVectors ρ c.level) _ e, he, hsum.2,
    map_smul, htrace, smul_eq_mul, mul_one]
  change (f.val.mapRange (algebraMap ℚ Ω) (map_zero _)).sum
    (fun q z => z * c.borelLine ξ (b q) 1) = _
  rw [Finsupp.sum_mapRange_index (h := fun q z => z * c.borelLine ξ (b q) 1)
    (fun q => zero_mul _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  let z : ℚ := f.val q
  change (algebraMap ℚ Ω) z * c.borelLine ξ (b q) 1 =
    (z : Ω) * (s.1 : Ω) ^ (-twoRhoPairing (I.exponent q)) * (cocharPairing t (I.exponent q) : Ω)
  rw [UnramifiedChart.borelLine_apply, mul_one, hproj q, ← hm q, ht (m q), Units.val_mul,
    Units.val_zpow_eq_zpow_val, mul_assoc, mul_left_comm ((s.1 : Ω) ^ _),
    ← zpow_add₀ s.1.ne_zero, neg_add_cancel, zpow_zero, mul_one]
  rfl

end BaseField

section SatakeBaseChange

open NumberField

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

omit [IsScalarTower E K A] in
private theorem satake_coefficients (B : SphericalBaseChange hΦ D)
    (f : LevelHeckeAlgebra ℚ D.extensionSubgroup) :
    (B.hom f).val.mapDomain B.baseIwasawa.exponent =
      f.val.mapDomain (normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ nfun * j) ∘
        B.extensionIwasawa.exponent) := by
  classical
  let r := localDegree p θ nfun * j
  let N := normCochar n (frobeniusCMPerm hΦ θ) r
  let z : ℂ := Real.sqrt (p : ℝ)
  let W (a : Cocharacter E n) := z ^ (-twoRhoPairing a)
  let F₁ := (B.hom f).val
  let F₂ := f.val
  change F₁.mapDomain _ = F₂.mapDomain _
  have hz : z ≠ 0 := by
    change (↑(Real.sqrt (p : ℝ)) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast (Fact.out : p.Prime).pos))
  have hw (a : Cocharacter E n) : z ^ (-((r : ℤ) * twoRhoPairing a)) = W (N a) := by
    change z ^ (-((r : ℤ) * twoRhoPairing a)) =
      z ^ (-twoRhoPairing (normCochar n (frobeniusCMPerm hΦ θ) r a))
    rw [twoRhoPairing_normCochar]
  have h := B.satake_eq f
  change (F₁.sum fun q b =>
      Finsupp.single (B.baseIwasawa.exponent q)
        ((b : ℂ) * z ^ (-(↑(1 : ℕ) : ℤ) * twoRhoPairing (B.baseIwasawa.exponent q)))) =
    (F₂.sum fun q b =>
      Finsupp.single (B.extensionIwasawa.exponent q)
        ((b : ℂ) * z ^ (-(r : ℤ) * twoRhoPairing (B.extensionIwasawa.exponent q)))).mapDomain N at h
  simp only [Finsupp.sum, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    Nat.cast_one, neg_mul, one_mul] at h
  change (F₁.sum fun q z =>
      Finsupp.single (B.baseIwasawa.exponent q) ((z : ℂ) * W (B.baseIwasawa.exponent q))) =
    F₂.sum (fun q b => Finsupp.single (N (B.extensionIwasawa.exponent q))
      ((b : ℂ) * z ^ (-((r : ℤ) * twoRhoPairing (B.extensionIwasawa.exponent q))))) at h
  simp only [hw] at h
  apply Finsupp.ext
  intro a
  have ha := DFunLike.congr_fun h a
  have h₁ := grouped_coefficients F₁ B.baseIwasawa.exponent W a
  have h₂ := grouped_coefficients F₂ (N ∘ B.extensionIwasawa.exponent) W a
  exact_mod_cast mul_right_cancel₀ (zpow_ne_zero _ hz) (h₁.symm.trans (ha.trans h₂))

omit [IsScalarTower E K A] in
private theorem sphericalTrace_extension_sum (B : SphericalBaseChange hΦ D)
    {Ω : Type uΩ} [Field Ω] [CharZero Ω] (s : SqrtPrime (rationalPrimePlace p) Ω)
    (t : Ωˣ × ((E →+* ℝ) → Fin n → Ωˣ)) (f : LevelHeckeAlgebra ℚ D.extensionSubgroup) :
    ((B.hom f).val.sum fun q z => (z : Ω) * (s.1 : Ω) ^ (-twoRhoPairing (B.baseIwasawa.exponent q)) *
        (cocharPairing t (B.baseIwasawa.exponent q) : Ω)) =
      f.val.sum fun q z => (z : Ω) *
        (s.1 : Ω) ^ (-(↑(localDegree p θ nfun * j) : ℤ) * twoRhoPairing (B.extensionIwasawa.exponent q)) *
        (cocharPairing t (normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ nfun * j)
          (B.extensionIwasawa.exponent q)) : Ω) := by
  let N := normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ nfun * j)
  let W (a : Cocharacter E n) := (s.1 : Ω) ^ (-twoRhoPairing a) * (cocharPairing t a : Ω)
  simp only [mul_assoc]
  change ((B.hom f).val.sum fun q z => (z : Ω) * W (B.baseIwasawa.exponent q)) = _
  rw [← weighted_sum_mapDomain, satake_coefficients B, weighted_sum_mapDomain]
  refine Finset.sum_congr rfl fun q _ => ?_
  change (↑(f.val q) : Ω) * ((s.1 : Ω) ^ (-twoRhoPairing (N (B.extensionIwasawa.exponent q))) *
    (cocharPairing t (N (B.extensionIwasawa.exponent q)) : Ω)) = _
  simp only [N, twoRhoPairing_normCochar, neg_mul]

end SatakeBaseChange


section MinusculeSatake

open NumberField
open scoped Classical

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local notation "f" => (localDegree p θ nfun)
local notation "r" => (localDegree p θ nfun * j)
local notation "h" => cmHodge hΦ nfun
local notation "G" => frobeniusCMPerm hΦ θ
local notation "Stable" a => (cocharPullback n (G ^ r) a = a)

private theorem grouped_phi_fibre (B : SphericalBaseChange hΦ D) (a : Cocharacter E n) :
    D.phi.val.mapDomain B.extensionIwasawa.exponent a = (Nat.card (MinusculeFibre hΦ D B a) : ℚ) := by
  let Q := D.phi.val.support.filter fun q => B.extensionIwasawa.exponent q = a
  let e : MinusculeFibre hΦ D B a ≃ Q := Equiv.subtypeEquivRight fun q => by
    simp only [Q, Finset.mem_filter]
  have hcard : Nat.card (MinusculeFibre hΦ D B a) = Q.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard, Finsupp.mapDomain_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  change (∑ q ∈ Q, D.phi.val q) = _
  rw [show (∑ q ∈ Q, D.phi.val q) = ∑ _q ∈ Q, (1 : ℚ) from Finset.sum_congr rfl fun q hq =>
    phi_apply_of_mem_support D (Finset.mem_filter.mp hq).1, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem grouped_phi_weights (B : SphericalBaseChange hΦ D)
    (hn : 0 < n) (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n) :
    D.phi.val.mapDomain B.extensionIwasawa.exponent = ∑ T : (∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)),
      if Stable (frameBasisWeight T) then Finsupp.single (frameBasisWeight T)
        (↑(p ^ (r * radicalDimension hΦ (frameBasisWeight T)) : ℕ) : ℚ) else 0 := by
  ext a
  rw [grouped_phi_fibre B, Finsupp.finsetSum_apply]
  by_cases ha : IsMinusculeExponent hΦ nfun a
  · obtain ⟨T, rfl⟩ := (exists_frameBasisWeight_iff_isMinuscule hΦ hconj a).mpr ha
    rw [Finset.sum_eq_single T]
    · by_cases hF : Stable (frameBasisWeight T)
      · rw [card_minusculeFibre hΦ D B hn hunr hconj ha hF, ite_eq_left hF, Finsupp.single_eq_same]
      · let : IsEmpty (MinusculeFibre hΦ D B (frameBasisWeight T)) := ⟨fun q => hF (by
          rw [← q.property.2]
          exact (phi_support_exponent hΦ D B hn hconj q.property.1).2)⟩
        simp [hF]
    · intro U _ hU
      have he := frameBasisWeight_injective.ne hU
      by_cases hF : Stable (frameBasisWeight U) <;> simp [hF, he]
    · simp
  · let : IsEmpty (MinusculeFibre hΦ D B a) := ⟨fun q => ha (by
      rw [← q.property.2]
      exact (phi_support_exponent hΦ D B hn hconj q.property.1).1)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun T _ => ?_
    have he : frameBasisWeight T ≠ a := fun e => ha
      ((exists_frameBasisWeight_iff_isMinuscule hΦ hconj a).mp ⟨T, e⟩)
    by_cases hF : Stable (frameBasisWeight T) <;> simp [hF, he]

private theorem normalized_fibre_card_pow {Ω : Type*} [Field Ω] [CharZero Ω]
    (s : SqrtPrime (rationalPrimePlace p) Ω)
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n)
    (a : Cocharacter E n) (ha : IsMinusculeExponent hΦ nfun a) :
    (↑(p ^ (r * radicalDimension hΦ a) : ℕ) : Ω) * (s.1 : Ω) ^ (-(↑r : ℤ) * twoRhoPairing a) =
      (s.1 : Ω) ^ (r * hodgeDim h) := by
  have hs : (s.1 : Ω) ^ 2 = (p : Ω) := by simpa only [residuePrime_rationalPlace] using s.2
  have he : ((2 * (r * radicalDimension hΦ a) : ℕ) : ℤ) + (-(↑r : ℤ) * twoRhoPairing a) =
      ((r * hodgeDim h : ℕ) : ℤ) := by
    push_cast
    linear_combination (r : ℤ) * two_radicalDimension_eq hΦ hconj ha
  rw [Nat.cast_pow, ← hs, ← pow_mul, ← zpow_natCast, ← zpow_add₀ s.1.ne_zero, he, zpow_natCast]

private theorem minusculeSatake_sum (B : SphericalBaseChange hΦ D)
    (hn : 0 < n) (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n)
    {Ω : Type*} [Field Ω] [CharZero Ω] (s : SqrtPrime (rationalPrimePlace p) Ω)
    (t : Ωˣ × ((E →+* ℝ) → Fin n → Ωˣ)) :
    D.phi.val.sum (fun q z => (z : Ω) *
      (s.1 : Ω) ^ (-(↑r : ℤ) * twoRhoPairing (B.extensionIwasawa.exponent q)) *
      (cocharPairing t (normCochar n G r (B.extensionIwasawa.exponent q)) : Ω)) =
    (s.1 : Ω) ^ (r * hodgeDim h) * ∑ T : (∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)),
      if Stable (frameBasisWeight T) then (cocharPairing t (normCochar n G r (frameBasisWeight T)) : Ω)
        else 0 := by
  let w (a : Cocharacter E n) : Ω := (s.1 : Ω) ^ (-(↑r : ℤ) * twoRhoPairing a) *
    (cocharPairing t (normCochar n G r a) : Ω)
  let eval : (Cocharacter E n →₀ ℚ) →+ Ω :=
    { toFun := fun g => g.sum fun a z => (z : Ω) * w a
      map_zero' := Finsupp.sum_zero_index
      map_add' x y := Finsupp.sum_add_index' (fun a => by simp)
        (fun a z z' => by rw [Rat.cast_add, add_mul]) }
  simp only [mul_assoc]
  change (D.phi.val.sum fun q z => (z : Ω) * w (B.extensionIwasawa.exponent q)) = _
  rw [← weighted_sum_mapDomain D.phi.val B.extensionIwasawa.exponent w]
  change eval (D.phi.val.mapDomain B.extensionIwasawa.exponent) = _
  rw [grouped_phi_weights B hn hunr hconj, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hF : Stable (frameBasisWeight T)
  · simp only [hF, ite_true, eval, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finsupp.sum_single_index (by rw [Rat.cast_zero, zero_mul])]
    simp only [w, Rat.cast_natCast, ← mul_assoc]
    rw [normalized_fibre_card_pow (hΦ := hΦ) (j := j) s hconj _
      ((exists_frameBasisWeight_iff_isMinuscule hΦ hconj _).mp ⟨T, rfl⟩)]
  · rw [ite_eq_right hF, map_zero, ite_eq_right hF, mul_zero]

variable (hΦ) in
/-- The actual spherical trace of the ordinary base-change image is the
power sum of the right-frame Frobenius polynomial over each coefficient
realization in which it splits. -/
theorem sphericalTraceIdentity (B : SphericalBaseChange hΦ D)
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n) :
    SphericalTraceIdentity.{u, v, w, uU, uL, uV, uΩ} hΦ B hconj := by
  intro hunr _hj L _ _ π hπ s P hP
  obtain ⟨ξ, t, hξ, ht, hpoly⟩ := hP
  let Ω := AlgebraicClosure L
  let : CharZero Ω := Algebra.charZero_of_charZero L Ω
  have hn := positive_size_of_sphericalBaseChange hΦ D B
  have htr : algebraMap L Ω (sphericalHeckeTrace π.representation B.fj) =
      rootPowerSum (P.map (algebraMap L Ω)) j := by
    change algebraMap L Ω (sphericalHeckeTrace π.representation (B.hom D.phi)) = _
    rw [sphericalTrace_base_sum hΦ D.geometric π hπ D.baseLevel rfl ξ hξ s t ht B.baseIwasawa,
      sphericalTrace_extension_sum B s t D.phi, minusculeSatake_sum B hn hunr hconj s t, hpoly]
    have key := trace_frameFrobenius_pow h (cmHodge_add hΦ nfun hconj) G f
      (cmHodge_frobenius_pow θ hΦ nfun) s.1 t j
    rw [trace_pow_eq_rootPowerSum
      (V := KottwitzSpace (E →+* ℝ) n (AlgebraicClosure L) (hodgeDegrees h))
      (kottwitzBasis n (AlgebraicClosure L) (hodgeDegrees h))] at key
    rw [← key, kottwitzFramePolynomialOf, kottwitzFrameCharpoly]
  dsimp only
  constructor
  · intro M _ _ hs
    exact trace_identity_of_algClosure htr (algebraMap L M) hs
  · intro ι
    exact trace_identity_of_algClosure htr ι (IsAlgClosed.splits _)

end MinusculeSatake

end Langlands.Shimura.KottwitzLocal
