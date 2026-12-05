import Langlands.Representation.NormalizedIntertwining.Normalized

/-!
# Scaling and composing rational presentations of intertwining families

Regular functions for evaluations at uniformizer vectors, for MW's normalizing factors and
for pullbacks along permutations of the parameter coordinates; rational presentations
scaled by regular functions and composed along permutations. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel Plancherel.UnramifiedOperatorFamily Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-! ### Evaluation of regular functions -/

section Regular

variable {ι : Type} [Fintype ι]

variable (T) in
/-- Evaluation at the parameter `t` as an algebra homomorphism on regular functions. -/
def regularEvalHom (t : ι → ℂ) : RegularFunction T ι →ₐ[ℂ] ℂ :=
  letI := T.topology
  (Pi.evalAlgHom ℂ (fun _ => ℂ) (parameterPoint T t)).comp
    (unramifiedRegularFunctions (parameterNorms T ι)).val

theorem regularEvalHom_apply (t : ι → ℂ) (b : RegularFunction T ι) :
    regularEvalHom T t b = regularEval T b t := rfl

theorem regularEval_mul (a b : RegularFunction T ι) (t : ι → ℂ) :
    regularEval T (a * b) t = regularEval T a t * regularEval T b t := rfl

theorem regularEval_one (t : ι → ℂ) : regularEval T (1 : RegularFunction T ι) t = 1 := rfl

theorem regularEval_algebraMap (c : ℂ) (t : ι → ℂ) :
    regularEval T (algebraMap ℂ (RegularFunction T ι) c) t = c := rfl

theorem regularEval_prod {κ : Type*} (S : Finset κ) (f : κ → RegularFunction T ι)
    (t : ι → ℂ) :
    regularEval T (∏ k ∈ S, f k) t = ∏ k ∈ S, regularEval T (f k) t := by
  simp only [← regularEvalHom_apply, map_prod]

theorem regularEval_aeval (P : ℂ[X]) (a : RegularFunction T ι) (t : ι → ℂ) :
    regularEval T (aeval a P) t = P.eval (regularEval T a t) := by
  rw [← regularEvalHom_apply, ← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval,
    regularEvalHom_apply]

variable (T) in
/-- The regular function `χ ↦ χ(g)`. -/
def evalRegular (g : ι → F.Carrierˣ) : RegularFunction T ι :=
  letI := T.topology
  unramifiedEvaluationRegular (parameterNorms T ι) g

theorem regularEval_evalRegular (g : ι → F.Carrierˣ) (t : ι → ℂ) :
    regularEval T (evalRegular T g) t =
      ∏ i, ((T.unramifiedCharacter
        (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos
          (t i)) (g i) : ℂˣ) : ℂ) := by
  change ((∏ i, T.unramifiedCharacter _ (g i) : ℂˣ) : ℂ) = _
  rw [Units.coe_prod]

omit [Fintype ι] in
theorem evalRegular_mul (g h : ι → F.Carrierˣ) :
    evalRegular T (g * h) = evalRegular T g * evalRegular T h := by
  let := T.topology
  exact unramifiedEvaluationRegular_mul (parameterNorms T ι) g h

theorem regularEval_evalRegular_zpow (g : ι → F.Carrierˣ) (m : ℤ) (t : ι → ℂ) :
    regularEval T (evalRegular T (g ^ m)) t = regularEval T (evalRegular T g) t ^ m := by
  rw [regularEval_evalRegular, regularEval_evalRegular, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.pow_apply, map_zpow, Units.val_zpow_eq_zpow_val]

theorem spectralParameter_val (t : ℂ) :
    ((LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos t :
      ℂˣ) : ℂ) = RankinSelberg.spectralPoint T.residueCardinality t := by
  rw [LocalFactor.spectralParameter_eq_cpow, RankinSelberg.spectralPoint]
  norm_cast

theorem residueCardinality_complex_ne_zero : (T.residueCardinality : ℂ) ≠ 0 := by
  exact_mod_cast (lt_trans Nat.zero_lt_one T.residueCardinality_gt_one).ne'

theorem spectralPoint_add (a b : ℂ) :
    RankinSelberg.spectralPoint T.residueCardinality (a + b) =
      RankinSelberg.spectralPoint T.residueCardinality a *
        RankinSelberg.spectralPoint T.residueCardinality b := by
  simp only [RankinSelberg.spectralPoint, neg_add]
  exact Complex.cpow_add _ _ residueCardinality_complex_ne_zero

variable [DecidableEq ι]

theorem regularEval_evalRegular_mulSingle (k : ι) (x : F.Carrierˣ) (t : ι → ℂ) :
    regularEval T (evalRegular T (Pi.mulSingle k x)) t =
      ((T.unramifiedCharacter
        (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos
          (t k)) x : ℂˣ) : ℂ) := by
  rw [regularEval_evalRegular, Finset.prod_eq_single k]
  · rw [Pi.mulSingle_eq_same]
  · intro i _ hik
    rw [Pi.mulSingle_eq_of_ne hik, map_one, Units.val_one]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem regularEval_uniformizer (k : ι) (t : ι → ℂ) :
    regularEval T (evalRegular T (Pi.mulSingle k T.uniformizerUnit)) t =
      RankinSelberg.spectralPoint T.residueCardinality (t k) := by
  rw [regularEval_evalRegular_mulSingle, PadicField.TopologicalData.unramifiedCharacter_uniformizer,
    spectralParameter_val]

theorem regularEval_uniformizer_inv (k : ι) (t : ι → ℂ) :
    regularEval T (evalRegular T (Pi.mulSingle k T.uniformizerUnit⁻¹)) t =
      RankinSelberg.spectralPoint T.residueCardinality (-t k) := by
  rw [regularEval_evalRegular_mulSingle, map_inv,
    PadicField.TopologicalData.unramifiedCharacter_uniformizer, Units.val_inv_eq_inv_val,
    spectralParameter_val, RankinSelberg.spectralPoint, RankinSelberg.spectralPoint,
    Complex.cpow_neg, inv_inv, neg_neg]

variable (T) in
/-- The element `x ∈ (F^×)^ι` with `x_i = ϖ`, `x_j = ϖ⁻¹` and all other entries `1`. -/
def pairUniformizer (i j : ι) : ι → F.Carrierˣ :=
  Pi.mulSingle i T.uniformizerUnit * Pi.mulSingle j T.uniformizerUnit⁻¹

theorem regularEval_pairUniformizer (i j : ι) (t : ι → ℂ) :
    regularEval T (evalRegular T (pairUniformizer T i j)) t =
      RankinSelberg.spectralPoint T.residueCardinality (t i - t j) := by
  rw [pairUniformizer, evalRegular_mul, regularEval_mul, regularEval_uniformizer,
    regularEval_uniformizer_inv, sub_eq_add_neg, spectralPoint_add]

end Regular

/-! ### The normalizing factors as regular functions -/

section NormalizingRegular

variable {m : ℕ}

variable (T) in
/-- `normalizingNumerator` as a regular function. -/
def normalizingNumeratorRegular (σ : Equiv.Perm (Fin m)) (L : Fin m → Fin m → ℂ[X]) :
    RegularFunction T (Fin m) :=
  ∏ ij ∈ permutationInversions m σ,
    aeval (algebraMap ℂ (RegularFunction T (Fin m))
        (RankinSelberg.spectralPoint T.residueCardinality 1) *
      evalRegular T (pairUniformizer T ij.1 ij.2)) (L ij.1 ij.2)

variable (T) in
/-- `normalizingDenominator` as a regular function. -/
def normalizingDenominatorRegular (σ : Equiv.Perm (Fin m)) (L : Fin m → Fin m → ℂ[X])
    (e : Fin m → Fin m → ℂˣ × ℤ) : RegularFunction T (Fin m) :=
  ∏ ij ∈ permutationInversions m σ,
    aeval (evalRegular T (pairUniformizer T ij.1 ij.2)) (L ij.1 ij.2) *
      (algebraMap ℂ (RegularFunction T (Fin m)) ((e ij.1 ij.2).1 : ℂ) *
        evalRegular T (pairUniformizer T ij.1 ij.2 ^ (e ij.1 ij.2).2))

theorem regularEval_normalizingNumeratorRegular (σ : Equiv.Perm (Fin m))
    (L : Fin m → Fin m → ℂ[X]) (t : Fin m → ℂ) :
    regularEval T (normalizingNumeratorRegular T σ L) t = normalizingNumerator T σ L t := by
  rw [normalizingNumeratorRegular, regularEval_prod, normalizingNumerator]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [regularEval_aeval, regularEval_mul, regularEval_algebraMap, regularEval_pairUniformizer,
    ← spectralPoint_add, add_sub_assoc]

theorem regularEval_normalizingDenominatorRegular (σ : Equiv.Perm (Fin m))
    (L : Fin m → Fin m → ℂ[X]) (e : Fin m → Fin m → ℂˣ × ℤ) (t : Fin m → ℂ) :
    regularEval T (normalizingDenominatorRegular T σ L e) t =
      normalizingDenominator T σ L e t := by
  rw [normalizingDenominatorRegular, regularEval_prod, normalizingDenominator]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [regularEval_mul, regularEval_aeval, regularEval_mul, regularEval_algebraMap,
    regularEval_evalRegular_zpow, regularEval_pairUniformizer, RankinSelberg.epsilonMonomial]

end NormalizingRegular

/-! ### Reindexing parameter characters along a permutation -/

section Reindex

variable {m : ℕ}

variable (T) in
/-- Precomposition with `σ` on `(F^×)^m`: `x ↦ (x_{σ j})_j`. -/
def precompPerm (σ : Equiv.Perm (Fin m)) :
    letI := T.topology
    (Fin m → F.Carrierˣ) →ₜ* (Fin m → F.Carrierˣ) :=
  letI := T.topology
  { toFun := fun x j => x (σ j)
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    continuous_toFun := continuous_pi fun j => continuous_apply (σ j) }

variable (T) in
/-- The parameter character `x ↦ χ((x_{σ j})_j)`. -/
def reindexCharacter (σ : Equiv.Perm (Fin m)) (χ : ParameterCharacter T (Fin m)) :
    ParameterCharacter T (Fin m) :=
  letI := T.topology
  ⟨χ.val.comp (precompPerm T σ), by
    intro x hx
    rw [mem_commonNormKernel] at hx
    exact χ.property ((mem_commonNormKernel _ _).2 fun i => hx (σ i))⟩

theorem reindexCharacter_parameterPoint (σ : Equiv.Perm (Fin m)) (t : Fin m → ℂ) :
    reindexCharacter T σ (parameterPoint T t) = parameterPoint T (fun i => t (σ⁻¹ i)) := by
  let := T.topology
  refine Subtype.ext (ContinuousMonoidHom.ext fun x => ?_)
  change ∏ i, T.unramifiedCharacter
      (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos (t i))
      (x (σ i)) =
    ∏ i, T.unramifiedCharacter
      (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos
        (t (σ⁻¹ i))) (x i)
  refine Eq.trans ?_ (Equiv.prod_comp σ _)
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

variable (T) in
/-- The algebra map `f ↦ f ∘ reindexCharacter σ` on functions of parameter characters. -/
def reindexAlgHom (σ : Equiv.Perm (Fin m)) :
    (ParameterCharacter T (Fin m) → ℂ) →ₐ[ℂ] (ParameterCharacter T (Fin m) → ℂ) where
  toFun f := f ∘ reindexCharacter T σ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem reindexAlgHom_mem (σ : Equiv.Perm (Fin m)) (b : RegularFunction T (Fin m)) :
    letI := T.topology
    reindexAlgHom T σ b.val ∈ unramifiedRegularFunctions (parameterNorms T (Fin m)) := by
  let := T.topology
  have h : reindexAlgHom T σ b.val ∈
      (unramifiedRegularFunctions (parameterNorms T (Fin m))).map (reindexAlgHom T σ) :=
    Subalgebra.mem_map.2 ⟨b.val, b.property, rfl⟩
  change _ ∈ (Algebra.adjoin ℂ (Set.range (unramifiedEvaluation (parameterNorms T (Fin m))))).map
    (reindexAlgHom T σ) at h
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact Algebra.subset_adjoin ⟨precompPerm T σ g, rfl⟩

variable (T) in
/-- The regular function `χ ↦ b(reindexCharacter σ χ)`. -/
def pullbackRegular (σ : Equiv.Perm (Fin m)) (b : RegularFunction T (Fin m)) :
    RegularFunction T (Fin m) :=
  ⟨reindexAlgHom T σ b.val, reindexAlgHom_mem σ b⟩

theorem pullbackRegular_val (σ : Equiv.Perm (Fin m)) (b : RegularFunction T (Fin m))
    (χ : ParameterCharacter T (Fin m)) :
    (pullbackRegular T σ b).val χ = b.val (reindexCharacter T σ χ) := rfl

theorem regularEval_pullbackRegular (σ : Equiv.Perm (Fin m)) (b : RegularFunction T (Fin m))
    (t : Fin m → ℂ) :
    regularEval T (pullbackRegular T σ b) t = regularEval T b (fun i => t (σ⁻¹ i)) := by
  change b.val (reindexCharacter T σ (parameterPoint T t)) = _
  rw [reindexCharacter_parameterPoint]
  rfl

theorem regularEval_mul_pullbackRegular (σ : Equiv.Perm (Fin m))
    (a b : RegularFunction T (Fin m)) (t : Fin m → ℂ) :
    regularEval T (a * pullbackRegular T σ b) t =
      regularEval T a t * regularEval T b (fun i => t (σ⁻¹ i)) := by
  rw [regularEval_mul, regularEval_pullbackRegular]

end Reindex

/-! ### Polynomial families -/

section PolynomialFamilies

open UnramifiedOperatorFamily

theorem isPolynomialOn_sum {G : Type*} [Group G] [TopologicalSpace G] {I : Type*}
    {ν : I → (G →* NNReal ˣ)} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {U : Set (unramifiedCharacters ν)} {n : ℕ} {f : Fin n → U → V}
    (hf : ∀ i, IsPolynomialOn U (f i)) : IsPolynomialOn U (fun χ => ∑ i, f i χ) := by
  induction n with
  | zero => simpa using isPolynomialOn_const (U := U) (0 : V)
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact (hf 0).add (ih fun i => hf i.succ)

variable {m : ℕ} {V W Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

/-- The composite of a polynomial family with a polynomial family reindexed along `σ` is
polynomial. -/
theorem isPolynomialOperatorOn_reindex_comp (σ : Equiv.Perm (Fin m))
    {A : ParameterCharacter T (Fin m) → V →ₗ[ℂ] W}
    {C : ParameterCharacter T (Fin m) → W →ₗ[ℂ] Z}
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T (Fin m))))
        (fun χ => A χ.val))
    (hC : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T (Fin m))))
        (fun χ => C χ.val)) :
    letI := T.topology
    IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T (Fin m))))
      (fun χ => (C (reindexCharacter T σ χ.val)).comp (A χ.val)) := by
  let := T.topology
  intro v
  obtain ⟨n, b, w, hw⟩ := hA v
  have key : ∀ x : W, IsPolynomialOn
      (Set.univ : Set (unramifiedCharacters (parameterNorms T (Fin m))))
      (fun χ => C (reindexCharacter T σ χ.val) x) := by
    intro x
    obtain ⟨k, c, z, hz⟩ := hC x
    exact ⟨k, fun i => pullbackRegular T σ (c i), z,
      fun χ => hz ⟨reindexCharacter T σ χ.val, Set.mem_univ _⟩⟩
  have hfun : (fun χ : (Set.univ : Set (unramifiedCharacters (parameterNorms T (Fin m)))) =>
      ((C (reindexCharacter T σ χ.val)).comp (A χ.val)) v) =
      fun χ => ∑ i, (b i).val χ.val • C (reindexCharacter T σ χ.val) (w i) := by
    funext χ
    rw [LinearMap.comp_apply, show A χ.val v = _ from hw χ, map_sum]
    simp only [map_smul]
  rw [hfun]
  exact isPolynomialOn_sum fun i => (key (w i)).regular_smul (b i)

/-- Scalars pull out of a composite of intertwining maps. -/
theorem intertwiningMap_smul_comp_smul {G V W U : Type*} [Monoid G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {τ : Representation ℂ G U}
    (a b : ℂ) (f : σ.IntertwiningMap τ) (g : ρ.IntertwiningMap σ) :
    (a • f).comp (b • g) = (a * b) • f.comp g := by
  refine DFunLike.ext _ _ fun v => ?_
  change a • f (b • g v) = (a * b) • f (g v)
  rw [map_smul, smul_smul]

end PolynomialFamilies

/-! ### Scaling and composing presentations -/

namespace RationalFamily

variable {N : ℕ} {B : BlockShape N}

section Scale

variable {ι : Type} [Fintype ι] {B' : BlockShape N} {π : Blocks.{uF, uV} T B}
  {π' : Blocks.{uF, uV} T B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- The presentation `(b · den, a · num)` obtained by scaling a presentation by regular
functions `a`, `b`, where `b · den` does not vanish identically. -/
def scale (P₀ : RationalFamily π π' θ θ') (a b : RegularFunction T ι)
    (hb : ∃ t, regularEval T b t * P₀.denAt t ≠ 0) : RationalFamily π π' θ θ' where
  den := b * P₀.den
  den_ne_zero := hb
  chartNumerator χ := a.val χ • P₀.chartNumerator χ
  chartNumerator_polynomial := by
    let := T.topology
    exact P₀.chartNumerator_polynomial.regular_smul a
  num t := regularEval T a t • P₀.num t
  chart t f := by
    rw [Representation.IntertwiningMap.smul_apply, map_smul, P₀.chart]
    rfl

theorem scale_denAt (P₀ : RationalFamily π π' θ θ') (a b : RegularFunction T ι)
    (hb : ∃ t, regularEval T b t * P₀.denAt t ≠ 0) (t : ι → ℂ) :
    (P₀.scale a b hb).denAt t = regularEval T b t * P₀.denAt t := rfl

theorem scale_num (P₀ : RationalFamily π π' θ θ') (a b : RegularFunction T ι)
    (hb : ∃ t, regularEval T b t * P₀.denAt t ≠ 0) (t : ι → ℂ) :
    (P₀.scale a b hb).num t = regularEval T a t • P₀.num t := rfl

end Scale

section Compose

variable {π : Blocks.{uF, uV} T B} {σ σ' : Equiv.Perm (Fin B.length)}

/-- The composite of a presentation of a family `I(π, s) → I(σπ, σs)` with a presentation of
a family `I(σπ, s') → I(σ'σπ, σ's')` evaluated at `s' = σs`. -/
def compose (P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ'))
    (h : ∃ t, P₁.denAt t * Q.denAt (permutedParameter σ t) ≠ 0) :
    RationalFamily π (permutedBlocks (σ' * σ) π) id (permutedParameter (σ' * σ)) where
  den := P₁.den * pullbackRegular T σ Q.den
  den_ne_zero := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, ne_of_eq_of_ne (regularEval_mul_pullbackRegular σ P₁.den Q.den t) ht⟩
  chartNumerator χ := (Q.chartNumerator (reindexCharacter T σ χ)).comp (P₁.chartNumerator χ)
  chartNumerator_polynomial :=
    isPolynomialOperatorOn_reindex_comp σ P₁.chartNumerator_polynomial Q.chartNumerator_polynomial
  num t := ((Q.num (permutedParameter σ t)).comp (P₁.num t) :)
  chart t f := by
    have h1 := Q.chart (permutedParameter σ t) (P₁.num t f)
    have h2 := P₁.chart t f
    have h3 := reindexCharacter_parameterPoint (T := T) σ t
    refine h1.trans ?_
    refine (congrArg (Q.chartNumerator _) h2).trans ?_
    exact congrArg (fun χ => Q.chartNumerator χ
      (P₁.chartNumerator (parameterPoint T t) (compactRestriction f))) h3.symm

theorem compose_denAt (P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ'))
    (h : ∃ t, P₁.denAt t * Q.denAt (permutedParameter σ t) ≠ 0) (t : Fin B.length → ℂ) :
    (P₁.compose Q h).denAt t = P₁.denAt t * Q.denAt (permutedParameter σ t) := by
  exact regularEval_mul_pullbackRegular σ P₁.den Q.den t

theorem compose_num (P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ'))
    (h : ∃ t, P₁.denAt t * Q.denAt (permutedParameter σ t) ≠ 0) (t : Fin B.length → ℂ) :
    (P₁.compose Q h).num t = (Q.num (permutedParameter σ t)).comp (P₁.num t) := rfl

set_option maxHeartbeats 1000000 in
/-- The value of the composite presentation is the composite of the two values. -/
theorem compose_value (P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ'))
    (h : ∃ t, P₁.denAt t * Q.denAt (permutedParameter σ t) ≠ 0) (t : Fin B.length → ℂ) :
    (P₁.compose Q h).value t = (Q.value (permutedParameter σ t)).comp (P₁.value t) := by
  have hd := compose_denAt P₁ Q h t
  have hi := (congrArg (fun d : ℂ => d⁻¹) hd).trans (mul_inv_rev _ _)
  have hv := intertwiningMap_smul_comp_smul (Q.denAt (permutedParameter σ t))⁻¹ (P₁.denAt t)⁻¹
    (Q.num (permutedParameter σ t)) (P₁.num t)
  have hden := congrArg (fun d : ℂ => d • (P₁.compose Q h).num t) hi
  exact hden.trans hv.symm

end Compose

end RationalFamily

end Langlands.NormalizedIntertwining
