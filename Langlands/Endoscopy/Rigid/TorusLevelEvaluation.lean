import Langlands.Endoscopy.Rigid.TateNakayama

/-! # Evaluating cocharacters on the finite levels of `u`

Algebra of the evaluation `cocharacterEval λ x = λ(x)`, and the homomorphism
`f ↦ ∏_{b ∈ Γ_{E/F}} (b λ)(f(b))` from `Maps(Γ_{E/F}, Kˣ)` to `S(K)`, with its descent to
`u_{E/F,n}(K)` and to `u(K)` (Kaletha, *Rigid inner forms of real and p-adic groups*, §3.1 and
§4.6; the formula is the one of the author's errata, §3). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Cocharacter

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}

theorem cocharacterEval_def (lam : Ylat F K S) (x : Kˣ) :
    cocharacterEval lam x = (TorusPointsTensorGalois.coefficientEvaluation F K S
      (Additive.ofMul x ⊗ₜ[ULift.{u} ℤ] lam)).toMul := rfl

theorem cocharacterEval_mul (lam : Ylat F K S) (x y : Kˣ) :
    cocharacterEval lam (x * y) = cocharacterEval lam x * cocharacterEval lam y := by
  simp only [cocharacterEval_def, ofMul_mul, TensorProduct.add_tmul, map_add, toMul_add]

theorem cocharacterEval_one (lam : Ylat F K S) : cocharacterEval lam 1 = 1 := by
  simp only [cocharacterEval_def, ofMul_one, TensorProduct.zero_tmul, map_zero, toMul_zero]

theorem cocharacterEval_add (lam mu : Ylat F K S) (x : Kˣ) :
    cocharacterEval (lam + mu) x = cocharacterEval lam x * cocharacterEval mu x := by
  simp only [cocharacterEval_def, TensorProduct.tmul_add, map_add, toMul_add]

theorem cocharacterEval_zero (x : Kˣ) : cocharacterEval (0 : Ylat F K S) x = 1 := by
  simp only [cocharacterEval_def, TensorProduct.tmul_zero, map_zero, toMul_zero]

/-- `x ↦ λ(x)` as a homomorphism `Kˣ → S(K)`. -/
def cocharacterHom (lam : Ylat F K S) : Kˣ →* affinePoints S.toGrp (CommAlgCat.of F K) where
  toFun := cocharacterEval lam
  map_one' := cocharacterEval_one lam
  map_mul' := cocharacterEval_mul lam

/-- `λ ↦ λ(x)` as an additive homomorphism into `Additive S(K)`. -/
def cocharacterEvalAt (x : Kˣ) : Ylat F K S →+ Additive (affinePoints S.toGrp (CommAlgCat.of F K)) where
  toFun lam := Additive.ofMul (cocharacterEval lam x)
  map_zero' := by rw [cocharacterEval_zero]; rfl
  map_add' lam mu := by rw [cocharacterEval_add]; rfl

theorem cocharacterEval_pow (lam : Ylat F K S) (x : Kˣ) (n : ℕ) :
    cocharacterEval lam (x ^ n) = cocharacterEval lam x ^ n :=
  map_pow (cocharacterHom lam) x n

theorem cocharacterEval_zpow (lam : Ylat F K S) (x : Kˣ) (n : ℤ) :
    cocharacterEval lam (x ^ n) = cocharacterEval lam x ^ n :=
  map_zpow (cocharacterHom lam) x n

theorem cocharacterEval_inv (lam : Ylat F K S) (x : Kˣ) :
    cocharacterEval lam x⁻¹ = (cocharacterEval lam x)⁻¹ :=
  map_inv (cocharacterHom lam) x

theorem cocharacterEval_nsmul (lam : Ylat F K S) (x : Kˣ) (n : ℕ) :
    cocharacterEval (n • lam) x = cocharacterEval lam x ^ n := by
  have h := map_nsmul (cocharacterEvalAt (S := S) x) n lam
  exact congrArg Additive.toMul h

theorem cocharacterEval_zsmul (lam : Ylat F K S) (x : Kˣ) (n : ℤ) :
    cocharacterEval (n • lam) x = cocharacterEval lam x ^ n := by
  have h := map_zsmul (cocharacterEvalAt (S := S) x) n lam
  exact congrArg Additive.toMul h

theorem cocharacterEval_neg (lam : Ylat F K S) (x : Kˣ) :
    cocharacterEval (-lam) x = (cocharacterEval lam x)⁻¹ := by
  have h := map_neg (cocharacterEvalAt (S := S) x) lam
  exact congrArg Additive.toMul h

theorem cocharacterEval_sum {J : Type*} (s : Finset J) (lam : J → Ylat F K S) (x : Kˣ) :
    cocharacterEval (∑ i ∈ s, lam i) x = ∏ i ∈ s, cocharacterEval (lam i) x := by
  have h := map_sum (cocharacterEvalAt (S := S) x) lam s
  exact congrArg Additive.toMul h

theorem cocharacterEval_prod {J : Type*} (s : Finset J) (lam : Ylat F K S) (x : J → Kˣ) :
    cocharacterEval lam (∏ i ∈ s, x i) = ∏ i ∈ s, cocharacterEval lam (x i) :=
  map_prod (cocharacterHom lam) x s

theorem cocharacterEval_eq_one_of_pow (lam : Ylat F K S) {x : Kˣ} {n : ℕ} (hx : x ^ n = 1) :
    cocharacterEval (n • lam) x = 1 := by
  rw [cocharacterEval_nsmul, ← cocharacterEval_pow, hx, cocharacterEval_one]

/-- Galois equivariance: `σ(λ(x)) = (σλ)(σx)`. -/
theorem smul_cocharacterEval (σ : K ≃ₐ[F] K) (lam : Ylat F K S) (x : Kˣ) :
    σ • cocharacterEval lam x =
      cocharacterEval (LocalDuality.torusAction F K S σ lam) (Units.map (σ : K →* K) x) := by
  have h := TorusPointsTensorGalois.coefficientEvaluation_galois_tmul F K S σ
    (Additive.ofMul x) lam
  exact (congrArg Additive.toMul h).symm

theorem latticeMap_apply {S' : CommGroupScheme (Spec (CommRingCat.of F))} (f : S ⟶ S')
    (lam : Ylat F K S) :
    latticeMap f lam = lam ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f := rfl

/-- Naturality: `f(λ(x)) = (f ∘ λ)(x)` for a homomorphism `f : S → S'`. -/
theorem affinePointsTarget_cocharacterEval {S' : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : S ⟶ S') (lam : Ylat F K S) (x : Kˣ) :
    affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
        (cocharacterEval lam x) = cocharacterEval (latticeMap f lam) x := by
  rw [cocharacterEval_def, cocharacterEval_def, coefficientEvaluation_tmul,
    coefficientEvaluation_tmul, toMul_ofMul, toMul_ofMul,
    ← GaloisPointComparison.baseChangeCoeffEquiv_map]
  rfl

/-- The map of cocharacter lattices induced by `f : S → S'` is Galois equivariant. -/
theorem latticeMap_torusAction {S' : CommGroupScheme (Spec (CommRingCat.of F))} (f : S ⟶ S')
    (σ : K ≃ₐ[F] K) (lam : Ylat F K S) :
    latticeMap f (LocalDuality.torusAction F K S σ lam) =
      LocalDuality.torusAction F K S' σ (latticeMap f lam) := by
  have hα := galoisBaseMap_over F K σ
  apply Additive.toMul.injective
  change transportCocharacter _ _ hα S.toGrp (CommGroupScheme.groupHom lam) ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom f) =
    transportCocharacter _ _ hα S'.toGrp
      (CommGroupScheme.groupHom lam ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom f))
  exact (transportCocharacter_naturality (algebraBaseMap F K) (galoisBaseMap F K σ) hα
    (CommGroupScheme.groupHom f) (CommGroupScheme.groupHom lam)).symm

end Cocharacter

section LevelEvaluation

variable [IsGalois F K] {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- `λ ∈ X_*(S)` is fixed by the open normal subgroup `Gal(K/E)` of the level `(E/F, n)`. -/
def IsLevelFixed (i : Level F K) (lam : Ylat F K S) : Prop :=
  ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
    LocalDuality.torusAction F K S σ lam = lam

omit [IsGalois F K] in
/-- For `λ` fixed by `Gal(K/E)`, `τ λ` only depends on the image of `τ` in `Γ_{E/F}`. -/
theorem torusAction_out_mk {i : Level F K} {lam : Ylat F K S} (hlam : IsLevelFixed i lam)
    (τ : K ≃ₐ[F] K) :
    LocalDuality.torusAction F K S (Quotient.out (τ : i.Quot)) lam =
      LocalDuality.torusAction F K S τ lam := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (i.subgroup : Subgroup (K ≃ₐ[F] K)) τ
  rw [hn, map_mul, Module.End.mul_apply, hlam n n.property]

/-- Kaletha's evaluation `f ↦ ∏_{b ∈ Γ_{E/F}} (b λ)(f(b))` on `Maps(Γ_{E/F}, Kˣ)`, the
`K`-points of the homomorphism `R_{E/F} 𝔾_m → S` attached to `λ` by adjunction. -/
def levelEval (i : Level F K) (lam : Ylat F K S) :
    LevelMaps i →* affinePoints S.toGrp (CommAlgCat.of F K) where
  toFun f := ∏ b : i.Quot,
    cocharacterEval (LocalDuality.torusAction F K S (Quotient.out b) lam) (f b)
  map_one' := Finset.prod_eq_one fun b _ => cocharacterEval_one _
  map_mul' f g := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ => cocharacterEval_mul _ (f b) (g b)

theorem levelEval_apply (i : Level F K) (lam : Ylat F K S) (f : LevelMaps i) :
    levelEval i lam f = ∏ b : i.Quot,
      cocharacterEval (LocalDuality.torusAction F K S (Quotient.out b) lam) (f b) := rfl

/-- On a constant map `c`, the evaluation is `(∑_b b λ)(c)`. -/
theorem levelEval_const (i : Level F K) (lam : Ylat F K S) (c : Kˣ) :
    levelEval i lam (fun _ => c : LevelMaps i) =
      cocharacterEval (∑ b : i.Quot, LocalDuality.torusAction F K S (Quotient.out b) lam) c := by
  change ∏ b : i.Quot, cocharacterEval (LocalDuality.torusAction F K S (Quotient.out b) lam) c = _
  rw [cocharacterEval_sum]

theorem levelEval_const_eq_one {i : Level F K} {lam : Ylat F K S}
    (hsum : ∑ b : i.Quot, LocalDuality.torusAction F K S (Quotient.out b) lam = 0) (c : Kˣ) :
    levelEval i lam (fun _ => c : LevelMaps i) = 1 := by
  rw [levelEval_const, hsum, cocharacterEval_zero]

/-- On the map supported at the identity with value `x`, the evaluation is `λ(x)`. -/
theorem levelEval_single {i : Level F K} {lam : Ylat F K S} (hlam : IsLevelFixed i lam)
    (x : Kˣ) [DecidablePred fun τ : i.Quot => τ = 1] :
    levelEval i lam (fun τ => if τ = 1 then x else 1 : LevelMaps i) = cocharacterEval lam x := by
  change ∏ b : i.Quot, cocharacterEval (LocalDuality.torusAction F K S (Quotient.out b) lam)
    (if b = 1 then x else 1) = _
  rw [Finset.prod_eq_single (1 : i.Quot)]
  · rw [ite_eq_left_of_eq_true _ _ (eq_self _)]
    change cocharacterEval (LocalDuality.torusAction F K S
      (Quotient.out ((1 : K ≃ₐ[F] K) : i.Quot)) lam) x = _
    rw [torusAction_out_mk hlam, map_one, Module.End.one_apply]
  · intro b _ hb
    rw [ite_eq_right_of_eq_false _ _ (eq_false hb), cocharacterEval_one]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [IsGalois F K] in
theorem torusAction_out_smul {i : Level F K} {lam : Ylat F K S} (hlam : IsLevelFixed i lam)
    (σ : K ≃ₐ[F] K) (b : i.Quot) :
    LocalDuality.torusAction F K S (Quotient.out (σ • b)) lam =
      LocalDuality.torusAction F K S σ (LocalDuality.torusAction F K S (Quotient.out b) lam) := by
  induction b using QuotientGroup.induction_on with
  | H τ =>
    rw [MulAction.Quotient.smul_mk, torusAction_out_mk hlam, torusAction_out_mk hlam, smul_eq_mul,
      map_mul, Module.End.mul_apply]

omit [IsGalois F K] in
theorem smul_prod_affinePoints {J : Type*} (σ : K ≃ₐ[F] K) (s : Finset J)
    (x : J → affinePoints S.toGrp (CommAlgCat.of F K)) :
    σ • (∏ j ∈ s, x j) = ∏ j ∈ s, σ • x j := Finset.smul_prod'

/-- The factor `(b λ)(f(b))` of the evaluation. -/
def levelEvalTerm (i : Level F K) (lam : Ylat F K S) (f : LevelMaps i) (b : i.Quot) :
    affinePoints S.toGrp (CommAlgCat.of F K) :=
  cocharacterEval (LocalDuality.torusAction F K S (Quotient.out b) lam) (f b)

theorem levelEval_eq_prod (i : Level F K) (lam : Ylat F K S) (f : LevelMaps i) :
    levelEval i lam f = ∏ b : i.Quot, levelEvalTerm i lam f b := rfl

omit [IsGalois F K] in
theorem smul_levelEvalTerm {i : Level F K} {lam : Ylat F K S} (hlam : IsLevelFixed i lam)
    (σ : K ≃ₐ[F] K) (f : LevelMaps i) (b : i.Quot) :
    σ • levelEvalTerm i lam f b = levelEvalTerm i lam (σ • f) (MulAction.toPerm σ b) := by
  rw [levelEvalTerm, levelEvalTerm, smul_cocharacterEval, MulAction.toPerm_apply,
    LevelMaps.smul_apply, inv_smul_smul, torusAction_out_smul hlam]

/-- Galois equivariance of the evaluation for `λ` fixed by `Gal(K/E)`. -/
theorem smul_levelEval {i : Level F K} {lam : Ylat F K S} (hlam : IsLevelFixed i lam)
    (σ : K ≃ₐ[F] K) (f : LevelMaps i) :
    σ • levelEval i lam f = levelEval i lam (σ • f) := by
  rw [levelEval_eq_prod, levelEval_eq_prod,
    smul_prod_affinePoints σ Finset.univ (levelEvalTerm i lam f)]
  exact Fintype.prod_equiv (MulAction.toPerm σ) _ _ (smul_levelEvalTerm hlam σ f)

omit [IsGalois F K] in
theorem torusAction_out_quotMap {i j : Level F K} (h : i ≤ j) {lam : Ylat F K S}
    (hlam : IsLevelFixed i lam) (b : j.Quot) :
    LocalDuality.torusAction F K S (Quotient.out (quotMap h b)) lam =
      LocalDuality.torusAction F K S (Quotient.out b) lam := by
  induction b using QuotientGroup.induction_on with
  | H τ =>
    change LocalDuality.torusAction F K S (Quotient.out ((τ : K ≃ₐ[F] K) : i.Quot)) lam =
      LocalDuality.torusAction F K S (Quotient.out ((τ : K ≃ₐ[F] K) : j.Quot)) lam
    rw [torusAction_out_mk hlam, torusAction_out_mk (fun σ hσ => hlam σ (h.1 hσ))]

/-- Compatibility with Kaletha's transition maps (3.2): for `(E/F, n) ≤ (E'/F, m)` and `λ`
fixed by `Gal(K/E)`, evaluating `p f` against `λ` is evaluating `f` against `(m/n) λ`. -/
theorem levelEval_transitionMaps {i j : Level F K} (h : i ≤ j) {lam : Ylat F K S}
    (hlam : IsLevelFixed i lam) (f : LevelMaps j) :
    levelEval i lam (transitionMaps h f) =
      levelEval j (((j.order : ℕ) / (i.order : ℕ)) • lam) f := by
  classical
  rw [levelEval_apply, levelEval_apply]
  simp only [transitionMaps_apply, cocharacterEval_prod, cocharacterEval_pow,
    ← cocharacterEval_nsmul]
  rw [← Finset.prod_fiberwise Finset.univ (quotMap h)]
  refine Finset.prod_congr rfl fun a _ => ?_
  refine Finset.prod_congr (by ext b; simp [mem_fibre]) fun b hb => ?_
  rw [Finset.mem_filter] at hb
  rw [← hb.2, torusAction_out_quotMap h hlam,
    map_nsmul (LocalDuality.torusAction F K S (Quotient.out b)) _ lam]

/-- Naturality of the evaluation in the torus. -/
theorem affinePointsTarget_levelEval {S' : CommGroupScheme (Spec (CommRingCat.of F))}
    (g : S ⟶ S') (i : Level F K) (lam : Ylat F K S) (f : LevelMaps i) :
    affinePointsTarget S.toGrp (CommGroupScheme.groupHom g) (CommAlgCat.of F K)
        (levelEval i lam f) = levelEval i (latticeMap g lam) f := by
  rw [levelEval_apply, levelEval_apply, map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [affinePointsTarget_cocharacterEval, latticeMap_torusAction]

/-- `∑_{b ∈ Γ_{E/F}} b λ = 0`: the norm condition under which the evaluation kills constants. -/
def IsLevelNormZero (i : Level F K) (lam : Ylat F K S) : Prop :=
  ∑ b : i.Quot, LocalDuality.torusAction F K S (Quotient.out b) lam = 0

/-- The evaluation restricted to `R_{E/F}[n](K)`. -/
def levelEvalR (i : Level F K) (lam : Ylat F K S) :
    levelR i →* affinePoints S.toGrp (CommAlgCat.of F K) :=
  (levelEval i lam).comp (levelR i).subtype

/-- For `∑_b b λ = 0` the evaluation kills the diagonal `μ_n`, so it descends to
`u_{E/F,n}(K)`. -/
def levelEvalU (i : Level F K) (lam : Ylat F K S) (hsum : IsLevelNormZero i lam) :
    LevelU i →* affinePoints S.toGrp (CommAlgCat.of F K) :=
  QuotientGroup.lift _ (levelEvalR i lam) (by
    intro f hf
    obtain ⟨c, -, hc⟩ := Subgroup.mem_subgroupOf.mp hf
    apply MonoidHom.mem_ker.mpr
    change levelEval i lam f.val = 1
    have hf' : f.val = (fun _ => c : LevelMaps i) := funext hc
    rw [hf']
    exact levelEval_const_eq_one hsum c)

theorem levelEvalU_mk (i : Level F K) (lam : Ylat F K S) (hsum : IsLevelNormZero i lam)
    (f : levelR i) :
    levelEvalU i lam hsum (QuotientGroup.mk f) = levelEval i lam f.val := rfl

open Classical in
/-- On `δ_e(x)` the descended evaluation is `λ(x)`. -/
theorem levelEvalU_levelDelta {i : Level F K} {lam : Ylat F K S} (hlam : IsLevelFixed i lam)
    (hsum : IsLevelNormZero i lam) (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1) :
    levelEvalU i lam hsum (levelDelta i x hx) = cocharacterEval lam x :=
  levelEval_single hlam x

theorem smul_levelEvalU {i : Level F K} {lam : Ylat F K S} (hlam : IsLevelFixed i lam)
    (hsum : IsLevelNormZero i lam) (σ : K ≃ₐ[F] K) (x : LevelU i) :
    σ • levelEvalU i lam hsum x = levelEvalU i lam hsum (σ • x) := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    rw [levelEvalU_mk, smul_levelEval hlam]
    change levelEval i lam (σ • f.val) = levelEvalU i lam hsum (QuotientGroup.mk (levelRAction i σ f))
    rw [levelEvalU_mk]
    rfl

theorem levelEvalU_transitionU {i j : Level F K} (h : i ≤ j) {lam : Ylat F K S}
    (hlam : IsLevelFixed i lam) (hsum : IsLevelNormZero i lam)
    (hsum' : IsLevelNormZero j (((j.order : ℕ) / (i.order : ℕ)) • lam)) (x : LevelU j) :
    levelEvalU i lam hsum (transitionU h x) =
      levelEvalU j (((j.order : ℕ) / (i.order : ℕ)) • lam) hsum' x := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    change levelEvalU i lam hsum (QuotientGroup.mk (transitionR h f)) = _
    rw [levelEvalU_mk, levelEvalU_mk]
    exact levelEval_transitionMaps h hlam f.val

/-- The homomorphism `u(K) → S(K)` through the level `(E/F, n)`. -/
def levelHom (i : Level F K) (lam : Ylat F K S) (hsum : IsLevelNormZero i lam) :
    U F K →* affinePoints S.toGrp (CommAlgCat.of F K) :=
  (levelEvalU i lam hsum).comp (levelProj i)

theorem levelHom_apply (i : Level F K) (lam : Ylat F K S) (hsum : IsLevelNormZero i lam)
    (x : U F K) : levelHom i lam hsum x = levelEvalU i lam hsum (levelProj i x) := rfl

theorem smul_levelHom {i : Level F K} {lam : Ylat F K S} (hlam : IsLevelFixed i lam)
    (hsum : IsLevelNormZero i lam) (σ : K ≃ₐ[F] K) (x : U F K) :
    σ • levelHom i lam hsum x = levelHom i lam hsum (σ • x) := by
  rw [levelHom_apply, levelHom_apply, smul_levelEvalU hlam]
  rfl

/-- The homomorphisms through comparable levels agree. -/
theorem levelHom_transition {i j : Level F K} (h : i ≤ j) {lam : Ylat F K S}
    (hlam : IsLevelFixed i lam) (hsum : IsLevelNormZero i lam)
    (hsum' : IsLevelNormZero j (((j.order : ℕ) / (i.order : ℕ)) • lam)) :
    levelHom j (((j.order : ℕ) / (i.order : ℕ)) • lam) hsum' = levelHom i lam hsum := by
  refine MonoidHom.ext fun x => ?_
  rw [levelHom_apply, levelHom_apply, ← levelEvalU_transitionU h hlam hsum hsum']
  exact congrArg (levelEvalU i lam hsum) (x.property i j h)

/-- The homomorphism through a level corresponds to `ȳ` at that level, given `q(λ) = n ȳ`. -/
theorem correspondsAt_levelHom {Sbar : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S ⟶ Sbar) (i : Level F K) {ybar : Ylat F K Sbar}
    (hy : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      LocalDuality.torusAction F K Sbar σ ybar = ybar)
    (hysum : ∑ τ : i.Quot, LocalDuality.torusAction F K Sbar (Quotient.out τ) ybar = 0)
    {lam : Ylat F K S} (hlam : IsLevelFixed i lam) (hsum : IsLevelNormZero i lam)
    (hq : latticeMap q lam = (i.order : ℤ) • ybar) :
    CorrespondsAt q i ybar (levelHom i lam hsum) :=
  ⟨hy, hysum, levelEvalU i lam hsum, lam, rfl, hq,
    fun x hx => levelEvalU_levelDelta hlam hsum x hx⟩

end LevelEvaluation

end Langlands.Endoscopy.Rigid
