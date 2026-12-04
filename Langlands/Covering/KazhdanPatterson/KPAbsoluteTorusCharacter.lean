import Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates
import Langlands.Covering.KazhdanPatterson.KPTorusInductionRank
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesHomProof
import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.BaseChange.GeneralLinearActualModulus

/-! # The absolute torus character of a genuine principal series -/

noncomputable section

open scoped NNReal

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation InversionRoot)
open GeneralLinear.Iwasawa (torus)
open GeneralLinear.PositiveSpherical (ExponentCharacter permuteExponent inversionModulus weylAction
  residueUnit)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Values of normalized induction from a character of a subgroup of the Levi -/

section Generic

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  (T : ClosedSemidirect.Triple G) (Ω : Subgroup T.M) (ω : Ω →* ℂˣ)

/-- Covariance of normalized induction with trivial character on `U`, evaluated in the induced
torus representation: `f(u m x)(l) = δ^{1/2}(m) f(x)(l m)`. -/
theorem inducedTorusValue_mul :
    let τ := (Induction.smoothInductionFunctor Ω).obj (Rep.of (characterRepresentation ω))
    let χ := trivialRadicalCharacter T
    ∀ (f : χ.normalizedInductionFunctor.obj τ) (u : T.U) (l m : T.M) (x : G),
      (f.val.val ((u : G) * m * x)).val.val l =
        (T.halfModulus m : ℂ) * (f.val.val x).val.val (l * m) := by
  intro τ χ f u l m x
  have h := χ.normalizedInductionFunctor_covariant τ f u m x
  have h' := congrArg (fun z : τ => z.val.val l) h
  change (f.val.val ((u : G) * m * x)).val.val l =
    (1 * (T.halfModulus m : ℂ)) * (f.val.val x).val.val (l * m) at h'
  rwa [one_mul] at h'

omit [LocallyCompactSpace G] in
/-- Functions induced from `ω` are covariant for `ω` under left translation by `Ω`. -/
theorem inducedTorusValue_covariant :
    let τ := (Induction.smoothInductionFunctor Ω).obj (Rep.of (characterRepresentation ω))
    ∀ (φ : τ) (a : Ω) (l : T.M), φ.val.val ((a : T.M) * l) = (ω a : ℂ) * φ.val.val l := by
  intro τ φ a l
  exact φ.val.property a l

/-- The scalar values of a function in the normalized induction are invariant under right
translation by one open subgroup. -/
theorem inducedScalar_exists_openSubgroup :
    let τ := (Induction.smoothInductionFunctor Ω).obj (Rep.of (characterRepresentation ω))
    let χ := trivialRadicalCharacter T
    ∀ f : χ.normalizedInductionFunctor.obj τ, ∃ K : OpenSubgroup G, ∀ (k : K) (x : G),
      (f.val.val (x * (k : G))).val.val 1 = (f.val.val x).val.val 1 := by
  intro τ χ f
  obtain ⟨K, hK⟩ := χ.normalizedInductionFunctor_exists_openSubgroup τ f
  exact ⟨K, fun k x => congrArg (fun z : τ => z.val.val 1) (hK k x)⟩

/-- The half modulus has absolute value the square root of the modulus. -/
theorem nnnorm_halfModulus (l : T.M) :
    ‖(T.halfModulus l : ℂ)‖₊ = NNReal.sqrt (T.modulus l : ℝ≥0) := by
  apply NNReal.eq
  rw [coe_nnnorm, ClosedSemidirect.Triple.halfModulus_apply, Complex.norm_real,
    Real.norm_of_nonneg (NNReal.coe_nonneg _)]

/-- Absolute values of scalar values under left translation by `U` and by `Ω`. -/
theorem nnnorm_inducedScalar_mul :
    let τ := (Induction.smoothInductionFunctor Ω).obj (Rep.of (characterRepresentation ω))
    let χ := trivialRadicalCharacter T
    ∀ (f : χ.normalizedInductionFunctor.obj τ) (u : T.U) (a : Ω) (y : G),
      ‖(f.val.val ((u : G) * ((a : T.M) : G) * y)).val.val 1‖₊ =
        NNReal.sqrt (T.modulus a : ℝ≥0) * ‖(ω a : ℂ)‖₊ * ‖(f.val.val y).val.val 1‖₊ := by
  intro τ χ f u a y
  have h1 := inducedTorusValue_mul T Ω ω f u 1 a y
  have h2 := inducedTorusValue_covariant T Ω ω (f.val.val y) a 1
  rw [one_mul] at h1
  rw [mul_one] at h2
  rw [h1, h2, nnnorm_mul, nnnorm_mul, nnnorm_halfModulus, mul_assoc]

/-- Scalar values are invariant under left translation by `U`. -/
theorem inducedScalar_unipotent_mul :
    let τ := (Induction.smoothInductionFunctor Ω).obj (Rep.of (characterRepresentation ω))
    let χ := trivialRadicalCharacter T
    ∀ (f : χ.normalizedInductionFunctor.obj τ) (u : T.U) (y : G),
      (f.val.val ((u : G) * y)).val.val 1 = (f.val.val y).val.val 1 := by
  intro τ χ f u y
  have h1 := inducedTorusValue_mul T Ω ω f u 1 1 y
  rw [map_one, Units.val_one, one_mul, mul_one, OneMemClass.coe_one, mul_one] at h1
  exact h1

end Generic

/-! ### Powers in the covered diagonal torus -/

section Center

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- Two elements of the covered diagonal torus have commuting projections. -/
theorem projection_commute_of_mem_leviPreimage {x y : σ.Extension}
    (hx : x ∈ leviPreimage (BlockShape.singletons r) σ)
    (hy : y ∈ leviPreimage (BlockShape.singletons r) σ) :
    Commute (projection σ x) (projection σ y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  rw [← ha, ← hb]
  exact (singletons_levi_commute a b).map _

/-- The `n`-th power of an element of the covered diagonal torus is central in it. -/
theorem pow_mem_center_leviPreimage (x : leviPreimage (BlockShape.singletons r) σ) :
    x ^ n ∈ Subgroup.center (leviPreimage (BlockShape.singletons r) σ) := by
  have hk : ∀ z ∈ (projection σ).ker, z ^ n = 1 :=
    σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  rw [Subgroup.mem_center_iff]
  intro z
  have hconj : (z.val * x.val * z.val⁻¹) ^ n = x.val ^ n := by
    apply pow_eq_of_map_eq_of_central_kernel n (projection σ) σ.ker_projection_le_center hk
    rw [map_mul, map_mul, map_inv,
      (projection_commute_of_mem_leviPreimage σ z.property x.property).eq, mul_inv_cancel_right]
  rw [conj_pow, mul_inv_eq_iff_eq_mul] at hconj
  apply Subtype.ext
  change z.val * x.val ^ n = x.val ^ n * z.val
  exact hconj

/-- An element of the covered torus over the identity is central in the covered torus. -/
theorem mem_center_of_mem_ker (c : leviPreimage (BlockShape.singletons r) σ)
    (hc : c.val ∈ (projection σ).ker) :
    c ∈ Subgroup.center (leviPreimage (BlockShape.singletons r) σ) := by
  rw [Subgroup.mem_center_iff]
  intro z
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp (σ.ker_projection_le_center hc) z.val

/-- The `n`-th power map of the covered torus is multiplicative up to the projection kernel. -/
theorem pow_mul_pow_inv_mul_pow_mem_ker (x y : leviPreimage (BlockShape.singletons r) σ) :
    ((x ^ n * y ^ n)⁻¹ * (x * y) ^ n : leviPreimage (BlockShape.singletons r) σ).val ∈
      (projection σ).ker := by
  rw [MonoidHom.mem_ker]
  change projection σ ((x.val ^ n * y.val ^ n)⁻¹ * (x.val * y.val) ^ n) = 1
  rw [map_mul, map_inv, map_mul, map_pow, map_pow, map_pow, map_mul,
    (projection_commute_of_mem_leviPreimage σ x.property y.property).mul_pow, inv_mul_cancel]

end Center

/-! ### Root products of the diagonal torus -/

section RootProducts

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ}

/-- The root product of the full upper unipotent group splits into the root product of
`U ∩ w B w⁻¹` and the product over the roots of `U ∩ w U⁻ w⁻¹`. -/
theorem upperRootProduct_one_eq_mul (w : Equiv.Perm (Fin r)) (t : Fin r → Fˣ) :
    GeneralLinear.upperRootProduct F 1 t = GeneralLinear.upperRootProduct F w t *
      ∏ c : InversionRoot w, (LocalFieldData.ofInstances F).normalizedAbsUnits (t c.val.1) /
        (LocalFieldData.ofInstances F).normalizedAbsUnits (t c.val.2) := by
  classical
  let N := (LocalFieldData.ofInstances F).normalizedAbsUnits
  let f : Fin r × Fin r → ℝ≥0ˣ := fun ab => N (t ab.1) / N (t ab.2)
  let S := Finset.univ.filter fun ab : Fin r × Fin r => ab.1 < ab.2
  let p : Fin r × Fin r → Prop := fun ab => w⁻¹ ab.1 < w⁻¹ ab.2
  have e1 : GeneralLinear.upperRootProduct F 1 t = ∏ ab ∈ S, f ab := by
    rw [GeneralLinear.upperRootProduct_one]
    exact (Finset.prod_subtype S (fun x => by simp [S]) f).symm
  have e2 : GeneralLinear.upperRootProduct F w t = ∏ ab ∈ S.filter p, f ab :=
    (Finset.prod_subtype (S.filter p) (fun x => by simp [S, p]) f).symm
  have e3 : (∏ c : InversionRoot w, N (t c.val.1) / N (t c.val.2)) =
      ∏ ab ∈ S.filter (fun ab => ¬p ab), f ab := by
    refine (Finset.prod_subtype (S.filter (fun ab => ¬p ab)) (fun x => ?_) f).symm
    simp only [S, p, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    change _ ↔ x.1 < x.2 ∧ w⁻¹ x.2 < w⁻¹ x.1
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, lt_of_le_of_ne h2 fun h => ?_⟩
      exact (ne_of_lt h1) ((w⁻¹).injective h).symm
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.le⟩
  rw [e1, e2, e3, Finset.prod_filter_mul_prod_filter_not]

variable {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

include hπ in
/-- The normalized absolute value of an integral power of an element of order one. -/
theorem normalizedAbsUnits_zpow (e : ℤ) :
    (LocalFieldData.ofInstances F).normalizedAbsUnits (π ^ e) = (residueUnit F ^ e)⁻¹ := by
  have h := GeneralLinear.PositiveSpherical.residueAbsoluteNNReal_zpow_inv hπ e
  apply Units.ext
  apply NNReal.eq
  rw [LocalFieldData.normalizedAbsUnits_coe, BaseChange.GeneralLinearActual.normalizedAbs_ofInstances,
    Units.val_inv_eq_inv_val, ← h, inv_inv]
  rfl

include hπ in
/-- On the diagonal matrix of `π ^ λ`, the product over the roots of `U ∩ w U⁻ w⁻¹` is the
inversion modulus. -/
theorem prod_inversionRoot_normalizedAbsUnits {m : ℕ} (w : Equiv.Perm (Fin (m + 1)))
    (lam : Fin (m + 1) → ℤ) :
    (∏ c : InversionRoot w, (LocalFieldData.ofInstances F).normalizedAbsUnits (π ^ lam c.val.1) /
        (LocalFieldData.ofInstances F).normalizedAbsUnits (π ^ lam c.val.2)) =
      inversionModulus F w (Multiplicative.ofAdd lam) := by
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [normalizedAbsUnits_zpow hπ, normalizedAbsUnits_zpow hπ, inv_div_inv, div_eq_mul_inv,
    ← zpow_sub]
  rfl

end RootProducts

/-! ### The absolute character -/

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

variable (σ D) in
/-- The Haar modulus of the lifted upper unipotent group under conjugation by the covered
diagonal torus. -/
def kpTorusModulus : leviPreimage (BlockShape.singletons (m + 1)) σ →* ℝ≥0ˣ := by
  letI := D.topology
  letI := D.isTopologicalGroup
  letI : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  letI := D.locallyCompactSpace
  exact (kpParabolicTriple σ D hn (BlockShape.singletons (m + 1))).modulus

/-- Over the diagonal matrix of `t`, the modulus is the root product `∏_{a < b} |t a| / |t b|`. -/
theorem kpTorusModulus_eq (l : leviPreimage (BlockShape.singletons (m + 1)) σ)
    (t : Fin (m + 1) → Fˣ)
    (ht : ((projection σ l.val : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      Matrix.diagonal fun i => (t i : F)) :
    (kpTorusModulus σ D hn l : ℝ≥0) = GeneralLinear.upperRootProduct F 1 t := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : NonarchimedeanGroup (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact (kpBorelCoverDatum σ D hn).closedRestrictCharacter_eq_upperRootProduct l t ht

/-- The modulus is trivial over the identity. -/
theorem kpTorusModulus_of_mem_ker (c : leviPreimage (BlockShape.singletons (m + 1)) σ)
    (hc : c.val ∈ (projection σ).ker) : kpTorusModulus σ D hn c = 1 := by
  apply Units.ext
  rw [kpTorusModulus_eq hn c (fun _ => 1)]
  · simp [GeneralLinear.upperRootProduct]
  · rw [MonoidHom.mem_ker.mp hc]
    simp

variable (σ D) in
/-- The positive half modulus `δ^{1/2}` on the covered diagonal torus. -/
def kpTorusHalfModulus : leviPreimage (BlockShape.singletons (m + 1)) σ →* ℝ≥0ˣ where
  toFun l := Units.mk0 (NNReal.sqrt (kpTorusModulus σ D hn l : ℝ≥0))
    (NNReal.sqrt_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))).ne'
  map_one' := by
    apply Units.ext
    simp
  map_mul' l l' := by
    apply Units.ext
    simp only [Units.val_mk0, map_mul, Units.val_mul, NNReal.sqrt_mul]

theorem kpTorusHalfModulus_val (l : leviPreimage (BlockShape.singletons (m + 1)) σ) :
    (kpTorusHalfModulus σ D hn l : ℝ≥0) = NNReal.sqrt (kpTorusModulus σ D hn l : ℝ≥0) :=
  rfl

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hn in
theorem ne_zero_of_cast_ne_zero : n ≠ 0 := by
  rintro rfl
  exact hn Nat.cast_zero

/-- The `n`-th power of an element of the covered torus, in the inducing subgroup. -/
def torusPow (l : leviPreimage (BlockShape.singletons (m + 1)) σ) : P.subgroup :=
  ⟨l ^ n, P.maximal.center_le (pow_mem_center_leviPreimage σ l)⟩

include hn in
/-- The inducing character has absolute value one over the identity. -/
theorem nnnorm_character_of_mem_ker (c : P.subgroup)
    (hc : (c : leviPreimage (BlockShape.singletons (m + 1)) σ).val ∈ (projection σ).ker) :
    ‖(P.character c : ℂ)‖₊ = 1 := by
  have hk := σ.ker_projection_pow n (fun a => Subtype.ext a.property) _ hc
  have hpow : c ^ n = 1 := Subtype.ext (Subtype.ext hk)
  have hω : (P.character c : ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hpow, map_one, Units.val_one]
  exact NNReal.eq (by
    simpa using Complex.norm_eq_one_of_pow_eq_one hω (ne_zero_of_cast_ne_zero hn))

include hn in
/-- The absolute value of the inducing character on `n`-th powers, followed by the `n`-th
root: a positive character of the covered torus extending `|ω|`. -/
def powerAbs : leviPreimage (BlockShape.singletons (m + 1)) σ →* ℝ≥0ˣ where
  toFun l := Units.mk0 (‖(P.character (P.torusPow l) : ℂ)‖₊ ^ ((n : ℝ)⁻¹))
    (NNReal.rpow_pos (nnnorm_pos.mpr (Units.ne_zero _))).ne'
  map_one' := by
    apply Units.ext
    have h1 : P.torusPow 1 = 1 := Subtype.ext (one_pow n)
    simp only [Units.val_mk0, h1, map_one, Units.val_one, nnnorm_one, NNReal.one_rpow]
  map_mul' l l' := by
    let c : leviPreimage (BlockShape.singletons (m + 1)) σ := (l ^ n * l' ^ n)⁻¹ * (l * l') ^ n
    have hck := pow_mul_pow_inv_mul_pow_mem_ker σ l l'
    let c' : P.subgroup := ⟨c, P.maximal.center_le (mem_center_of_mem_ker σ c hck)⟩
    have hc : P.torusPow (l * l') = P.torusPow l * P.torusPow l' * c' := by
      apply Subtype.ext
      change (l * l') ^ n = l ^ n * l' ^ n * ((l ^ n * l' ^ n)⁻¹ * (l * l') ^ n)
      group
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul]
    rw [hc, map_mul, map_mul, Units.val_mul, Units.val_mul, nnnorm_mul, nnnorm_mul,
      P.nnnorm_character_of_mem_ker hn c' hck, mul_one, NNReal.mul_rpow]

theorem powerAbs_val (l : leviPreimage (BlockShape.singletons (m + 1)) σ) :
    (P.powerAbs hn l : ℝ≥0) = ‖(P.character (P.torusPow l) : ℂ)‖₊ ^ ((n : ℝ)⁻¹) :=
  rfl

/-- On the inducing subgroup, `powerAbs` is the absolute value of the inducing character. -/
theorem powerAbs_of_mem (a : P.subgroup) :
    (P.powerAbs hn a : ℝ≥0) = ‖(P.character a : ℂ)‖₊ := by
  have h : P.torusPow a = a ^ n := Subtype.ext rfl
  rw [powerAbs_val, h, map_pow, Units.val_pow_eq_pow_val, nnnorm_pow,
    NNReal.pow_rpow_inv_natCast _ (ne_zero_of_cast_ne_zero hn)]

/-- The absolute torus character `|δ^{1/2}| · |ω(·^n)|^{1/n}` of the principal series. -/
def absCharacter : leviPreimage (BlockShape.singletons (m + 1)) σ →* ℝ≥0ˣ :=
  kpTorusHalfModulus σ D hn * P.powerAbs hn

theorem absCharacter_apply (l : leviPreimage (BlockShape.singletons (m + 1)) σ) :
    P.absCharacter hn l = kpTorusHalfModulus σ D hn l * P.powerAbs hn l :=
  rfl

/-- On the inducing subgroup, the absolute character is `δ^{1/2} |ω|`. -/
theorem absCharacter_of_mem (a : P.subgroup) :
    (P.absCharacter hn a : ℝ≥0) =
      NNReal.sqrt (kpTorusModulus σ D hn a : ℝ≥0) * ‖(P.character a : ℂ)‖₊ := by
  rw [absCharacter_apply, Units.val_mul, kpTorusHalfModulus_val, powerAbs_of_mem]

/-- The absolute character is trivial over the identity. -/
theorem absCharacter_of_mem_ker (c : leviPreimage (BlockShape.singletons (m + 1)) σ)
    (hc : c.val ∈ (projection σ).ker) : P.absCharacter hn c = 1 := by
  have hk := σ.ker_projection_pow n (fun a => Subtype.ext a.property) _ hc
  have h1 : P.torusPow c = 1 := Subtype.ext (Subtype.ext hk)
  apply Units.ext
  rw [absCharacter_apply, Units.val_mul, kpTorusHalfModulus_val,
    kpTorusModulus_of_mem_ker hn c hc, powerAbs_val, h1]
  simp

/-- The absolute character depends only on the projection. -/
theorem absCharacter_eq_of_projection_eq {l l' : leviPreimage (BlockShape.singletons (m + 1)) σ}
    (h : projection σ l.val = projection σ l'.val) : P.absCharacter hn l = P.absCharacter hn l' := by
  have hk : (l⁻¹ * l').val ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker]
    change projection σ (l.val⁻¹ * l'.val) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hl : l' = l * (l⁻¹ * l') := by group
  rw [hl, map_mul, P.absCharacter_of_mem_ker hn _ hk, mul_one]

end KPPrincipalSeriesCharacter

/-! ### Exponents -/

variable (σ) in
/-- A lift of `π ^ λ` to the covered diagonal torus. -/
def torusLift (π : Fˣ) (lam : Fin (m + 1) → ℤ) : leviPreimage (BlockShape.singletons (m + 1)) σ :=
  ⟨(projection_surjective σ (torus π lam)).choose, by
    refine ⟨BlockShape.singletonLevi F (fun i => π ^ lam i), ?_⟩
    rw [(projection_surjective σ (torus π lam)).choose_spec]
    apply Units.ext
    rw [BlockShape.leviEmbedding_singletonLevi_val]
    rfl⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_torusLift (π : Fˣ) (lam : Fin (m + 1) → ℤ) :
    projection σ (torusLift σ π lam).val = torus π lam :=
  (projection_surjective σ (torus π lam)).choose_spec

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- The exponent character `λ ↦ |δ^{1/2} ω|(π ^ λ)` of the principal series. -/
def exponentCharacter (π : Fˣ) : ExponentCharacter m where
  toFun lam := P.absCharacter hn (torusLift σ π (Multiplicative.toAdd lam))
  map_one' := by
    apply P.absCharacter_of_mem_ker hn
    rw [MonoidHom.mem_ker, projection_torusLift]
    exact GeneralLinear.PositiveSpherical.torus_zero
  map_mul' a b := by
    rw [← map_mul]
    apply P.absCharacter_eq_of_projection_eq hn
    rw [projection_torusLift, Subgroup.coe_mul, (projection σ).map_mul, projection_torusLift,
      projection_torusLift, toAdd_mul]
    exact GeneralLinear.PositiveSpherical.torus_add _ _

/-- The absolute character at a lift of `π ^ λ` is the exponent character at `λ`. -/
theorem absCharacter_eq_exponentCharacter {π : Fˣ} {lam : Fin (m + 1) → ℤ}
    {l : leviPreimage (BlockShape.singletons (m + 1)) σ} (hl : projection σ l.val = torus π lam) :
    P.absCharacter hn l = P.exponentCharacter hn π (Multiplicative.ofAdd lam) := by
  apply P.absCharacter_eq_of_projection_eq hn
  rw [hl]
  exact (projection_torusLift π lam).symm

/-- The `n`-th power absolute value of a Weyl pullback is that of the original character at the
conjugated element. -/
theorem powerAbs_weylTwist {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F w)
    (l : leviPreimage (BlockShape.singletons (m + 1)) σ) :
    (P.weylTwist hg).powerAbs hn l = P.powerAbs hn (torusPermutationConj σ hg l) := by
  have key : ∀ (x y : leviPreimage (BlockShape.singletons (m + 1)) σ) (hx : x ∈ P.subgroup)
      (hy : y ∈ P.subgroup), x = y →
        ‖(P.character ⟨x, hx⟩ : ℂ)‖₊ = ‖(P.character ⟨y, hy⟩ : ℂ)‖₊ := by
    rintro x y hx hy rfl
    rfl
  apply Units.ext
  rw [powerAbs_val, powerAbs_val]
  exact congrArg (· ^ ((n : ℝ)⁻¹)) (key _ _ _ _ (map_pow (torusPermutationConj σ hg) l n))

/-- The exponent character of a Weyl pullback is the Weyl action on the exponent character:
`χ_{w⁻¹ P}(λ) = χ_P(λ ∘ w) ∏_{(i, j)} q ^ (λ j - λ i)`, the product over the roots of
`U ∩ w U⁻ w⁻¹`. -/
theorem exponentCharacter_weylTwist {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F w) :
    (P.weylTwist hg).exponentCharacter hn π = weylAction F w (P.exponentCharacter hn π) := by
  refine MonoidHom.ext fun lam => ?_
  let lam' := Multiplicative.toAdd lam
  let l := torusLift σ π lam'
  let l' := torusPermutationConj σ hg l
  let t : Fin (m + 1) → Fˣ := fun i => π ^ lam' i
  have hl : projection σ l.val = torus π lam' := projection_torusLift π lam'
  have hl' : projection σ l'.val = torus π (fun i => lam' (w i)) := by
    change projection σ (g⁻¹ * l.val * g) = _
    rw [map_mul, map_mul, map_inv, hg, hl]
    exact GeneralLinear.PositiveSpherical.permutation_inv_conj_torus w lam'
  have ht : ((projection σ l.val : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      Matrix.diagonal fun i => (t i : F) := by
    rw [hl]
    rfl
  have ht' : ((projection σ l'.val : GeneralLinear (m + 1) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) = Matrix.diagonal fun i => ((t ∘ w) i : F) := by
    rw [hl']
    rfl
  -- The half moduli at `l` and `l'`.
  have hsplit := upperRootProduct_one_eq_mul (F := F) w t
  have hbal := GeneralLinear.upperRootProduct_one_mul_comp F w t
  have hIM := prod_inversionRoot_normalizedAbsUnits hπ w lam'
  set IM := inversionModulus F w (Multiplicative.ofAdd lam') with hIMdef
  set R1 := GeneralLinear.upperRootProduct F 1 t
  set R1w := GeneralLinear.upperRootProduct F 1 (t ∘ w)
  set Rw := GeneralLinear.upperRootProduct F w t
  have hsplit' : R1 = Rw * IM := by rw [hsplit, hIM]
  have h2 : IM * R1w = Rw := by
    have h1 : Rw * (IM * R1w) = Rw * Rw := by
      rw [← mul_assoc, ← hsplit', hbal, sq]
    exact mul_left_cancel h1
  have hR : R1 = R1w * IM ^ 2 := by
    rw [sq, ← mul_assoc, mul_comm R1w IM, h2, hsplit']
  have hhalf : (kpTorusHalfModulus σ D hn l : ℝ≥0) =
      (kpTorusHalfModulus σ D hn l' : ℝ≥0) * (IM : ℝ≥0) := by
    rw [kpTorusHalfModulus_val, kpTorusHalfModulus_val, kpTorusModulus_eq hn l t ht,
      kpTorusModulus_eq hn l' (t ∘ w) ht']
    change NNReal.sqrt (R1 : ℝ≥0) = NNReal.sqrt (R1w : ℝ≥0) * (IM : ℝ≥0)
    rw [hR, Units.val_mul, Units.val_pow_eq_pow_val, NNReal.sqrt_mul, NNReal.sqrt_sq]
  -- The two absolute characters.
  have hQ : (P.weylTwist hg).absCharacter hn l =
      kpTorusHalfModulus σ D hn l * P.powerAbs hn l' := by
    rw [absCharacter_apply, powerAbs_weylTwist]
  have hP : P.absCharacter hn l' = kpTorusHalfModulus σ D hn l' * P.powerAbs hn l' :=
    P.absCharacter_apply hn l'
  have hPe : P.absCharacter hn l' =
      P.exponentCharacter hn π (permuteExponent w lam) :=
    P.absCharacter_eq_exponentCharacter hn hl'
  change (P.weylTwist hg).absCharacter hn l = P.exponentCharacter hn π (permuteExponent w lam) * IM
  rw [hQ, ← hPe, hP]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hhalf]
  ring

end KPPrincipalSeriesCharacter

/-! ### Scalar values -/

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- Left translation by the lifted unipotent radical and the inducing subgroup multiplies the
absolute value of a scalar value by the absolute character. -/
theorem nnnorm_scalarValue_mul (f : letI := D.topology; (P.principalSeries hn).obj)
    {u : σ.Extension} (hu : u ∈ kpWhittakerSubgroup σ D hn) (a : P.subgroup) (y : σ.Extension) :
    ‖P.scalarValue hn f
        (u * ((a : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * y)‖₊ =
      (P.absCharacter hn a : ℝ≥0) * ‖P.scalarValue hn f y‖₊ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  rw [absCharacter_of_mem]
  exact nnnorm_inducedScalar_mul (kpParabolicTriple σ D hn (BlockShape.singletons (m + 1)))
    P.subgroup P.character f ⟨u, hu⟩ a y

/-- Left translation by the lifted unipotent radical preserves scalar values. -/
theorem scalarValue_unipotent_mul (f : letI := D.topology; (P.principalSeries hn).obj)
    {u : σ.Extension} (hu : u ∈ kpWhittakerSubgroup σ D hn) (y : σ.Extension) :
    P.scalarValue hn f (u * y) = P.scalarValue hn f y := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact inducedScalar_unipotent_mul (kpParabolicTriple σ D hn (BlockShape.singletons (m + 1)))
    P.subgroup P.character f ⟨u, hu⟩ y

/-- Scalar values are invariant under right translation by an open subgroup. -/
theorem scalarValue_exists_openSubgroup (f : letI := D.topology; (P.principalSeries hn).obj) :
    letI := D.topology
    ∃ K : OpenSubgroup σ.Extension, ∀ (k : K) (x : σ.Extension),
      P.scalarValue hn f (x * k) = P.scalarValue hn f x := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact inducedScalar_exists_openSubgroup (kpParabolicTriple σ D hn (BlockShape.singletons (m + 1)))
    P.subgroup P.character f

/-- Scalar values are continuous. -/
theorem continuous_scalarValue (f : letI := D.topology; (P.principalSeries hn).obj) :
    letI := D.topology
    Continuous (P.scalarValue hn f) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨K, hK⟩ := P.scalarValue_exists_openSubgroup hn f
  rw [continuous_iff_continuousAt]
  intro x
  have hopen : IsOpen ((fun y => x⁻¹ * y) ⁻¹' (K : Set σ.Extension)) :=
    K.isOpen.preimage (continuous_const.mul continuous_id)
  have hmem : x ∈ (fun y => x⁻¹ * y) ⁻¹' (K : Set σ.Extension) := by
    change x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact one_mem K
  refine ContinuousAt.congr (f := fun _ => P.scalarValue hn f x) continuousAt_const ?_
  filter_upwards [hopen.mem_nhds hmem] with y hy
  have hy' : y = x * (x⁻¹ * y) := by group
  rw [hy']
  exact (hK ⟨_, hy⟩ x).symm

end KPPrincipalSeriesCharacter

end Local

end Langlands.KazhdanPatterson
