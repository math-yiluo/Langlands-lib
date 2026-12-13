import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.BaseChange.TwistedCharacter.MatrixHaarChart
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.GeneralLinearConjugationInduction
import Langlands.Covering.KazhdanPatterson.KPLinearLiftUniquenessStatement

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands _root_.Polynomial Filter _root_.Topology

variable {F : Type} [Field F] {r n : ℕ} [NeZero n]

/-- The power fibre above a regular elliptic power is a single scalar orbit. -/
theorem kp_elliptic_pow_eq_iff (hζ : (primitiveRoots n F).Nonempty)
    {x : GeneralLinear r F} (hx : IsRegularElliptic (x ^ n)) (t : GeneralLinear r F) :
    t ^ n = x ^ n ↔ ∃ z : rootsOfUnity n F, GeneralLinear.scalar z.val * x = t := by
  constructor
  · intro ht
    let A := (x ^ n).val
    let E := AdjoinRoot A.charpoly
    have : Fact (Irreducible A.charpoly) := ⟨hx.2⟩
    let e := charpolyRootEvaluation A
    obtain ⟨_, _, hi, hcomm⟩ := regularMatrixCentralizerAlgebra F r A hx.1
    have ht' : Commute t (x ^ n) := ht ▸ (Commute.refl t).pow_right n
    obtain ⟨a, ha⟩ := (hcomm t.val).2 (ht'.map (Units.coeHom _))
    obtain ⟨b, hb⟩ := (hcomm x.val).2 (((Commute.refl x).pow_right n).map (Units.coeHom _))
    have hb0 : b ≠ 0 := by
      have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (by
        have h := hx.2.natDegree_pos
        simpa using h)
      intro h
      rw [h, map_zero] at hb
      exact x.ne_zero hb.symm
    have hab : (a / b) ^ n = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb0)]
      apply hi
      rw [map_pow, map_pow, ha, hb]
      exact congrArg Units.val ht
    obtain ⟨ζ, hζ⟩ := hζ
    have hp := (mem_primitiveRoots (NeZero.pos n)).mp hζ
    obtain ⟨i, -, hi'⟩ := (hp.map_of_injective (algebraMap F E).injective).eq_pow_of_pow_eq_one hab
    let u : Fˣ := (hp.isUnit (NeZero.ne n)).unit ^ i
    have hu : (u : F) = ζ ^ i := by simp [u]
    have hun : u ^ n = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hu, pow_right_comm, hp.pow_eq_one, one_pow, Units.val_one]
    refine ⟨⟨u, mem_rootsOfUnity _ _ |>.mpr hun⟩, Units.ext ?_⟩
    have he : algebraMap F E (u : F) * b = a := by
      rw [hu, map_pow, hi', div_mul_cancel₀ _ hb0]
    have he' := congrArg e he
    rw [map_mul, AlgHom.commutes, show e b = x.val from hb, show e a = t.val from ha] at he'
    exact he'
  · rintro ⟨z, rfl⟩
    rw [Commute.mul_pow (show Commute (GeneralLinear.scalar z.val) x from
      Matrix.GeneralLinearGroup.scalar_commute z.val x), ← map_pow,
      (mem_rootsOfUnity _ _).mp z.property, map_one, one_mul]

private theorem eventually_pow_embeddings {p : F[X]} (hp : Irreducible p) :
    ∀ᶠ c : F in cofinite, Function.Injective (fun σ : AdjoinRoot p →ₐ[F] AlgebraicClosure F =>
      σ ((AdjoinRoot.root p + algebraMap F (AdjoinRoot p) c) ^ n)) := by
  classical
  have : Fact (Irreducible p) := ⟨hp⟩
  have : FiniteDimensional F (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let Ω := AlgebraicClosure F
  let i := algebraMap F Ω
  let a := AdjoinRoot.root p
  have aux : ∀ᶠ c : F in cofinite, ∀ σ τ : AdjoinRoot p →ₐ[F] Ω,
      (σ a + i c) ^ n = (τ a + i c) ^ n → σ = τ := by
    refine eventually_all.mpr fun σ => eventually_all.mpr fun τ => ?_
    by_cases h : σ = τ
    · exact Eventually.of_forall fun _ _ => h
    let q : _root_.Polynomial Ω := (C (σ a) + X) ^ n - (C (τ a) + X) ^ n
    have hq : q ≠ 0 := by
      intro he
      have hv := congrArg (eval (-(τ a))) he
      simp only [q, eval_sub, eval_pow, eval_add, eval_C, eval_X, add_neg_cancel,
        zero_pow (NeZero.ne n), sub_zero, eval_zero] at hv
      exact h (AdjoinRoot.algHom_ext (sub_eq_zero.mp (by
        rw [sub_eq_add_neg]; exact eq_zero_of_pow_eq_zero hv)))
    filter_upwards [i.injective.tendsto_cofinite.eventually (eventually_cofinite_not_isRoot hq)] with c hc
    intro he
    exact (hc (by simp [IsRoot, q, he])).elim
  filter_upwards [aux] with c hc σ τ h
  apply hc
  simpa only [map_pow, map_add, AlgHom.commutes] using h

private theorem eventually_irreducible_pow_shift [CharZero F] (x : GeneralLinear r F)
    (hx : IsRegularElliptic x) :
    ∀ᶠ c : F in cofinite, Irreducible ((x.val + algebraMap F _ c) ^ n).charpoly := by
  classical
  let p := x.val.charpoly
  have : Fact (Irreducible p) := ⟨hx.2⟩
  let E := AdjoinRoot p
  let Ω := AlgebraicClosure F
  let pb := AdjoinRoot.powerBasis hx.2.ne_zero
  have : FiniteDimensional F E := pb.finite
  let e := charpolyRootEvaluation x.val
  have hi := (regularMatrixCentralizerAlgebra F r x.val hx.1).2.2.1
  filter_upwards [eventually_pow_embeddings (n := n) hx.2] with c hc
  let y := (AdjoinRoot.root p + algebraMap F E c) ^ n
  let A := (x.val + algebraMap F (Matrix (Fin r) (Fin r) F) c) ^ n
  have hy : e y = A := by
    unfold y E p
    rw [map_pow, map_add, AlgHom.commutes, show e (AdjoinRoot.root x.val.charpoly) = x.val from charpolyRootEvaluation_root _]
  have hint : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have hdvd : minpoly F y ∣ A.charpoly := by
    apply minpoly.dvd
    apply hi
    change e _ = e 0
    rw [← aeval_algHom_apply, hy, Matrix.aeval_self_charpoly, map_zero]
  let s := ((minpoly F y).aroots Ω).toFinset
  let f : (E →ₐ[F] Ω) → s := fun σ => ⟨σ y, Multiset.mem_toFinset.mpr
    (mem_aroots.mpr ⟨minpoly.ne_zero hint, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩)⟩
  have hf : Function.Injective f := fun _ _ h => hc (congrArg Subtype.val h)
  have hcard : Nat.card (E →ₐ[F] Ω) = r := by
    rw [AlgHom.natCard_of_powerBasis pb (Algebra.IsSeparable.isSeparable _ _)
      (IsAlgClosed.splits _)]
    change x.val.charpoly.natDegree = r
    simp
  have hdeg : A.charpoly.natDegree ≤ (minpoly F y).natDegree := by
    calc
      _ = r := by simp
      _ = Nat.card (E →ₐ[F] Ω) := hcard.symm
      _ ≤ Nat.card s := Nat.card_le_card_of_injective f hf
      _ = s.card := by simp
      _ ≤ ((minpoly F y).aroots Ω).card := Multiset.toFinset_card_le _
      _ ≤ _ := card_roots_map_le_natDegree _
  have he := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) A.charpoly_monic hdvd hdeg
  exact he.symm ▸ minpoly.irreducible hint

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

/-- Every open neighbourhood of a regular elliptic element contains an element
whose `n`-th power is regular elliptic. -/
theorem exists_kp_elliptic_pow_mem {x : GeneralLinear r F} (hx : IsRegularElliptic x)
    {U : Set (GeneralLinear r F)} (hU : IsOpen U) (h : x ∈ U) :
    ∃ y ∈ U, IsRegularElliptic (y ^ n) := by
  have := LocalFieldTopology.t2Space F
  have := LocalField.nhdsNE_zero_neBot F
  have ho := (isOpenEmbedding_generalLinearVal F F r).isOpenMap _ hU
  let M := Matrix (Fin r) (Fin r) F
  have hc : Continuous (fun c : F => x.val + algebraMap F M c) := by
    apply continuous_const.add
    change Continuous (fun c : F => algebraMap F M c)
    simp only [Algebra.algebraMap_eq_smul_one]
    exact continuous_id.smul continuous_const
  have he : ∀ᶠ c : F in 𝓝[≠] (0 : F), x.val + algebraMap F M c ∈ Units.val '' U :=
    (hc.continuousWithinAt).eventually (ho.eventually_mem (by simpa using
      (show x.val ∈ Units.val '' U from ⟨x, h, rfl⟩)))
  obtain ⟨c, ⟨y, hy, hy'⟩, hir⟩ := (he.and ((eventually_irreducible_pow_shift (n := n) x hx).filter_mono
    (nhdsNE_le_cofinite 0))).exists
  have hir' : Irreducible (y ^ n).val.charpoly := by rw [Units.val_pow_eq_pow_val, hy']; exact hir
  exact ⟨y, hy, hir'.separable, hir'⟩

open NormalizedTwoCocycle.Extension (projection)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem kp_elliptic_finsum (hζ : (primitiveRoots n F).Nonempty) (hr : 0 < r)
    {x : GeneralLinear r F} (hx : IsRegularElliptic (x ^ n)) (f : GeneralLinear r F → ℂ)
    (hf : ∀ z : rootsOfUnity n F, f (GeneralLinear.scalar z.val * x) = f x) :
    ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n), f t = (n : ℂ) * f x := by
  classical
  let := Fintype.ofFinite (rootsOfUnity n F)
  let e : rootsOfUnity n F ↪ GeneralLinear r F :=
    ⟨fun z => GeneralLinear.scalar z.val * x, fun a b h =>
      Subtype.ext ((GeneralLinear.scalarEmbedding hr).injective (mul_right_cancel h))⟩
  have he (t : GeneralLinear r F) : t ^ n = x ^ n ↔ t ∈ Finset.univ.map e := by
    rw [kp_elliptic_pow_eq_iff hζ hx]
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rfl
  obtain ⟨ζ, hp⟩ := hζ
  have hcard := ((mem_primitiveRoots (NeZero.pos n)).mp hp).card_rootsOfUnity
  rw [finsum_cond_eq_sum_of_cond_iff f (fun {t} _ => he t), Finset.sum_map]
  change ∑ z : rootsOfUnity n F, f (GeneralLinear.scalar z.val * x) = _
  simp only [hf, Finset.sum_const, Finset.card_univ,
    Fintype.card_eq_nat_card, hcard, nsmul_eq_mul]

section Character

variable {hn : (n : F) ≠ 0} {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
  {π : Representation ℂ (GeneralLinear r F) W} {ω : Fˣ →* ℂˣ}

omit [CharZero F] in
/-- The elliptic simplification of (3.2) given star invariance on scalar translates. -/
theorem IsKPCharacterLift.elliptic_of_star (h : IsKPCharacterLift hn K H c D ε πt π)
    (hζ : (primitiveRoots n F).Nonempty) (hr : 0 < r)
    (hω : HasScalarCharacter π GeneralLinear.scalar ω) (htr : ∀ z : rootsOfUnity n F, ω z = 1)
    {x : GeneralLinear r F} (hx : IsRegularElliptic (x ^ n))
    (hs : ∀ z : rootsOfUnity n F,
      kpTwistedStarMap hn K H c (GeneralLinear.scalar z.val * x) = kpTwistedStarMap hn K H c x) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ {ht : IsAdmissible πt} {hp : IsAdmissible π} {a b : ℂ},
      HasCharacterValue πt ht (kpTwistedStarMap hn K H c x) a → HasCharacterValue π hp x b →
      (kpWeylDiscriminantFactor (x ^ n) : ℂ) * a =
        ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ) * ((n : ℂ) * (kpWeylDiscriminantFactor x * b)) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro ht hp a b ha hb
  obtain ⟨_, _, _, _, _, hl⟩ := h
  obtain ⟨a', b', ha', hb', he⟩ := hl x hx.1
  have hratio (t : GeneralLinear r F) (ht : kpTwistedStarMap hn K H c t = kpTwistedStarMap hn K H c x) :
      kpTwistedStarLiftRatio hn K H c x t = 1 := by
    rw [kpTwistedStarLiftRatio, ht, mul_inv_cancel]
    rfl
  rw [ha.unique ha', he, kp_elliptic_finsum hζ hr hx _]
  · rw [hratio x rfl, map_one, Units.val_one, mul_one, (hb' x rfl).unique hb]
  · intro z
    have hz := hasCharacterValue_mul_left_of_scalar hb (hω z.val)
    rw [htr z, Units.val_one, one_mul] at hz
    have hpow := (kp_elliptic_pow_eq_iff hζ hx _).2 ⟨z, rfl⟩
    rw [hratio _ (hs z), hratio x rfl, (hb' _ hpow).unique hz, (hb' _ rfl).unique hb]
    simp only [kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]

end Character

theorem kpCharacterLiftConstant_pos (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n] (c : ℤ) :
    0 < kpCharacterLiftConstant F r n c := by
  have hd : 0 < kpCenterDegree r n c := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast NeZero.ne n)
  unfold kpCharacterLiftConstant kpLocalDegreeFactor
  have hav (m : ℕ) (hm : 0 < m) := (LocalField.residueNormalizedAbsoluteValue F).pos
    (show (m : F) ≠ 0 by exact_mod_cast hm.ne')
  exact mul_pos (mul_pos (by exact_mod_cast hd) (Real.rpow_pos_of_pos (hav _ hd) _))
    (Real.rpow_pos_of_pos (hav n (NeZero.pos n)) _)

end Langlands.KazhdanPatterson
