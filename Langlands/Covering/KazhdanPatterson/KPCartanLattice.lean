import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiencyStatement
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviScalarNorms
import Langlands.Covering.KazhdanPatterson.TorusPreimageHeisenberg
import Langlands.Group.GL.CartanProof
import Langlands.Group.GL.PrincipalLevelDominance
import Langlands.Representation.Exponents.StrictCartanCoefficientBoundProof
import Mathlib.GroupTheory.NoncommPiCoprod

/-! # The diagonal Cartan lattice and finite residual set on the cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant scalar)
open GeneralLinear.Iwasawa (diagonalUnits torus IsUniformizingElement integralRange)
open NormalizedTwoCocycle.Extension (projection projection_surjective projection_sectionMap sectionMap)
open ProductLeviChamber (fund twoBlock twoBlock_blockLabel)
open scoped BigOperators WithZero commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

section Linear

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "T" => LocalFieldData.ofInstances F

private theorem ofInstancesUniformizer_isUniformizing :
    IsUniformizingElement (ValuativeRel.valuation F) (T).uniformizerUnit := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have hπ : e (ValuativeRel.valuation F ((T).uniformizerUnit : F)) = WithZero.exp (-1) :=
    (T).discreteValuation_uniformizer
  refine ⟨?_, fun y hy => ?_⟩
  · rw [← e.strictMono.lt_iff_lt, hπ, map_one, WithZero.exp_lt_one_iff]
    norm_num
  · have hy0 : e (ValuativeRel.valuation F y) ≠ 0 := by simpa using hy
    refine ⟨-WithZero.log (e (ValuativeRel.valuation F y)), EquivLike.injective e ?_⟩
    have hz : e (ValuativeRel.valuation F ((T).uniformizerUnit : F) ^
          (-WithZero.log (e (ValuativeRel.valuation F y)))) =
        e (ValuativeRel.valuation F ((T).uniformizerUnit : F)) ^
          (-WithZero.log (e (ValuativeRel.valuation F y))) :=
      map_zpow₀ e _ _
    rw [hz, hπ, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one, neg_neg,
      WithZero.exp_log hy0]

private def torusHom (r : ℕ) (ϖ : Fˣ) : Multiplicative (Fin r → ℤ) →* GeneralLinear r F where
  toFun lam := torus ϖ lam.toAdd
  map_one' := by
    change diagonalUnits (fun _ : Fin r => ϖ ^ (0 : ℤ)) = 1
    rw [show (fun _ : Fin r => ϖ ^ (0 : ℤ)) = 1 from funext fun _ => zpow_zero ϖ, map_one]
  map_mul' d e := by
    change diagonalUnits (fun i => ϖ ^ (d.toAdd i + e.toAdd i)) =
      diagonalUnits (fun i => ϖ ^ d.toAdd i) * diagonalUnits (fun i => ϖ ^ e.toAdd i)
    rw [← map_mul]
    congr 1
    funext j
    exact zpow_add _ _ _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem blockScalar_kpMaximalJacquetShape (r : ℕ) (i : Fin (r - 1)) (ϖ : Fˣ) :
    (kpMaximalJacquetShape r i).blockScalar F
        (fun j => if j.val < 1 then ϖ else 1) = torus ϖ (fund r (i.val + 1)) := by
  have hi : 0 < i.val + 1 := Nat.succ_pos _
  have hir : i.val + 1 < r := by have := i.isLt; omega
  let B := kpMaximalJacquetShape r i
  have hB : B = twoBlock r (i.val + 1) hi hir := rfl
  change B.blockScalar F (fun j => if j.val < 1 then ϖ else 1) = _
  apply Units.ext
  rw [B.coe_blockScalar, GeneralLinear.Iwasawa.torus_val]
  congr 1
  funext j
  have h := twoBlock_blockLabel r (i.val + 1) hi hir j
  change ((twoBlock r (i.val + 1) hi hir).coordinateBlock j).val = _ at h
  change (((if (B.coordinateBlock j).val < 1 then ϖ else 1 : Fˣ)) : F) =
    ((ϖ ^ fund r (i.val + 1) j : Fˣ) : F)
  rw [hB, h]
  by_cases hj : j.val < i.val + 1 <;> simp [fund, hj]

end Linear

section Lattice

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

private def rawCartanRay (i : Fin (r - 1)) : σ.Extension :=
  let B := kpMaximalJacquetShape r i
  sectionMap σ (B.leviEmbedding F (kpPrefixUniformizerBlocks (F := F) B 1))

private theorem projection_rawCartanRay (i : Fin (r - 1)) :
    projection σ (rawCartanRay σ i) = torus (ϖ) (fund r (i.val + 1)) :=
  blockScalar_kpMaximalJacquetShape r i (ϖ)

local notation "ray" => fun i : Fin (r - 1) =>
  Subtype.val (kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape r i) 1)

theorem projection_kpLeviPrefixUniformizerPower_maximal (i : Fin (r - 1)) :
    projection σ ((ray) i) = torus (ϖ) (n • fund r (i.val + 1)) := by
  change projection σ (rawCartanRay σ i ^ n) = _
  rw [map_pow, projection_rawCartanRay]
  change torusHom r (ϖ) (Multiplicative.ofAdd (fund r (i.val + 1))) ^ n = _
  rw [← map_pow]
  rfl

private theorem commute_cartanRays (i j : Fin (r - 1)) :
    Commute ((ray) i) ((ray) j) := by
  have hproj : Commute (projection σ (rawCartanRay σ i))
      (projection σ (rawCartanRay σ j)) := by
    rw [projection_rawCartanRay, projection_rawCartanRay]
    exact (Commute.all (Multiplicative.ofAdd (fund r (i.val + 1)))
      (Multiplicative.ofAdd (fund r (j.val + 1)))).map (torusHom r (ϖ))
  have hker : projection σ ⁅rawCartanRay σ i, (ray) j⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    change Commute (projection σ (rawCartanRay σ i)) (projection σ (rawCartanRay σ j ^ n))
    rw [map_pow]
    exact hproj.pow_right n
  exact pow_mul_eq_mul_pow_of_commutator_mem_center n (σ.ker_projection_le_center hker)
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property) _ hker)

private def cartanCoordinateMaps :
    Multiplicative (Fin (r - 1) → ℤ) →* (Fin (r - 1) → Multiplicative ℤ) :=
  MonoidHom.pi fun i =>
    { toFun := fun d => Multiplicative.ofAdd (d.toAdd i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

/-- The product of integral powers of the central lifts of the fundamental
Cartan rays. They commute because their projections are diagonal and
the lifts were raised to the `n`-th power. -/
def kpCartanLattice : Multiplicative (Fin (r - 1) → ℤ) →* σ.Extension :=
  (MonoidHom.noncommPiCoprod (fun i => zpowersHom σ.Extension ((ray) i))
    (fun i j _ a b => (commute_cartanRays σ i j).zpow_zpow a.toAdd b.toAdd)).comp
      cartanCoordinateMaps

theorem kpCartanLattice_single (i : Fin (r - 1)) (k : ℤ) :
    kpCartanLattice σ (Multiplicative.ofAdd (Pi.single i k)) = (ray) i ^ k := by
  have heq : cartanCoordinateMaps (Multiplicative.ofAdd (Pi.single i k)) =
      Pi.mulSingle i (Multiplicative.ofAdd k) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [cartanCoordinateMaps]
    · simp [cartanCoordinateMaps, Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h]
  have h := MonoidHom.noncommPiCoprod_mulSingle
    (ϕ := fun i : Fin (r - 1) => zpowersHom σ.Extension ((ray) i))
    (hcomm := fun i j _ a b => (commute_cartanRays σ i j).zpow_zpow a.toAdd b.toAdd)
    i (Multiplicative.ofAdd k)
  calc kpCartanLattice σ (Multiplicative.ofAdd (Pi.single i k))
      = MonoidHom.noncommPiCoprod (fun i : Fin (r - 1) => zpowersHom σ.Extension ((ray) i))
          (fun i j _ a b => (commute_cartanRays σ i j).zpow_zpow a.toAdd b.toAdd)
          (cartanCoordinateMaps (Multiplicative.ofAdd (Pi.single i k))) := rfl
    _ = (ray) i ^ k := by rw [heq, h]; rfl

theorem projection_kpCartanLattice (d : Fin (r - 1) → ℤ) :
    projection σ (kpCartanLattice σ (Multiplicative.ofAdd d)) =
      torus (ϖ) (∑ i, d i • (n • fund r (i.val + 1))) := by
  have he (S : Finset (Fin (r - 1))) :
      projection σ (kpCartanLattice σ (Multiplicative.ofAdd (∑ i ∈ S, Pi.single i (d i)))) =
        torusHom r (ϖ) (Multiplicative.ofAdd (∑ i ∈ S, d i • (n • fund r (i.val + 1)))) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ofAdd_add,
        ofAdd_add, map_mul, map_mul, map_mul,
        kpCartanLattice_single σ i (d i), map_zpow, projection_kpLeviPrefixUniformizerPower_maximal,
        ih]
      change torusHom r (ϖ) (Multiplicative.ofAdd (n • fund r (i.val + 1))) ^ d i * _ = _
      rw [← map_zpow]
      rfl
  have h := he Finset.univ
  rw [Finset.univ_sum_single] at h
  exact h

/-- The first block scalar on a maximal ray has strictly smaller valuation
than the second block scalar. -/
theorem kpLeviPrefixUniformizerPower_strictProjection (hn : (n : F) ≠ 0) (i : Fin (r - 1)) :
    let B := kpMaximalJacquetShape r i
    ∃ a : Fin B.length → Fˣ,
      projection σ ((ray) i) = B.blockScalar F a ∧
      StrictMono (fun j => ValuativeRel.valuation F (a j : F)) := by
  let B := kpMaximalJacquetShape r i
  let a₀ : Fin B.length → Fˣ := fun j => if j.val < 1 then (ϖ) else 1
  let a : Fin B.length → Fˣ := fun j => a₀ j ^ n
  refine ⟨a, ?_, ?_⟩
  · change projection σ (rawCartanRay σ i ^ n) = _
    rw [map_pow, projection_rawCartanRay, ← blockScalar_kpMaximalJacquetShape, ← map_pow]
    rfl
  · intro j k hjk
    have hjk' : j.val < k.val := hjk
    have hk : k.val < 2 := k.isLt
    have hj : j.val < 1 := by omega
    have hk' : ¬ k.val < 1 := by omega
    have hϖ := ofInstancesUniformizer_isUniformizing (F := F)
    have hn' : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
    simp only [a, a₀, hj, hk', ↓reduceIte, one_pow, Units.val_one, map_one,
      Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_one₀ zero_le hϖ.1 hn'.ne'

end Lattice

section Dominant

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))

local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

/-- The nonnegative Cartan lattice lies in the centre of the covered torus
and projects to block scalars of increasing valuations. -/
theorem kpCartanLattice_dominant (d : Fin (m + 1 - 1) → ℕ) :
    let B := BlockShape.singletons (m + 1)
    ∃ (z : Subgroup.center (leviPreimage B σ)) (a : Fin B.length → Fˣ),
      z.val.val = kpCartanLattice σ (Multiplicative.ofAdd (fun i => (d i : ℤ))) ∧
      projection σ z.val.val = B.blockScalar F a ∧
      Monotone (fun j => ValuativeRel.valuation F (a j : F)) := by
  let g := kpCartanLattice σ (Multiplicative.ofAdd (fun i => (d i : ℤ)))
  let lam : Fin (m + 1) → ℤ := n • ∑ i, d i • fund (m + 1) (i.val + 1)
  let a : Fin (m + 1) → Fˣ := fun j => (ϖ) ^ lam j
  have hproj : projection σ g = torus (ϖ) lam := by
    rw [projection_kpCartanLattice]
    congr 1
    simp only [lam, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [natCast_zsmul, smul_smul, smul_smul, mul_comm]
  have hdiag (b : Fin (m + 1) → Fˣ) : torusDiagonal F (m + 1) b = diagonalUnits b := by
    apply Units.ext
    exact BlockShape.leviEmbedding_singletonLevi_val F b
  let y : leviPreimage (BlockShape.singletons (m + 1)) σ :=
    ⟨g, mem_leviPreimage_singletons_of_projection_eq σ (hproj.trans (hdiag a).symm)⟩
  have hinj : Function.Injective (torusDiagonal F (m + 1)) := by
    intro b c h
    rw [hdiag, hdiag] at h
    funext j
    apply Units.ext
    have hentry := congrArg (fun x : GeneralLinear (m + 1) F => x.val j j) h
    simpa [GeneralLinear.Iwasawa.diagonalUnits] using hentry
  let a₀ : Fin (m + 1) → Fˣ := fun j =>
    (ϖ) ^ (∑ i, d i • fund (m + 1) (i.val + 1)) j
  have hpow : a₀ ^ n = a := by
    funext j
    rw [Pi.pow_apply]
    change (ϖ ^ _ : Fˣ) ^ n = ϖ ^ ((n • ∑ i, d i • fund (m + 1) (i.val + 1)) j)
    rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
  have hy : y ∈ Subgroup.center (leviPreimage (BlockShape.singletons (m + 1)) σ) := by
    apply mem_center_of_torusUnits_eq_pow σ (s := a₀)
    apply hinj
    rw [hpow, torusDiagonal_torusUnits, hdiag]
    exact hproj.symm
  refine ⟨⟨y, hy⟩, a, rfl, hproj.trans (GeneralLinear.torus_eq_blockScalar _ _), ?_⟩
  have hlam : Antitone lam :=
    ProductLeviChamber.antitone_nsmul (StrictCartanBound.antitone_sum_fund d Finset.univ) n
  intro i j hij
  rcases lt_or_eq_of_le hij with h | rfl
  · have hϖ := (ofInstancesUniformizer_isUniformizing (F := F)).1.le
    have hratio := GeneralLinear.ratio_mem_integer hϖ hlam i j h
    rw [Valuation.mem_integer_iff, Units.val_mul, map_mul, Units.val_inv_eq_inv_val,
      map_inv₀] at hratio
    have h' : ValuativeRel.valuation F (a i : F) / ValuativeRel.valuation F (a j : F) ≤ 1 := by
      simpa only [div_eq_mul_inv] using hratio
    have h'' := (div_le_iff₀ (GeneralLinear.Iwasawa.valuation_pos _ (a j))).mp h'
    simpa only [one_mul] using h''
  · exact le_rfl

end Dominant

section CartanCover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

private def cartanRemainder (b : Fin n × (Fin (r - 1) → Fin n)) : Fin r → ℤ :=
  (fun _ => (b.1.val : ℤ)) + ∑ i, (b.2 i).val • fund r (i.val + 1)

private theorem split_cartanExponents (hr : 0 < r) (hn : 0 < n)
    (lam : Fin r → ℤ) (hlam : Antitone lam) :
    ∃ (d : Fin (r - 1) → ℕ) (b : Fin n × (Fin (r - 1) → Fin n)) (c : ℤ),
      lam = (∑ i, (d i : ℤ) • (n • fund r (i.val + 1))) +
        cartanRemainder b + (fun _ => (n : ℤ) * c) := by
  let j : Fin r := ⟨r - 1, by omega⟩
  let a := lam j
  let f : Fin r → ℤ := fun i => lam i - a
  have hf : GeneralLinear.CartanQuotient.Normalized f :=
    ⟨fun i k hik => sub_le_sub_right (hlam hik) a,
      fun i => sub_nonneg.mpr (hlam (show i ≤ j by change i.val ≤ r - 1; omega)),
      ⟨j, sub_self _⟩⟩
  have hsum := StrictCartanBound.normalized_eq_sum f hf
  let g := StrictCartanBound.gap f
  have hmod : 0 ≤ a % (n : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have hmodlt : a % (n : ℤ) < (n : ℤ) :=
    Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  let b₀ : Fin n := ⟨(a % (n : ℤ)).toNat, by omega⟩
  let b₁ : Fin (r - 1) → Fin n := fun i => ⟨g i % n, Nat.mod_lt _ hn⟩
  have hb₀ : (b₀.val : ℤ) = a % (n : ℤ) := Int.toNat_of_nonneg hmod
  refine ⟨fun i => g i / n, (b₀, b₁), a / (n : ℤ), ?_⟩
  funext k
  have hk := congrFun hsum k
  change lam k - a = (∑ i, g i • fund r (i.val + 1)) k at hk
  have hs : (∑ i, g i • fund r (i.val + 1)) k =
      (∑ i, (g i / n : ℕ) • (n • fund r (i.val + 1))) k +
        (∑ i, (g i % n) • fund r (i.val + 1)) k := by
    rw [← Pi.add_apply, ← Finset.sum_add_distrib]
    refine congrFun (Finset.sum_congr rfl fun i _ => ?_) k
    rw [smul_smul, ← add_smul, mul_comm, Nat.div_add_mod]
  have hquot :
      (∑ i, (g i / n : ℕ) • (n • fund r (i.val + 1))) =
        ∑ i, ((g i / n : ℕ) : ℤ) • (n • fund r (i.val + 1)) := by
    simp only [natCast_zsmul]
  rw [hs, hquot] at hk
  simp only [cartanRemainder, Pi.add_apply, hb₀]
  change lam k = _ + (a % (n : ℤ) + (∑ i, (g i % n) • fund r (i.val + 1)) k) + _
  linarith [Int.emod_add_mul_ediv a (n : ℤ)]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem integralRange_eq_rankPrincipalLevel_zero (r : ℕ) :
    integralRange (ValuativeRel.valuation F) r = GeneralLinear.rankPrincipalLevel F r 0 := by
  cases r with
  | zero =>
    ext g
    rw [GeneralLinear.eq_one_of_rank_zero F g]
    simp
  | succ r =>
    rw [GeneralLinear.rankPrincipalLevel_succ, Langlands.Conductor.principalLevelSubgroup_zero,
      GeneralLinear.Iwasawa.integralRange_succ]

/-- The Cartan lattice, finitely many residual diagonal lifts and the
preimage of the integral subgroup cover the group modulo its actual centre. -/
theorem exists_kpCartanLattice_cover (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    ∃ (K : OpenSubgroup σ.Extension) (S : Set σ.Extension), IsCompact (K : Set σ.Extension) ∧
      S.Finite ∧ ∀ g : σ.Extension, ∃ d : Fin (r - 1) → ℕ, ∃ k₁ ∈ K,
        ∃ t ∈ S, ∃ k₂ ∈ K, ∃ z ∈ Subgroup.center σ.Extension,
          g = k₁ * kpCartanLattice σ (Multiplicative.ofAdd (fun i => (d i : ℤ))) * t * k₂ * z := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let K₀ := integralRange (ValuativeRel.valuation F) r
  let K : OpenSubgroup σ.Extension :=
    { toSubgroup := K₀.comap (projection σ)
      isOpen' := by
        apply IsOpen.preimage D.continuous_projection
        change IsOpen (K₀ : Set (GeneralLinear r F))
        rw [show K₀ = _ from integralRange_eq_rankPrincipalLevel_zero r]
        exact GeneralLinear.isOpen_rankPrincipalLevel F r 0 }
  let remLift : Fin n × (Fin (r - 1) → Fin n) → σ.Extension :=
    fun b => sectionMap σ (torus (ϖ) (cartanRemainder b))
  refine ⟨K, Set.range remLift,
    (isProperMap_projection σ D hn).isCompact_preimage (GeneralLinear.isCompact_integralRange F r),
    Set.finite_range remLift, fun g => ?_⟩
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  obtain ⟨lam, hlam, l₁, hl₁, l₂, hl₂, hg⟩ :=
    GeneralLinear.Cartan.exists_cartan (v := ValuativeRel.valuation F)
      (ofInstancesUniformizer_isUniformizing (F := F)) r (projection σ g)
  obtain ⟨d, b, c, hlam'⟩ := split_cartanExponents hr hn' lam hlam
  obtain ⟨k₁, hk₁⟩ := projection_surjective σ l₁
  obtain ⟨k₂, hk₂⟩ := projection_surjective σ l₂
  obtain ⟨z, hz⟩ := projection_surjective σ (scalar ((ϖ) ^ c) ^ n)
  have hzc : z ∈ Subgroup.center σ.Extension :=
    mem_center_of_projection_eq_scalar_power σ n (fun a => Subtype.ext a.property) hz
  let h := k₁ * kpCartanLattice σ (Multiplicative.ofAdd (fun i => (d i : ℤ))) *
    remLift b * k₂ * z
  have hdiag : torus (ϖ) (fun _ : Fin r => (n : ℤ) * c) = scalar ((ϖ) ^ c) ^ n := by
    change diagonalUnits (fun _ : Fin r => (ϖ) ^ ((n : ℤ) * c)) = _
    rw [mul_comm (n : ℤ) c, zpow_mul, zpow_natCast, ← map_pow]
    rfl
  have hh : projection σ h = projection σ g := by
    dsimp only [h, remLift]
    rw [map_mul, map_mul, map_mul, map_mul, hk₁, hk₂, projection_kpCartanLattice,
      projection_sectionMap, hz, hg, hlam']
    change _ = l₁ * torusHom r (ϖ) (Multiplicative.ofAdd (_ + _ + _)) * l₂
    rw [ofAdd_add, ofAdd_add, map_mul, map_mul]
    change _ = l₁ * (torus (ϖ) _ * torus (ϖ) _ * torus (ϖ) (fun _ => (n : ℤ) * c)) * l₂
    rw [hdiag]
    have hsc : Commute (scalar ((ϖ) ^ c) ^ n) l₂ :=
      (show Commute (scalar ((ϖ) ^ c)) l₂ from
        Matrix.GeneralLinearGroup.scalar_commute _ _).pow_left n
    simp only [mul_assoc, toAdd_ofAdd, hsc.eq]
  have hker : h⁻¹ * g ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hh, inv_mul_cancel]
  refine ⟨d, k₁, ?_, remLift b, ⟨b, rfl⟩, k₂, ?_, z * (h⁻¹ * g),
    (Subgroup.center σ.Extension).mul_mem hzc (σ.ker_projection_le_center hker), ?_⟩
  · show projection σ k₁ ∈ K₀
    rw [hk₁]
    exact hl₁
  · show projection σ k₂ ∈ K₀
    rw [hk₂]
    exact hl₂
  · rw [← mul_assoc]
    change g = h * (h⁻¹ * g)
    rw [← mul_assoc, mul_inv_cancel, one_mul]

end CartanCover

end Langlands.KazhdanPatterson
