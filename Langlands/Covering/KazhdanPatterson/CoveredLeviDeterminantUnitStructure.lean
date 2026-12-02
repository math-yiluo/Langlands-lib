import Langlands.Covering.KazhdanPatterson.CoverHarishChandraStatement
import Langlands.AllField.Representation.CuspidalSupport.DeterminantUnitStructureProof
import Langlands.AllField.Group.GL.UpperUnipotentCompactContainmentProof
import Langlands.Group.GL.DiagonalLevi
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Representation.Intertwining.PQIntegralIdentificationGroup
import Langlands.Representation.Aubert.General.RestrictedLeviTopology

/-!
# The determinant-unit subgroup of a covered standard Levi of `GL_r`

For the covered standard Levi `M̃_K` of a cover of `GL_r(F)` and its subgroup
`H̃_K = kpLeviDeterminantUnit σ K` (block determinants of absolute value one), this module shows
that `H̃_K` is open and normal, that `H̃_K` and the center of `M̃_K` generate a subgroup of finite
index, and that every compact subgroup of `M̃_K` lies in `H̃_K`. Every element of `M̃_K` is the
product of a lift of a diagonal matrix and an element of `H̃_K`. The lift lies in every
covered standard Levi.
The cover is σ-compact, and its lifted unipotent radicals are unions of compact subgroups.
`CoverCuspidalSplittingProof` uses these facts for cuspidal exclusion from proper normalized
induction and quotient extraction at finite length.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open GeneralLinear (BlockShape)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

/-- If the commutator `c = ⁅x, y⁆` is central with `c ^ n = 1`, then `x ^ n` commutes with
`y`: indeed `x ^ m y = c ^ m y x ^ m` for every `m`. -/
theorem pow_mul_eq_mul_pow_of_commutator_mem_center {Γ : Type*} [Group Γ] {x y : Γ} (n : ℕ)
    (hc : ⁅x, y⁆ ∈ Subgroup.center Γ) (hn : ⁅x, y⁆ ^ n = 1) : x ^ n * y = y * x ^ n := by
  set c := ⁅x, y⁆ with hcdef
  have hxy : x * y = c * y * x := by
    rw [hcdef, commutatorElement_def]
    group
  have key : ∀ m : ℕ, x ^ m * y = c ^ m * y * x ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hcx : x * c ^ m = c ^ m * x :=
        (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hc m) x)
      calc x ^ (m + 1) * y = x * (x ^ m * y) := by rw [pow_succ', mul_assoc]
        _ = x * (c ^ m * y * x ^ m) := by rw [ih]
        _ = (x * c ^ m) * (y * x ^ m) := by simp only [mul_assoc]
        _ = (c ^ m * x) * (y * x ^ m) := by rw [hcx]
        _ = c ^ m * (x * y) * x ^ m := by simp only [mul_assoc]
        _ = c ^ m * (c * y * x) * x ^ m := by rw [hxy]
        _ = c ^ (m + 1) * y * x ^ (m + 1) := by
          rw [pow_succ, pow_succ']
          simp only [mul_assoc]
  rw [key n, hn, one_mul]

/-- A positive unit real number with a nontrivial power equal to one is one. -/
theorem nnrealUnits_eq_one_of_pow_eq_one {x : NNRealˣ} {m : ℕ} (hm : m ≠ 0) (h : x ^ m = 1) :
    x = 1 := by
  apply Units.ext
  have hx : (x : NNReal) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hm).mp hx

section Block

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (B : BlockShape r)

/-- Every tuple of blocks lifts to the covered Levi. -/
theorem coveredLeviBlockProjection_surjective :
    Function.Surjective (coveredLeviBlockProjection B σ) := by
  intro m
  obtain ⟨x, hx⟩ := projection_surjective σ (B.leviEmbedding F m)
  refine ⟨⟨x, m, hx.symm⟩, ?_⟩
  apply B.leviEmbedding_injective F
  rw [leviEmbedding_coveredLeviBlockProjection, hx]

/-- An element of the covered Levi has trivial blocks exactly when it lies in the kernel of the
projection of the cover. -/
theorem coveredLeviBlockProjection_eq_one_iff (x : leviPreimage B σ) :
    coveredLeviBlockProjection B σ x = 1 ↔ projection σ x.val = 1 := by
  rw [← leviEmbedding_coveredLeviBlockProjection]
  constructor
  · intro h
    rw [h, map_one]
  · intro h
    apply B.leviEmbedding_injective F
    rw [h, map_one]

/-- If the blocks of `z` form a central element of `∏ᵢ GL_{bᵢ}(F)`, then `z ^ n` is central in
the covered Levi: the commutators of `z` lie in the kernel of the projection, which is central
of exponent `n`. -/
theorem pow_mem_center_of_coveredLeviBlockProjection_mem_center (z : leviPreimage B σ)
    (hz : coveredLeviBlockProjection B σ z ∈ Subgroup.center (B.Levi F)) :
    z ^ n ∈ Subgroup.center (leviPreimage B σ) := by
  rw [Subgroup.mem_center_iff]
  intro y
  have hker : projection σ (⁅z, y⁆ : leviPreimage B σ).val = 1 := by
    rw [← coveredLeviBlockProjection_eq_one_iff, map_commutatorElement,
      commutatorElement_eq_one_iff_commute]
    exact (Subgroup.mem_center_iff.mp hz _).symm
  have hcen : (⁅z, y⁆ : leviPreimage B σ) ∈ Subgroup.center (leviPreimage B σ) := by
    rw [Subgroup.mem_center_iff]
    intro w
    exact Subtype.ext (Subgroup.mem_center_iff.mp (σ.ker_projection_le_center hker) w.val)
  have hpow : (⁅z, y⁆ : leviPreimage B σ) ^ n = 1 :=
    Subtype.ext (σ.ker_projection_pow n (fun a => Subtype.ext a.property) _ hker)
  exact (pow_mul_eq_mul_pow_of_commutator_mem_center n hcen hpow).symm

omit σ B in
/-- The normalized order of the determinant of the scalar matrix `ϖ ^ k` on `m` coordinates
is `m k`. -/
theorem ord_determinant_scalar_uniformizer_zpow (T : LocalFieldData F) (m : ℕ) (k : ℤ) :
    T.ord (GeneralLinear.determinant
      (GeneralLinear.scalar (n := m) (T.uniformizerUnit ^ k)) : F) = (m : ℤ) * k := by
  change T.ord (Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.scalar (Fin m) (T.uniformizerUnit ^ k)) : F) = _
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_pow_eq_pow_val,
    ← zpow_natCast, T.ord_zpow, Units.val_zpow_eq_zpow_val, T.uniformizerUnit_val,
    T.ord_zpow, T.ord_uniformizer, mul_one]

/-- In the covered Levi, the preimage of the determinant-unit subgroup and the center generate a
subgroup of finite index. An element whose block determinants have orders divisible by
`n · bᵢ` is, modulo the preimage, the `n`-th power of a lift of a blockwise scalar matrix
`(ϖ^{kᵢ})ᵢ`, and that power is central. -/
theorem determinantUnit_comap_sup_center_finiteIndex (T : LocalFieldData F) (hn : n ≠ 0) :
    ((AllField.CuspidalSupport.determinantUnitSubgroup T B).comap
      (coveredLeviBlockProjection B σ) ⊔ Subgroup.center (leviPreimage B σ)).FiniteIndex := by
  have _ (i : Fin B.length) : NeZero (n * B.size i) :=
    ⟨Nat.mul_ne_zero hn (B.positive i).ne'⟩
  let ψ (i : Fin B.length) : B.Levi F →* Multiplicative ℤ :=
    T.ordUnits.comp (GeneralLinear.determinant.comp (Pi.evalMonoidHom _ i))
  let φ : leviPreimage B σ →* (∀ i : Fin B.length, Multiplicative (ZMod (n * B.size i))) :=
    (MonoidHom.pi fun i => (AddMonoidHom.toMultiplicative
      (Int.castAddHom (ZMod (n * B.size i)))).comp (ψ i)).comp (coveredLeviBlockProjection B σ)
  have hle : φ.ker ≤ (AllField.CuspidalSupport.determinantUnitSubgroup T B).comap
      (coveredLeviBlockProjection B σ) ⊔ Subgroup.center (leviPreimage B σ) := by
    intro g hg
    have hd (i : Fin B.length) :
        ((n * B.size i : ℕ) : ℤ) ∣ (ψ i (coveredLeviBlockProjection B σ g)).toAdd := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      exact congrArg Multiplicative.toAdd (congrFun hg i)
    choose k hk using hd
    let zl : B.Levi F := fun i => GeneralLinear.scalar (T.uniformizerUnit ^ k i)
    have hzl : zl ∈ Subgroup.center (B.Levi F) := by
      rw [Subgroup.mem_center_iff]
      intro a
      funext i
      exact (Matrix.GeneralLinearGroup.scalar_commute (T.uniformizerUnit ^ k i) (a i)).symm
    obtain ⟨z, hz⟩ := coveredLeviBlockProjection_surjective σ B zl
    have hzc := pow_mem_center_of_coveredLeviBlockProjection_mem_center σ B z
      (by rw [hz]; exact hzl)
    have hgz : g * (z ^ n)⁻¹ ∈ (AllField.CuspidalSupport.determinantUnitSubgroup T B).comap
        (coveredLeviBlockProjection B σ) := by
      rw [Subgroup.mem_comap,
        AllField.CuspidalSupport.mem_determinantUnitSubgroup_iff_normalizedAbs]
      intro i
      apply (T.ord_eq_zero_iff_normalizedAbs _).mp
      change (ψ i (coveredLeviBlockProjection B σ (g * (z ^ n)⁻¹))).toAdd = 0
      have hzi : (ψ i zl).toAdd = (B.size i : ℤ) * k i :=
        ord_determinant_scalar_uniformizer_zpow T (B.size i) (k i)
      rw [map_mul, map_inv, map_pow, hz, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv,
        toAdd_pow, hk i, hzi, nsmul_eq_mul]
      push_cast
      ring
    simpa only [inv_mul_cancel_right] using Subgroup.mul_mem_sup hgz hzc
  have : Finite (∀ i : Fin B.length, Multiplicative (ZMod (n * B.size i))) := inferInstance
  exact Subgroup.finiteIndex_of_le hle

omit σ in
/-- The `i`-th block of the blockwise diagonal matrix with diagonal `a` has determinant the
product of the entries of `a` in block `i`. -/
theorem determinant_diagonalLevi (a : Fin r → Fˣ) (i : Fin B.length) :
    GeneralLinear.determinant (B.diagonalLevi F a i) = ∏ j, a (B.index i j) := by
  apply Units.ext
  rw [Units.coe_prod]
  change Matrix.det ((BlockShape.singletons (B.size i)).blockScalar F
    (fun j => a (B.index i j))).val = _
  rw [show ((BlockShape.singletons (B.size i)).blockScalar F (fun j => a (B.index i j))).val =
      Matrix.diagonal (fun j => (a (B.index i j) : F)) from ?_, Matrix.det_diagonal]
  ext x y
  rw [Matrix.diagonal_apply]
  exact BlockShape.singletons_blockScalar_apply F _ x y

end Block

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The kernel of the projection of the cover is finite when `n` is invertible in `F`: it is
the image of the group of `n`-th roots of unity. -/
theorem finite_ker_projection (hn : (n : F) ≠ 0) : Finite (projection σ).ker := by
  have : NeZero n := ⟨by rintro rfl; exact hn (by simp)⟩
  refine Finite.of_injective σ.kernelCoefficient fun a b h => Subtype.ext ?_
  rw [← σ.inl_kernelCoefficient a, ← σ.inl_kernelCoefficient b, h]

/-- The projection of the cover onto `GL_r(F)` is a proper map for the topology of an open
local splitting: it is a closed map (the saturation of a closed set is a finite union of
translates by the finite kernel) with finite fibres. -/
theorem isProperMap_projection (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    @IsProperMap σ.Extension (GeneralLinear r F) D.topology _ (projection σ) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hfin : (((projection σ).ker : Subgroup σ.Extension) : Set σ.Extension).Finite := by
    have := finite_ker_projection σ hn
    exact Set.toFinite _
  have hq : _root_.Topology.IsQuotientMap (projection σ) :=
    D.isOpenMap_projection.isQuotientMap D.continuous_projection (projection_surjective σ)
  have hclosed : IsClosedMap (projection σ) := by
    intro S hS
    rw [← hq.isClosed_preimage]
    have hsat : projection σ ⁻¹' (projection σ '' S) =
        ⋃ k ∈ (((projection σ).ker : Subgroup σ.Extension) : Set σ.Extension),
          (fun x => k * x) '' S := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨y, hy, hxy⟩
        refine ⟨x * y⁻¹, ?_, y, hy, by group⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
      · rintro ⟨k, hk, y, hy, rfl⟩
        refine ⟨y, hy, ?_⟩
        rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]
    rw [hsat]
    exact hfin.isClosed_biUnion fun k _ => isClosedMap_mul_left k S hS
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨D.continuous_projection, hclosed, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := projection_surjective σ y
  apply Set.Finite.isCompact
  apply (hfin.image fun k => x * k).subset
  intro z hz
  have hz' : projection σ z = projection σ x := hz
  refine ⟨x⁻¹ * z, ?_, by group⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hz', inv_mul_cancel]

/-- The cover with the topology of an open local splitting is σ-compact: its projection onto
`GL_r(F)` is proper. -/
theorem sigmaCompactSpace_extension (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    @SigmaCompactSpace σ.Extension D.topology := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have _ := LocalFieldTopology.generalLinear_sigmaCompactSpace F r
  have hproper := isProperMap_projection σ D hn
  exact ⟨⟨fun m => projection σ ⁻¹' compactCovering (GeneralLinear r F) m,
    fun m => hproper.isCompact_preimage (isCompact_compactCovering _ m), by
      rw [← Set.preimage_iUnion, iUnion_compactCovering, Set.preimage_univ]⟩⟩

/-- The block projection `M̃_K → ∏ᵢ GL_{bᵢ}(F)` is continuous. -/
theorem continuous_coveredLeviBlockProjection (D : LocalSplitData (projection σ))
    (B : BlockShape r) :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (coveredLeviBlockProjection B σ) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  exact (B.leviEquivContinuous F).symm.continuous.comp
    ((D.continuous_projection.comp continuous_subtype_val).subtype_mk _)

/-- Inverse images of compact sets under the block projection `M̃_K → ∏ᵢ GL_{bᵢ}(F)` are
compact: the projection of the cover is proper and `M̃_K` is closed. -/
theorem isCompact_preimage_coveredLeviBlockProjection (D : LocalSplitData (projection σ))
    (hn : (n : F) ≠ 0) (K : Finset (Fin (r - 1)))
    {C : Set ((kpRootShape r K).Levi F)} (hC : IsCompact C) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsCompact (coveredLeviBlockProjection (kpRootShape r K) σ ⁻¹' C :
      Set (kpStandardLevi σ K)) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let B := kpRootShape r K
  have himg : IsCompact (B.leviEmbedding F '' C) :=
    hC.image (B.leviEmbeddingContinuous F).continuous
  have hpre : IsCompact (projection σ ⁻¹' (B.leviEmbedding F '' C)) :=
    (isProperMap_projection σ D hn).isCompact_preimage himg
  have heq : (coveredLeviBlockProjection B σ ⁻¹' C : Set (kpStandardLevi σ K)) =
      Subtype.val ⁻¹' (projection σ ⁻¹' (B.leviEmbedding F '' C)) := by
    ext x
    constructor
    · intro hx
      exact ⟨coveredLeviBlockProjection B σ x, hx, leviEmbedding_coveredLeviBlockProjection B σ x⟩
    · rintro ⟨y, hy, hxy⟩
      have hyx : y = coveredLeviBlockProjection B σ x := B.leviEmbedding_injective F
        (hxy.trans (leviEmbedding_coveredLeviBlockProjection B σ x).symm)
      change coveredLeviBlockProjection B σ x ∈ C
      rw [← hyx]
      exact hy
  rw [heq]
  exact (kpStandardLevi_isClosed σ D hn K).isClosedEmbedding_subtypeVal.isCompact_preimage hpre

/-- The determinant-unit subgroup `H̃_K` is open in `M̃_K`. -/
theorem isOpen_kpLeviDeterminantUnit (D : LocalSplitData (projection σ))
    (K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsOpen (kpLeviDeterminantUnit σ K : Set (kpStandardLevi σ K)) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have hc := continuous_coveredLeviBlockProjection σ D (kpRootShape r K)
  exact (AllField.CuspidalSupport.isOpen_determinantUnitSubgroup
    (LocalFieldData.ofInstances F) (kpRootShape r K)).preimage hc

/-- The determinant-unit subgroup `H̃_K` is normal in `M̃_K`. -/
instance kpLeviDeterminantUnit_normal (K : Finset (Fin (r - 1))) :
    (kpLeviDeterminantUnit σ K).Normal :=
  Subgroup.Normal.comap inferInstance _

/-- `H̃_K` and the center of `M̃_K` generate a subgroup of finite index. -/
theorem kpLeviDeterminantUnit_sup_center_finiteIndex (hn : (n : F) ≠ 0)
    (K : Finset (Fin (r - 1))) :
    (kpLeviDeterminantUnit σ K ⊔ Subgroup.center (kpStandardLevi σ K)).FiniteIndex :=
  determinantUnit_comap_sup_center_finiteIndex σ (kpRootShape r K)
    (LocalFieldData.ofInstances F) (by rintro rfl; exact hn Nat.cast_zero)

/-- Every compact subgroup `C` of `M̃_K` lies in `H̃_K`: the open subgroup `C ∩ H̃_K` has finite
index `m` in `C`, so the block determinant norms of every element of `C` are positive reals
whose `m`-th powers are `1`. -/
theorem le_kpLeviDeterminantUnit_of_isCompact (D : LocalSplitData (projection σ))
    (K : Finset (Fin (r - 1))) (C : Subgroup (kpStandardLevi σ K))
    (hC : letI : TopologicalSpace σ.Extension := D.topology
      IsCompact (C : Set (kpStandardLevi σ K))) :
    C ≤ kpLeviDeterminantUnit σ K := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro c hc
  have hN : IsOpen (((kpLeviDeterminantUnit σ K).subgroupOf C : Subgroup C) : Set C) :=
    (isOpen_kpLeviDeterminantUnit σ D K).preimage continuous_subtype_val
  have _ : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have _ : Finite (C ⧸ (kpLeviDeterminantUnit σ K).subgroupOf C) :=
    Subgroup.quotient_finite_of_isOpen _ hN
  have hm : (kpLeviDeterminantUnit σ K).relIndex C ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hpow := (kpLeviDeterminantUnit σ K).pow_relIndex_mem hc
  rw [mem_kpLeviDeterminantUnit, AllField.CuspidalSupport.mem_determinantUnitSubgroup] at hpow ⊢
  intro i
  apply nnrealUnits_eq_one_of_pow_eq_one hm
  have hmap : coveredLeviBlockProjection (kpRootShape r K) σ
      (c ^ (kpLeviDeterminantUnit σ K).relIndex C) =
        coveredLeviBlockProjection (kpRootShape r K) σ c ^
          (kpLeviDeterminantUnit σ K).relIndex C :=
    map_pow _ _ _
  have h := hpow i
  rw [hmap, Pi.pow_apply, map_pow] at h
  exact h

/-- Every element `g` of `M̃_K` is a product `p x` with `x ∈ H̃_K` and `p` a lift of a diagonal
matrix; such a lift lies in every covered standard Levi `M̃_J`. The diagonal matrix has, in
the first coordinate of each block `i` of `M_K`, the determinant of the `i`-th block of `g`,
and `1` elsewhere. -/
theorem exists_mul_mem_kpLeviDeterminantUnit (J K : Finset (Fin (r - 1)))
    (g : kpStandardLevi σ K) :
    ∃ p ∈ (kpStandardLevi σ J).subgroupOf (kpStandardLevi σ K),
      ∃ x ∈ kpLeviDeterminantUnit σ K, g = p * x := by
  classical
  let B := kpRootShape r K
  let gl : B.Levi F := coveredLeviBlockProjection B σ g
  let f : B.Index → Fˣ := fun q =>
    if q.2 = ⟨0, B.positive q.1⟩ then GeneralLinear.determinant (gl q.1) else 1
  let a : Fin r → Fˣ := fun x => f (B.indexEquiv.symm x)
  have ha (i : Fin B.length) (j : Fin (B.size i)) : a (B.index i j) = f ⟨i, j⟩ := by
    change f (B.indexEquiv.symm (B.indexEquiv ⟨i, j⟩)) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨p, hp⟩ := projection_surjective σ ((BlockShape.singletons r).blockScalar F a)
  have hpK : p ∈ kpStandardLevi σ K := by
    rw [mem_kpStandardLevi, hp]
    exact MonoidHom.mem_range.mpr ⟨B.diagonalLevi F a, B.leviEmbedding_diagonalLevi F a⟩
  have hpJ : p ∈ kpStandardLevi σ J := by
    rw [mem_kpStandardLevi, hp]
    exact MonoidHom.mem_range.mpr
      ⟨(kpRootShape r J).diagonalLevi F a, (kpRootShape r J).leviEmbedding_diagonalLevi F a⟩
  let pK : kpStandardLevi σ K := ⟨p, hpK⟩
  have hpl : coveredLeviBlockProjection B σ pK = B.diagonalLevi F a := by
    apply B.leviEmbedding_injective F
    rw [B.leviEmbedding_diagonalLevi F a]
    exact (leviEmbedding_coveredLeviBlockProjection (B := B) (σ := σ) pK).trans hp
  have hdet (i : Fin B.length) :
      GeneralLinear.determinant (B.diagonalLevi F a i) = GeneralLinear.determinant (gl i) := by
    rw [determinant_diagonalLevi, Finset.prod_congr rfl (fun j _ => ha i j),
      Finset.prod_eq_single ⟨0, B.positive i⟩]
    · exact ite_eq_left rfl
    · intro j _ hj
      exact ite_eq_right hj
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hx : coveredLeviBlockProjection B σ (pK⁻¹ * g) = (B.diagonalLevi F a)⁻¹ * gl := by
    rw [← hpl]
    exact (map_mul (coveredLeviBlockProjection B σ) _ _).trans (congrArg (· * gl) (map_inv _ _))
  refine ⟨pK, Subgroup.mem_subgroupOf.mpr hpJ, pK⁻¹ * g, ?_, (mul_inv_cancel_left pK g).symm⟩
  refine (mem_kpLeviDeterminantUnit σ K _).mpr
    ((AllField.CuspidalSupport.mem_determinantUnitSubgroup _ _ _).mpr fun i => ?_)
  refine (congrArg (fun y : B.Levi F =>
    (LocalFieldData.ofInstances F).determinantNorm (B.size i) (y i)) hx).trans ?_
  change (LocalFieldData.ofInstances F).normalizedAbsUnits
    (GeneralLinear.determinant ((B.diagonalLevi F a i)⁻¹ * gl i)) = 1
  rw [map_mul, map_inv, hdet, inv_mul_cancel, map_one]

/-- A limit of compact subgroups stays one under an isomorphism of topological groups. -/
theorem isLimitOfCompactSubgroups_of_continuousMulEquiv {G₁ G₂ : Type*} [Group G₁]
    [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂] {U₁ : Subgroup G₁}
    {U₂ : Subgroup G₂} (e : U₁ ≃ₜ* U₂)
    (h : Jacquet.Localization.IsLimitOfCompactSubgroups U₁) :
    Jacquet.Localization.IsLimitOfCompactSubgroups U₂ := by
  intro C hC
  obtain ⟨L, hL, hCL⟩ := h (e.symm '' C) (hC.image e.symm.continuous)
  refine ⟨L.map e.toMulEquiv.toMonoidHom, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact hL.image e.continuous
  · intro c hc
    exact ⟨e.symm c, hCL ⟨c, hc, rfl⟩, e.apply_symm_apply c⟩

/-- The lifted unipotent radical `Ũ_J` is a union of compact subgroups: the canonical splitting
identifies it, as a topological group, with the unipotent radical `U_J` of `GL_r(F)`, which lies
in the upper unipotent group. -/
theorem isLimitOfCompactSubgroups_kpStandardUnipotent (D : LocalSplitData (projection σ))
    (hn : (n : F) ≠ 0) (J : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    Jacquet.Localization.IsLimitOfCompactSubgroups (kpStandardUnipotent σ D hn J) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : T2Space F := LocalFieldTopology.t2Space F
  have hk := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let s := (blockUnipotentSplitting (kpRootShape r J) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center hk).default
  have hlin : Jacquet.Localization.IsLimitOfCompactSubgroups
      ((kpRootShape r J).unipotentSubgroup F) :=
    Aubert.General.IntegralIdentification.isLimitOfCompactSubgroups_of_le
      (kpRootShape r J).unipotentSubgroup_le_upperUnipotent
      ((kpRootShape r J).isClosed_unipotentSubgroup F)
      (AllField.GeneralLinear.upperUnipotent_isLimitOfCompactSubgroups F
        (LocalFieldData.ofInstances F) r)
  exact isLimitOfCompactSubgroups_of_continuousMulEquiv
    ((blockParabolicTriple (kpRootShape r J)).radicalLiftContinuousEquiv (projection σ) s.val
      s.property D.continuous_projection (continuous_blockUnipotentSplitting n hn D
        (projection_surjective σ) σ.ker_projection_le_center hk (kpRootShape r J))) hlin

/-- The lifted unipotent radical `Ũ_J ∩ M̃_K` lies in `H̃_K`: every element lies in a compact
subgroup. -/
theorem kpStandardUnipotent_subgroupOf_le_kpLeviDeterminantUnit
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (J K : Finset (Fin (r - 1))) :
    (kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ K) ≤
      kpLeviDeterminantUnit σ K := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro x hx
  obtain ⟨C, hC, hxC⟩ := Aubert.General.isLimitOfCompactSubgroups_subgroupOf
    (kpStandardUnipotent σ D hn J) (kpStandardLevi σ K) (kpStandardLevi_isClosed σ D hn K)
    (isLimitOfCompactSubgroups_kpStandardUnipotent σ D hn J) {⟨x, hx⟩} isCompact_singleton
  let V := (kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ K)
  have hle := le_kpLeviDeterminantUnit_of_isCompact σ D K (C.map V.subtype) (by
    rw [Subgroup.coe_map]
    exact hC.image continuous_subtype_val)
  exact hle ⟨⟨x, hx⟩, hxC rfl, rfl⟩

end Cover

end Langlands.KazhdanPatterson
