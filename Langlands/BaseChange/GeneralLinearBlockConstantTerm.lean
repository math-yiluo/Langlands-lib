import Langlands.BaseChange.GeneralLinearRationalMatrixHeight
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SphericalPi
import Langlands.AllField.Group.GL.BlockModulus
import Langlands.Group.GL.SingletonBlocks
import Langlands.Group.GL.TriangularParabolic
import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.BaseChange.TwistedVanDijk.Groups
import Langlands.BruhatTits.Cartan.GeneralLinearRecoveryLattice
import Langlands.GroupScheme.IntegralModel.GeneralLinearStandardPoints
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearIntegralCompactProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearPacketCompactProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalConstantTermEstimateProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLeviScheme
import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Aubert.GeneralLinearLocalFieldModulusProof

/-! # The constant term estimate for standard block parabolics of `GL_n`

For a block shape `B` of `n`, the standard parabolic subgroup of the rational points of the group
scheme `GL_n` attached to the simple roots inside the blocks (`blockSimpleRoots`) is the block
upper triangular subgroup, its standard Levi subgroup is the block diagonal subgroup and its
radical is the block upper unipotent subgroup. This module computes, on these subgroups, the two
moduli that enter Waldspurger's constant term estimate (Proposition II.4.5) and the spherical
function `Ξ^{M}` of the Levi subgroup, and restates the estimate in matrix coordinates:

* `rationalMinimalModulus_eq_leviModulus` and `standardUnipotentModulus_eq_leviModulus` identify
  `δ₀` and `δ_{U_J}` with block moduli;
* `rationalLeviXi_eq_prod` writes `Ξ^{M}` as the product over the blocks of the spherical
  functions of the general linear groups of the blocks;
* `Langlands.BaseChange.GeneralLinear.exists_blockConstantTerm_le` is the constant term estimate
  for the block upper unipotent radical, with block moduli, products of spherical functions and
  the matrix height;
* `Langlands.BaseChange.GeneralLinearBlockConstantTermStatement` is the same estimate as a
  proposition quantified over the field, and `Langlands.BaseChange.generalLinearBlockConstantTerm`
  proves it.

The auxiliary declarations are in the namespace `Langlands.BaseChange.BlockConstantTerm`.
-/

noncomputable section

open scoped NNReal

namespace Langlands.BaseChange.BlockConstantTerm

open GeneralLinear GeneralLinear.BlockShape

universe u

section Combinatorics

variable {n : ℕ} (B : BlockShape n)

/-- Inside one block the standard coordinates are numbered increasingly. -/
theorem blockShape_index_strictMono (i : Fin B.length) : StrictMono (B.index i) := by
  intro a b hab
  change (B.index i a).val < (B.index i b).val
  simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  have h : (a : ℕ) < b := hab
  omega

/-- For coordinates in different blocks, the order of the coordinates is the order of the
blocks. -/
theorem blockShape_index_lt_index_iff {i j : Fin B.length} (hij : j ≠ i) (c : Fin (B.size i))
    (d : Fin (B.size j)) : B.index i c < B.index j d ↔ i < j := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨fun h' => absurd h' (B.index_lt_index_of_block_lt h d c).not_gt,
      fun h' => absurd h' (lt_asymm h)⟩
  · exact ⟨fun _ => h, fun _ => B.index_lt_index_of_block_lt h c d⟩

/-- A product over the standard coordinates, regrouped by blocks. -/
theorem blockShape_prod_eq {G : Type*} [CommMonoid G] (g : Fin n → G) :
    ∏ a, g a = ∏ i : Fin B.length, ∏ c : Fin (B.size i), g (B.index i c) :=
  (Fintype.prod_equiv B.indexEquiv _ _ fun _ => rfl).symm.trans (Fintype.prod_sigma _)

/-- **Root products of a block parabolic.** For values `u` on the standard coordinates, the
product of `u a / u b` over the pairs `a < b` is the product over pairs in increasing blocks
(the block modulus) times the products over pairs `a < b` inside each block. -/
theorem prod_lt_div_eq_mul {G : Type*} [CommGroup G] (u : Fin n → G) :
    (∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b => a < b), u a / u b) =
      (∏ i : Fin B.length, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          (∏ c, u (B.index i c)) ^ B.size j / (∏ d, u (B.index j d)) ^ B.size i) *
        ∏ i : Fin B.length, ∏ c : Fin (B.size i),
          ∏ d ∈ Finset.univ.filter (fun d => c < d), u (B.index i c) / u (B.index i d) := by
  classical
  set f : Fin n → Fin n → G := fun a b => u a / u b
  have hstep (i : Fin B.length) (c : Fin (B.size i)) :
      (∏ j : Fin B.length, ∏ d : Fin (B.size j),
          if B.index i c < B.index j d then f (B.index i c) (B.index j d) else 1) =
        (∏ j : Fin B.length, ∏ d : Fin (B.size j),
          if i < j then f (B.index i c) (B.index j d) else 1) *
        ∏ d : Fin (B.size i), if c < d then f (B.index i c) (B.index i d) else 1 := by
    rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i]
    have hi : (∏ d : Fin (B.size i), if i < i then f (B.index i c) (B.index i d) else 1) = 1 :=
      Finset.prod_eq_one fun _ _ => by simp
    have hc : (∏ d : Fin (B.size i),
        if B.index i c < B.index i d then f (B.index i c) (B.index i d) else 1) =
        ∏ d : Fin (B.size i), if c < d then f (B.index i c) (B.index i d) else 1 :=
      Finset.prod_congr rfl fun d _ =>
        if_congr ((blockShape_index_strictMono B i).lt_iff_lt) rfl rfl
    have hrest : (∏ j ∈ ({i} : Finset (Fin B.length))ᶜ, ∏ d : Fin (B.size j),
        if B.index i c < B.index j d then f (B.index i c) (B.index j d) else 1) =
        ∏ j ∈ ({i} : Finset (Fin B.length))ᶜ, ∏ d : Fin (B.size j),
          if i < j then f (B.index i c) (B.index j d) else 1 :=
      Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun d _ =>
        if_congr (blockShape_index_lt_index_iff B (by simpa using hj) c d) rfl rfl
    rw [hi, hc, hrest, one_mul, mul_comm]
  have hpair (i j : Fin B.length) :
      (∏ c : Fin (B.size i), ∏ d : Fin (B.size j), f (B.index i c) (B.index j d)) =
        (∏ c, u (B.index i c)) ^ B.size j / (∏ d, u (B.index j d)) ^ B.size i := by
    simp only [f, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow]
  calc (∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b => a < b), u a / u b)
      = ∏ i : Fin B.length, ∏ c : Fin (B.size i), ∏ j : Fin B.length, ∏ d : Fin (B.size j),
          if B.index i c < B.index j d then f (B.index i c) (B.index j d) else 1 := by
        simp only [Finset.prod_filter]
        rw [blockShape_prod_eq B]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun c _ => ?_
        exact blockShape_prod_eq B _
    _ = (∏ i : Fin B.length, ∏ c : Fin (B.size i), ∏ j : Fin B.length,
          ∏ d : Fin (B.size j), if i < j then f (B.index i c) (B.index j d) else 1) *
        ∏ i : Fin B.length, ∏ c : Fin (B.size i),
          ∏ d : Fin (B.size i), if c < d then f (B.index i c) (B.index i d) else 1 := by
        simp only [hstep, Finset.prod_mul_distrib]
    _ = _ := by
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.prod_comm, Finset.prod_filter]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hij : i < j
          · simp only [hij, ite_true]
            exact hpair i j
          · simp only [hij, ite_false, Finset.prod_const_one]
        · simp only [Finset.prod_filter, f]

end Combinatorics

section Moduli

variable {F : Type u} [Field F] (T : LocalFieldData F)

/-- The singleton block modulus, in terms of the determinant norms of the `1 × 1` blocks. -/
theorem leviModulus_singletons {N : ℕ} (x : (singletons N).Levi F) :
    T.leviModulus (singletons N) x =
      ∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
        T.determinantNorm 1 (x a) / T.determinantNorm 1 (x b) := by
  rw [T.leviModulus_apply]
  simp only [singletons_size, pow_one]

/-- The determinant norm of an upper triangular matrix is the product of the determinant
norms of its diagonal `1 × 1` blocks. -/
theorem determinantNorm_eq_prod_singletons {N : ℕ} (g : (singletons N).parabolic F) :
    T.determinantNorm N g =
      ∏ a : Fin N, T.determinantNorm 1 ((singletons N).leviProjection F g a) := by
  have hu : ((g : GeneralLinear N F) : Matrix (Fin N) (Fin N) F).BlockTriangular id :=
    (singletons_mem_parabolic_iff F (g : GeneralLinear N F)).mp g.2
  have hdet : GeneralLinear.determinant (g : GeneralLinear N F) =
      ∏ a : Fin N, GeneralLinear.determinant ((singletons N).leviProjection F g a) := by
    apply Units.ext
    rw [Units.coe_prod]
    change Matrix.det ((g : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) =
      ∏ a : Fin N, Matrix.det (((singletons N).leviProjection F g a : GeneralLinear 1 F) :
        Matrix (Fin 1) (Fin 1) F)
    rw [Matrix.det_of_isUpperTriangular hu]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Matrix.det_unique]
    change _ = (g : GeneralLinear N F) ((singletons N).index a default)
      ((singletons N).index a default)
    rw [singletons_index]
  change T.normalizedAbsUnits _ = ∏ a : Fin N, T.normalizedAbsUnits _
  rw [hdet, map_prod]

/-- **The Borel modulus of a block diagonal upper triangular element.** On an upper triangular
element `g` of `GL_n` that is block diagonal for `B`, with blocks `m i`, the modulus of the
upper triangular Borel subgroup is the block modulus of `m` times the product over the blocks of
the Borel moduli of `GL_{size i}`. -/
theorem leviModulus_singletons_eq_mul {n : ℕ} (B : BlockShape n) (m : B.Levi F)
    (hm : ∀ i, m i ∈ (singletons (B.size i)).parabolic F)
    (g : (singletons n).parabolic F) (hg : (g : GeneralLinear n F) = B.leviEmbedding F m) :
    T.leviModulus (singletons n) ((singletons n).leviProjection F g) =
      T.leviModulus B m * ∏ i, T.leviModulus (singletons (B.size i))
        ((singletons (B.size i)).leviProjection F ⟨m i, hm i⟩) := by
  set u : Fin n → ℝ≥0ˣ := fun a => T.determinantNorm 1 ((singletons n).leviProjection F g a)
    with hu_def
  have hu (i : Fin B.length) (c : Fin (B.size i)) :
      u (B.index i c) = T.determinantNorm 1
        ((singletons (B.size i)).leviProjection F ⟨m i, hm i⟩ c) := by
    have h : (singletons n).leviProjection F g (B.index i c) =
        (singletons (B.size i)).leviProjection F ⟨m i, hm i⟩ c := by
      apply Units.ext
      ext a b
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      change (g : GeneralLinear n F) ((singletons n).index (B.index i c) 0)
          ((singletons n).index (B.index i c) 0) =
        (m i : GeneralLinear (B.size i) F) ((singletons (B.size i)).index c 0)
          ((singletons (B.size i)).index c 0)
      rw [singletons_index, singletons_index, hg, BlockShape.leviEmbedding_apply_same]
    rw [hu_def]
    exact congrArg (T.determinantNorm 1) h
  rw [leviModulus_singletons, prod_lt_div_eq_mul B u, T.leviModulus_apply]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [hu]
    rw [← determinantNorm_eq_prod_singletons T ⟨m i, hm i⟩,
      ← determinantNorm_eq_prod_singletons T ⟨m j, hm j⟩]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [leviModulus_singletons]
    simp only [hu]

end Moduli

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open scoped _root_.CategoryTheory.MonObj ValuativeRel ENNReal
open Aubert.General Aubert.General.RationalPointFamily
open Langlands.AlgebraicGeometry.PointTopology
open GroupScheme HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

/-- The group scheme `GL_N` over a field is locally of finite type. -/
local instance locallyOfFiniteType_generalLinear (F : Type u) [Field F] (N : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin N))
  inferInstance

section Statement

/-- **The constant term estimate for block parabolics of `GL_n`** (Waldspurger, Proposition
II.4.5, in matrix coordinates). Let `F` be a nonarchimedean local field, `n > 0`, `B` a block
shape of `n`, `U_B` the block upper unipotent radical with a Haar measure `μU`, `δ_B` the block
modulus, `σ` the matrix height and `Ξ_a` the spherical function of `GL_a(F)` for the upper
triangular subgroup and `GL_a(𝒪_F)`; the compactness `hK a` of `GL_a(𝒪_F)` and the factorization
`hI a` of `GL_a(F)` are hypotheses, which name `Ξ_a`. For every `d` there are `d'` and `c ≥ 0`
such that for every block diagonal `m = (m_i)`,
`δ_B(m)^{1/2} ∫_{U_B} Ξ_n(m u) (1 + σ(m u))^{-d'} du ≤ c ∏_i Ξ_{size i}(m_i) (1 + σ(m))^{-d}`. -/
def _root_.Langlands.BaseChange.GeneralLinearBlockConstantTermStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ), 0 < n → ∀ (B : BlockShape n)
    (hK : ∀ a, IsCompact
      ((GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin a)).integralPoints :
        Set (rationalPoints (GroupScheme.GeneralLinear.groupScheme (Fin a) (CommRingCat.of F)))))
    (hI : ∀ a, IsIwasawaPair
      (standardParabolicPoints
        (GroupScheme.GeneralLinear.diagonalTorus (Fin a) (CommRingCat.of F))
        (GL.upperCocharacter F a) ∅)
      (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin a)).integralPoints)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μU : Measure (B.unipotentSubgroup F)) [μU.IsHaarMeasure] (d : ℝ),
    ∃ d' c : ℝ, 0 ≤ c ∧ ∀ m : B.Levi F,
      (NNReal.sqrt ((LocalFieldData.ofInstances F).leviModulus B m : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ u, ENNReal.ofReal
            (rationalXi (hK n) (hI n)
                ((GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F).symm
                  (B.leviEmbedding F m * u)) *
              (1 + matrixHeight F n (B.leviEmbedding F m * u)) ^ (-d')) ∂μU ≤
        ENNReal.ofReal (c * (∏ i, rationalXi (hK (B.size i)) (hI (B.size i))
            ((GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv (B.size i) F).symm
              (m i))) *
          (1 + matrixHeight F n (B.leviEmbedding F m)) ^ (-d))

end Statement

section Rational

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The integral points of the standard model of `GL_N` are the matrices in `GL_N(𝒪_F)`. -/
theorem mem_integralPoints_iff_mem_integralGL {N : ℕ}
    (g : rationalPoints (GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :
    g ∈ (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin N)).integralPoints ↔
      GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv N F g ∈
        TwistedVanDijk.integralGL F N := by
  rw [GroupScheme.GeneralLinear.mem_standardIntegralModel_integralPoints_iff,
    BruhatTits.Cartan.GeneralLinearRecovery.mem_range_map_iff,
    GeneralLinearGroup.mem_integralSubgroup]
  rfl

variable {F}

/-- **Transport of a Haar modulus to the block modulus.** Let `U` and `P` be closed subgroups of
the rational points of `GL_N` that correspond, under the identification with `GL_N(F)`, to the
radical and the parabolic of a block shape `D`. Then the Haar modulus of conjugation by `P` on
`U` is the block modulus of `D` composed with the Levi projection. -/
theorem closedRestrictCharacter_eq_leviModulus {N : ℕ} (D : BlockShape N)
    {U P : Subgroup (rationalPoints (GroupScheme.GeneralLinear.groupScheme (Fin N)
      (CommRingCat.of F)))}
    (hU : IsClosed (U : Set (rationalPoints
      (GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))))
    (hPU : P ≤ Subgroup.normalizer (U : Set (rationalPoints
      (GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))))
    (hUiff : ∀ x, x ∈ U ↔
      GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv N F x ∈ D.unipotentSubgroup F)
    (hPiff : ∀ x, x ∈ P ↔
      GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv N F x ∈ D.parabolic F)
    (p : P) :
    HaarModulus.closedRestrictCharacter U hU P hPU p =
      (LocalFieldData.ofInstances F).leviModulus D
        (D.leviProjection F (GroupTransport.subgroupEquiv
          (GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv N F) hPiff p)) := by
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F N
  rw [GroupTransport.closedRestrictCharacter_transport
    (GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv N F) hUiff hPiff
    (D.isClosed_unipotentSubgroup F) hU D.generalSemidirectDecomposition.le_normalizer hPU p]
  exact DFunLike.congr_fun
    (Parabolic.localFieldGeneralLinearModulusCompatibility F (LocalFieldData.ofInstances F) N D)
    _

local notation "𝕏[" N "]" => GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)
local notation "𝕚[" N "]" => GroupScheme.GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)
local notation "𝕖[" N "]" => GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv N F
set_option quotPrecheck false in
local notation "𝕂[" N "]" =>
  (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin N)).integralPoints
local notation "ν₀[" N "]" => GL.upperCocharacter F N
local notation "𝕁[" B "]" => GroupScheme.GeneralLinear.blockSimpleRoots F B

variable (F) in
/-- The standard integral points `GL_N(𝒪_F)` form an open subgroup. -/
theorem isOpen_integralPoints (N : ℕ) : IsOpen (𝕂[N] : Set (rationalPoints 𝕏[N])) := by
  obtain ⟨L, hL, -⟩ := generalLinearPacketCompact F N ν₀[N] (GL.upperCocharacter_strictAnti F N)
  rw [← hL]
  exact L.isOpen

variable (F) in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For the singleton block shape there are no simple roots inside the blocks. -/
theorem blockRootSubsetEquiv_singletons (N : ℕ) :
    GL.blockRootSubsetEquiv F ν₀[N] (GL.upperCocharacter_strictAnti F N) (singletons N) = ∅ := by
  rw [← Finset.card_eq_zero, GL.blockRootSubsetEquiv_card, singletons_length, Nat.sub_self]

/-- The minimal standard parabolic subgroup of `GL_N` for the upper cocharacter is the upper
triangular subgroup. -/
theorem mem_minimalParabolic_iff {N : ℕ} (x : rationalPoints 𝕏[N]) :
    x ∈ standardParabolicPoints 𝕚[N] ν₀[N] ∅ ↔ 𝕖[N] x ∈ (singletons N).parabolic F := by
  have h := GL.parabolic_blockRootSubsetEquiv F ν₀[N] (GL.upperCocharacter_strictAnti F N)
    (singletons N)
  rw [blockRootSubsetEquiv_singletons] at h
  have h' : standardParabolicPoints 𝕚[N] ν₀[N] ∅ = ((singletons N).parabolic F).comap
      (GroupScheme.GeneralLinear.rationalPointsEquiv N (CommRingCat.of F)).toMonoidHom := by
    rw [← rootSet_empty 𝕚[N] ν₀[N]]
    exact h
  exact SetLike.ext_iff.mp h' x

/-- The radical of the minimal standard parabolic subgroup of `GL_N` for the upper cocharacter
is the upper unitriangular subgroup. -/
theorem mem_minimalUnipotent_iff {N : ℕ} (x : rationalPoints 𝕏[N]) :
    x ∈ standardUnipotentPoints 𝕚[N] ν₀[N] ∅ ↔
      𝕖[N] x ∈ (singletons N).unipotentSubgroup F := by
  have h := GL.unipotent_blockRootSubsetEquiv F ν₀[N] (GL.upperCocharacter_strictAnti F N)
    (singletons N)
  rw [blockRootSubsetEquiv_singletons] at h
  have h' : standardUnipotentPoints 𝕚[N] ν₀[N] ∅ = ((singletons N).unipotentSubgroup F).comap
      (GroupScheme.GeneralLinear.rationalPointsEquiv N (CommRingCat.of F)).toMonoidHom := by
    rw [← rootSet_empty 𝕚[N] ν₀[N]]
    exact h
  exact SetLike.ext_iff.mp h' x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The simple roots inside the blocks of `B` are simple roots. -/
theorem blockSimpleRoots_subset {n : ℕ} (B : BlockShape n) :
    𝕁[B] ⊆ simpleRelativeRoots 𝕚[n] ν₀[n] := by
  rw [← GL.rootSet_blockRootSubsetEquiv F ν₀[n] (GL.upperCocharacter_strictAnti F n) B]
  exact rootSet_subset _ _ _

/-- The standard parabolic subgroup of `GL_n` for the simple roots inside the blocks of `B` is
the block upper triangular subgroup. -/
theorem mem_blockParabolic_iff {n : ℕ} (B : BlockShape n) (x : rationalPoints 𝕏[n]) :
    x ∈ standardParabolicPoints 𝕚[n] ν₀[n] 𝕁[B] ↔ 𝕖[n] x ∈ B.parabolic F := by
  have h := GL.parabolic_blockRootSubsetEquiv F ν₀[n] (GL.upperCocharacter_strictAnti F n) B
  have h' : standardParabolicPoints 𝕚[n] ν₀[n] 𝕁[B] = (B.parabolic F).comap
      (GroupScheme.GeneralLinear.rationalPointsEquiv n (CommRingCat.of F)).toMonoidHom := by
    rw [← GL.rootSet_blockRootSubsetEquiv F ν₀[n] (GL.upperCocharacter_strictAnti F n) B]
    exact h
  exact SetLike.ext_iff.mp h' x

/-- The standard Levi subgroup of `GL_n` for the simple roots inside the blocks of `B` is the
block diagonal subgroup. -/
theorem mem_blockLevi_iff {n : ℕ} (B : BlockShape n) (x : rationalPoints 𝕏[n]) :
    x ∈ standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B] ↔ 𝕖[n] x ∈ B.leviSubgroup F := by
  have h := GL.levi_blockRootSubsetEquiv F ν₀[n] (GL.upperCocharacter_strictAnti F n) B
  have h' : standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B] = (B.leviSubgroup F).comap
      (GroupScheme.GeneralLinear.rationalPointsEquiv n (CommRingCat.of F)).toMonoidHom := by
    rw [← GL.rootSet_blockRootSubsetEquiv F ν₀[n] (GL.upperCocharacter_strictAnti F n) B]
    exact h
  exact SetLike.ext_iff.mp h' x

/-- The radical of the standard parabolic subgroup of `GL_n` for the simple roots inside the
blocks of `B` is the block unipotent radical. -/
theorem mem_blockUnipotent_iff {n : ℕ} (B : BlockShape n) (x : rationalPoints 𝕏[n]) :
    x ∈ standardUnipotentPoints 𝕚[n] ν₀[n] 𝕁[B] ↔ 𝕖[n] x ∈ B.unipotentSubgroup F := by
  have h := GL.unipotent_blockRootSubsetEquiv F ν₀[n] (GL.upperCocharacter_strictAnti F n) B
  have h' : standardUnipotentPoints 𝕚[n] ν₀[n] 𝕁[B] = (B.unipotentSubgroup F).comap
      (GroupScheme.GeneralLinear.rationalPointsEquiv n (CommRingCat.of F)).toMonoidHom := by
    rw [← GL.rootSet_blockRootSubsetEquiv F ν₀[n] (GL.upperCocharacter_strictAnti F n) B]
    exact h
  exact SetLike.ext_iff.mp h' x

/-- **Waldspurger's `δ₀` for `GL_N`.** The modulus of the minimal standard parabolic subgroup
for the upper cocharacter is the singleton block modulus of the diagonal part. -/
theorem rationalMinimalModulus_eq_leviModulus {N : ℕ}
    (p : standardParabolicPoints 𝕚[N] ν₀[N] ∅) :
    rationalMinimalModulus 𝕚[N] ν₀[N] p =
      (LocalFieldData.ofInstances F).leviModulus (singletons N)
        ((singletons N).leviProjection F
          ⟨𝕖[N] p, (mem_minimalParabolic_iff (p : rationalPoints 𝕏[N])).1 p.2⟩) :=
  closedRestrictCharacter_eq_leviModulus (singletons N)
    (isClosed_standardUnipotentPoints _ _ ∅)
    (standardParabolicPoints_le_normalizer_standardUnipotentPoints _ _ ∅)
    mem_minimalUnipotent_iff mem_minimalParabolic_iff p

/-- **`δ_{U_J}` for a block parabolic of `GL_n`.** On a point of the standard Levi subgroup with
blocks `m`, the modulus of the radical is the block modulus of `m`. -/
theorem standardUnipotentModulus_eq_leviModulus {n : ℕ} (B : BlockShape n)
    (x : standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B]) (m : B.Levi F)
    (hm : 𝕖[n] x = B.leviEmbedding F m) :
    standardUnipotentModulus 𝕚[n] ν₀[n] 𝕁[B] x =
      (LocalFieldData.ofInstances F).leviModulus B m := by
  have hxP : (x : rationalPoints 𝕏[n]) ∈ standardParabolicPoints 𝕚[n] ν₀[n] 𝕁[B] := by
    rw [mem_blockParabolic_iff, hm]
    exact (B.leviInParabolic F m).2
  have h := closedRestrictCharacter_eq_leviModulus (F := F) B
    (isClosed_standardUnipotentPoints _ _ _)
    (standardParabolicPoints_le_normalizer_standardUnipotentPoints _ _ _)
    (mem_blockUnipotent_iff B) (mem_blockParabolic_iff B) ⟨x, hxP⟩
  have hsub : GroupTransport.subgroupEquiv 𝕖[n] (mem_blockParabolic_iff B) ⟨x, hxP⟩ =
      B.leviInParabolic F m :=
    Subtype.ext hm
  rw [hsub, BlockShape.leviProjection_section] at h
  exact h

/-- The blocks of a point of the standard Levi subgroup of `GL_n` for `B`. -/
def leviBlocks {n : ℕ} (B : BlockShape n) :
    standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B] ≃ₜ* B.Levi F :=
  (GroupTransport.subgroupEquiv 𝕖[n] (mem_blockLevi_iff B)).trans (B.leviEquivContinuous F).symm

/-- The block diagonal matrix with the blocks of `x` is `x`. -/
theorem leviEmbedding_leviBlocks {n : ℕ} (B : BlockShape n)
    (x : standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B]) :
    B.leviEmbedding F (leviBlocks B x) = 𝕖[n] x :=
  congrArg Subtype.val ((B.leviEquivContinuous F).apply_symm_apply
    (GroupTransport.subgroupEquiv 𝕖[n] (mem_blockLevi_iff B) x))

/-- The blocks of a point of the standard Levi subgroup are read off from its matrix. -/
theorem leviBlocks_eq {n : ℕ} (B : BlockShape n) (x : standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B])
    (m : B.Levi F) (hm : 𝕖[n] x = B.leviEmbedding F m) : leviBlocks B x = m :=
  B.leviEmbedding_injective F ((leviEmbedding_leviBlocks B x).trans hm)

/-- The standard Levi subgroup of `GL_n` for `B`, as the product of the rational points of the
general linear groups of the blocks. -/
def leviProductEquiv {n : ℕ} (B : BlockShape n) :
    standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B] ≃ₜ* ∀ i, rationalPoints 𝕏[B.size i] :=
  (leviBlocks B).trans (piContinuousMulEquiv fun i => (𝕖[B.size i]).symm)

/-- The `i`-th component of `leviProductEquiv B x` is the `i`-th block of `x`. -/
theorem leviProductEquiv_apply {n : ℕ} (B : BlockShape n)
    (x : standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B]) (i : Fin B.length) :
    leviProductEquiv B x i = (𝕖[B.size i]).symm (leviBlocks B x i) := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- If a block diagonal matrix is upper triangular, so are its blocks. -/
theorem mem_singletons_parabolic_of_leviEmbedding {n : ℕ} (B : BlockShape n) {m : B.Levi F}
    (hm : B.leviEmbedding F m ∈ (singletons n).parabolic F) (i : Fin B.length) :
    m i ∈ (singletons (B.size i)).parabolic F := by
  rw [singletons_mem_parabolic_iff] at hm ⊢
  intro a b hab
  have h := hm (blockShape_index_strictMono B i hab)
  rwa [BlockShape.leviEmbedding_apply_same] at h

set_option maxHeartbeats 1000000 in
/-- **`Ξ^{M}` of a block Levi subgroup of `GL_n`.** For the standard Levi subgroup `M` of `GL_n`
attached to `B`, with the minimal parabolic of `M` and the integral points of `M`, the spherical
function `Ξ^{M}` is the product over the blocks of the spherical functions of `GL_{size i}`. -/
theorem rationalLeviXi_eq_prod {n : ℕ} (B : BlockShape n)
    (hK : ∀ a, IsCompact (𝕂[a] : Set (rationalPoints 𝕏[a])))
    (hI : ∀ a, IsIwasawaPair (standardParabolicPoints 𝕚[a] ν₀[a] ∅) 𝕂[a])
    (hM : IsIwasawaPair
      ((standardParabolicPoints 𝕚[n] ν₀[n] ∅).subgroupOf (standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B]))
      (𝕂[n].subgroupOf (standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B])))
    (x : standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B]) :
    rationalLeviXi (hK n) hM x =
      ∏ i, rationalXi (hK (B.size i)) (hI (B.size i)) (leviProductEquiv B x i) := by
  classical
  have : ∀ a, CompactSpace 𝕂[a] := fun a => isCompact_iff_compactSpace.mp (hK a)
  have : ∀ a, SecondCountableTopology (rationalPoints 𝕏[a]) := fun a =>
    rationalPoint_secondCountableTopology F _
  have := compactSpace_subgroupOf_standardLevi (i := 𝕚[n]) (ν := ν₀[n]) (J := 𝕁[B]) (hK n)
  have hG := isConnectedReductive_generalLinear F (Fin n)
  have hi := GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  have hν := GL.upperCocharacter_generic F n
  have hJ := blockSimpleRoots_subset (F := F) B
  have hδ1 : ∀ (i : Fin B.length)
      (p : standardParabolicPoints 𝕚[B.size i] ν₀[B.size i] ∅),
      (p : rationalPoints 𝕏[B.size i]) ∈ 𝕂[B.size i] →
        rationalMinimalModulus 𝕚[B.size i] ν₀[B.size i] p = 1 := fun i p hp =>
    rationalMinimalModulus_eq_one _ _ (isOpen_integralPoints F _) (hK _) p hp
  have hP : ∀ p, p ∈ (standardParabolicPoints 𝕚[n] ν₀[n] ∅).subgroupOf
      (standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B]) →
      leviProductEquiv B p ∈ Subgroup.pi Set.univ
        (fun i => standardParabolicPoints 𝕚[B.size i] ν₀[B.size i] ∅) := by
    intro p hp
    rw [Subgroup.mem_subgroupOf, mem_minimalParabolic_iff, ← leviEmbedding_leviBlocks] at hp
    rw [Subgroup.mem_pi]
    intro i _
    rw [mem_minimalParabolic_iff, leviProductEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
    exact mem_singletons_parabolic_of_leviEmbedding B hp i
  have hKiff : ∀ k, k ∈ 𝕂[n].subgroupOf (standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B]) ↔
      leviProductEquiv B k ∈ Subgroup.pi Set.univ (fun i => 𝕂[B.size i]) := by
    intro k
    rw [Subgroup.mem_subgroupOf, mem_integralPoints_iff_mem_integralGL,
      ← leviEmbedding_leviBlocks,
      TwistedVanDijk.leviEmbedding_mem_integralGL_iff B]
    simp only [Subgroup.mem_pi, Set.mem_univ, true_implies]
    refine forall_congr' fun i => ?_
    rw [mem_integralPoints_iff_mem_integralGL, leviProductEquiv_apply,
      ContinuousMulEquiv.apply_symm_apply]
  have hδ : ∀ p : (standardParabolicPoints 𝕚[n] ν₀[n] ∅).subgroupOf
      (standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B]),
      piCharacter (fun i => rationalMinimalModulus 𝕚[B.size i] ν₀[B.size i])
        ⟨leviProductEquiv B p, hP p p.2⟩ = standardLeviMinimalModulusOf _ _ 𝕁[B] p := by
    rintro ⟨⟨x, hxM⟩, hxP0⟩
    have hx0 : x ∈ standardParabolicPoints 𝕚[n] ν₀[n] ∅ := hxP0
    obtain ⟨m, hm_def⟩ : ∃ m, leviBlocks B ⟨x, hxM⟩ = m := ⟨_, rfl⟩
    have hm : 𝕖[n] x = B.leviEmbedding F m := by
      rw [← hm_def]
      exact (leviEmbedding_leviBlocks B ⟨x, hxM⟩).symm
    have hgP : 𝕖[n] x ∈ (singletons n).parabolic F := (mem_minimalParabolic_iff x).1 hx0
    have hblock : ∀ i, m i ∈ (singletons (B.size i)).parabolic F :=
      mem_singletons_parabolic_of_leviEmbedding B (hm ▸ hgP)
    have hsplit : rationalMinimalModulus 𝕚[n] ν₀[n] ⟨x, hx0⟩ =
        standardLeviMinimalModulus 𝕚[n] ν₀[n] 𝕁[B] ⟨x, Subgroup.mem_inf.mpr ⟨hx0, hxM⟩⟩ *
          standardUnipotentModulus 𝕚[n] ν₀[n] 𝕁[B] ⟨x, hxM⟩ :=
      rationalMinimalModulus_eq_mul hG hi hν hJ ⟨x, Subgroup.mem_inf.mpr ⟨hx0, hxM⟩⟩
    have h0 : rationalMinimalModulus 𝕚[n] ν₀[n] ⟨x, hx0⟩ =
        (LocalFieldData.ofInstances F).leviModulus B m *
          ∏ i, (LocalFieldData.ofInstances F).leviModulus (singletons (B.size i))
            ((singletons (B.size i)).leviProjection F ⟨m i, hblock i⟩) :=
      (rationalMinimalModulus_eq_leviModulus ⟨x, hx0⟩).trans
        (leviModulus_singletons_eq_mul _ B m hblock ⟨𝕖[n] x, hgP⟩ hm)
    rw [h0, standardUnipotentModulus_eq_leviModulus B ⟨x, hxM⟩ m hm] at hsplit
    have hprod : piCharacter (fun i => rationalMinimalModulus 𝕚[B.size i] ν₀[B.size i])
        ⟨leviProductEquiv B ⟨x, hxM⟩, hP _ hxP0⟩ =
        ∏ i, (LocalFieldData.ofInstances F).leviModulus (singletons (B.size i))
          ((singletons (B.size i)).leviProjection F ⟨m i, hblock i⟩) := by
      rw [piCharacter_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      refine (rationalMinimalModulus_eq_leviModulus _).trans ?_
      exact congrArg (fun g => (LocalFieldData.ofInstances F).leviModulus (singletons (B.size i))
        ((singletons (B.size i)).leviProjection F g))
        (Subtype.ext (((𝕖[B.size i]).apply_symm_apply (leviBlocks B ⟨x, hxM⟩ i)).trans
          (congrArg (fun m' : B.Levi F => m' i) hm_def)))
    rw [hprod, standardLeviMinimalModulusOf_apply]
    exact mul_left_cancel (hsplit.trans (mul_comm _ _))
  have : BorelSpace (∀ i, rationalPoints 𝕏[B.size i]) := Pi.borelSpace
  have : CompactSpace (Subgroup.pi Set.univ fun i => 𝕂[B.size i]) :=
    compactSpace_piSubgroup _
  have h1 := xi_map (leviProductEquiv B)
    (P := (standardParabolicPoints 𝕚[n] ν₀[n] ∅).subgroupOf (standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B]))
    (K := 𝕂[n].subgroupOf (standardLeviPoints 𝕚[n] ν₀[n] 𝕁[B]))
    (P' := Subgroup.pi Set.univ fun i => standardParabolicPoints 𝕚[B.size i] ν₀[B.size i] ∅)
    (K' := Subgroup.pi Set.univ fun i => 𝕂[B.size i])
    (δ := standardLeviMinimalModulusOf _ _ 𝕁[B])
    (δ' := piCharacter fun i => rationalMinimalModulus 𝕚[B.size i] ν₀[B.size i])
    (hPK := hM) (hPK' := isIwasawaPair_pi fun i => hI (B.size i))
    (piCharacter_eq_one hδ1) hP hKiff hδ x
  have h2 := xi_pi (hPK := fun i => hI (B.size i)) hδ1 (leviProductEquiv B x)
  exact h1.symm.trans h2

/-- **The constant term estimate for a block parabolic of `GL_n`** (Waldspurger, Proposition
II.4.5, in matrix coordinates). Let `B` be a block shape of `n`, `U_B` the block upper unipotent
radical with a Haar measure `μU`, `δ_B` the block modulus, `σ` the matrix height and `Ξ_a` the
spherical function of `GL_a(F)` for the upper triangular subgroup and `GL_a(𝒪_F)`. For every `d`
there are `d'` and `c ≥ 0` such that for every block diagonal `m = (m_i)`,
`δ_B(m)^{1/2} ∫_{U_B} Ξ_n(m u) (1 + σ(m u))^{-d'} du ≤ c ∏_i Ξ_{size i}(m_i) (1 + σ(m))^{-d}`. -/
theorem _root_.Langlands.BaseChange.GeneralLinear.exists_blockConstantTerm_le {n : ℕ}
    (hn : 0 < n) (B : BlockShape n)
    (hK : ∀ a, IsCompact (𝕂[a] : Set (rationalPoints 𝕏[a])))
    (hI : ∀ a, IsIwasawaPair (standardParabolicPoints 𝕚[a] ν₀[a] ∅) 𝕂[a])
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μU : Measure (B.unipotentSubgroup F)) [μU.IsHaarMeasure] (d : ℝ) :
    ∃ d' c : ℝ, 0 ≤ c ∧ ∀ m : B.Levi F,
      (NNReal.sqrt ((LocalFieldData.ofInstances F).leviModulus B m : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ u, ENNReal.ofReal
            (rationalXi (hK n) (hI n) ((𝕖[n]).symm (B.leviEmbedding F m * u)) *
              (1 + matrixHeight F n (B.leviEmbedding F m * u)) ^ (-d')) ∂μU ≤
        ENNReal.ofReal (c * (∏ i, rationalXi (hK (B.size i)) (hI (B.size i))
            ((𝕖[B.size i]).symm (m i))) *
          (1 + matrixHeight F n (B.leviEmbedding F m)) ^ (-d)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hG := isConnectedReductive_generalLinear F (Fin n)
  have hi := GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  have hν := GL.upperCocharacter_generic F n
  have hJ := blockSimpleRoots_subset (F := F) B
  obtain ⟨L, -, hLc, -, -, hBasis, hCartan, hLevi⟩ :=
    generalLinearPacketCompact F n ν₀[n] (GL.upperCocharacter_strictAnti F n)
  have hM := (generalLinearIntegralCompact F n ν₀[n] (GL.upperCocharacter_strictAnti F n)).2.2 _ hJ
  have hρ : IsClosedSubgroup (𝟙 𝕏[n] : MatrixRepresentation 𝕏[n] (Fin n)) :=
    IsClosedSubgroup.of_iso (Iso.refl _)
  obtain ⟨ψ, hψ, hHaar⟩ : ∃ ψ : B.unipotentSubgroup F ≃ᵐ standardUnipotentPoints 𝕚[n] ν₀[n] 𝕁[B],
      (∀ v, ((ψ v : standardUnipotentPoints 𝕚[n] ν₀[n] 𝕁[B]) : rationalPoints 𝕏[n]) =
        (𝕖[n]).symm v) ∧ (μU.map ψ).IsHaarMeasure :=
    let eU := GroupTransport.subgroupEquiv 𝕖[n] (mem_blockUnipotent_iff B)
    ⟨eU.symm.toHomeomorph.toMeasurableEquiv, fun _ => rfl, eU.symm.isHaarMeasure_map μU⟩
  obtain ⟨d', c, hc⟩ := rationalConstantTermEstimate.constantTermEstimate hG hi hν hJ L.isOpen
    hLc hBasis hCartan (hLevi _ hJ) (isOpen_integralPoints F n) (hK n) (hI n) hM hρ
    (μU.map ψ) d
  refine ⟨d', c, c.coe_nonneg, fun m => ?_⟩
  obtain ⟨x, hxm⟩ : ∃ x, leviBlocks B x = m :=
    ⟨(leviBlocks B).symm m, (leviBlocks B).apply_symm_apply m⟩
  have hx : 𝕖[n] x = B.leviEmbedding F m := by
    rw [← hxm, leviEmbedding_leviBlocks]
  have hxs : (x : rationalPoints 𝕏[n]) = (𝕖[n]).symm (B.leviEmbedding F m) := by
    rw [← hx, ContinuousMulEquiv.symm_apply_apply]
  have hprod : ∀ i, leviProductEquiv B x i = (𝕖[B.size i]).symm (m i) := by
    intro i
    rw [leviProductEquiv_apply, hxm]
  have h := hc x
  dsimp only at h
  rw [standardUnipotentModulus_eq_leviModulus B x m hx, lintegral_map_equiv _ ψ,
    rationalLeviXi_eq_prod B hK hI hM x] at h
  have hlhs : ∫⁻ u, ENNReal.ofReal
        (rationalXi (hK n) (hI n) ((𝕖[n]).symm (B.leviEmbedding F m * u)) *
          (1 + matrixHeight F n (B.leviEmbedding F m * u)) ^ (-d')) ∂μU =
      ∫⁻ u, ENNReal.ofReal
        (rationalXi (hK n) (hI n) ((x : rationalPoints 𝕏[n]) * (ψ u : rationalPoints 𝕏[n])) *
          (1 + rationalHeight (F := F) (𝟙 𝕏[n])
            ((x : rationalPoints 𝕏[n]) * (ψ u : rationalPoints 𝕏[n]))) ^ (-d')) ∂μU := by
    refine lintegral_congr fun u => ?_
    have hu : (x : rationalPoints 𝕏[n]) * (ψ u : rationalPoints 𝕏[n]) =
        (𝕖[n]).symm (B.leviEmbedding F m * u) := by
      rw [hψ, hxs, map_mul]
    rw [hu, rationalHeight_id_eq_matrixHeight]
  rw [hlhs]
  refine h.trans (le_of_eq ?_)
  rw [hxs, rationalHeight_id_eq_matrixHeight, mul_assoc, ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]
  simp only [hprod]

end Rational

/-- The constant term estimate for block parabolics of `GL_n` holds. -/
theorem _root_.Langlands.BaseChange.generalLinearBlockConstantTerm :
    GeneralLinearBlockConstantTermStatement.{u} := by
  intro F _ _ _ _ n hn B hK hI _ _ μU _ d
  exact GeneralLinear.exists_blockConstantTerm_le hn B hK hI μU d

end Langlands.BaseChange.BlockConstantTerm
