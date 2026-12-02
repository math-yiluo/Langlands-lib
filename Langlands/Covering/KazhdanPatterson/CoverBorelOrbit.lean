import Langlands.Group.GL.UpperCorrectionHaar
import Langlands.Representation.Induction.SplitKernelCompactCover
import Langlands.Representation.Aubert.General.RationalGeometricOrbitSource
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Topology.Nonarchimedean.Subgroup

/-!
# The orbit pieces of the geometric lemma for a covering Borel subgroup

A `BorelCoverDatum` is a topological group `E` with a continuous homomorphism `q` to
`GL_r(F)` whose kernel is `n`-torsion, a continuous homomorphic section `s` of `q` over the
upper unipotent group, and a closed semidirect decomposition `P = M ⋉ U` of `E` with `P` and
`M` the preimages of the upper triangular and diagonal subgroups and `U` the image of `s`.
Covers of `GL_r` by roots of unity, with the lifted upper triangular parabolic, are the
intended examples.

For `x ∈ E` lying over the permutation matrix of `w`, the module identifies the orbit piece of
the geometric lemma at `x` (normalized `U`-coinvariants of compact induction from
`P ∩ x P x⁻¹`) with the representation `τ ∘ Ad(x⁻¹)` of `M`:
`orbitGradedIso`. Three facts enter.

* Conjugation by `x` maps `M` to itself, and on `M` the coefficient of the orbit piece is
  `l ↦ x⁻¹ l x`.
* On `U ∩ x P x⁻¹` the coefficient is trivial: an element `h` of this group has an `n`-th root
  `j` in the same group (by `upperUnipotentPowerRoot`), and the coefficient of `j` lies in the
  `n`-torsion kernel of `q`.
* The Haar moduli match: if `q l` is the diagonal matrix of `t`, the inverse half modulus of
  `U` at `l`, the ratio of moduli of `U` and `U ∩ x P x⁻¹` from the split-kernel integral, and
  the half modulus of `U` at `x⁻¹ l x` multiply to one, by `upperRootProduct_one_mul_comp`.
-/

noncomputable section

open CategoryTheory MeasureTheory
open scoped NNReal

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape upperCorrection upperRootProduct permutation upperUnipotent)
open Aubert.General (IsSemidirectDecomposition geometricTargetIntersection
  geometricCoefficientProjection)

universe u

/-- A topological group `E` over `GL_r(F)` with `n`-torsion kernel, a continuous section over
the upper unipotent group, and a closed semidirect decomposition `P = M ⋉ U` lying over the
upper triangular Borel subgroup, its diagonal subgroup and its unipotent radical. -/
structure BorelCoverDatum (F : Type u) [Field F] [TopologicalSpace F] (r n : ℕ) (E : Type u)
    [Group E] [TopologicalSpace E] where
  /-- The projection to `GL_r(F)`. -/
  q : E →* GeneralLinear r F
  continuous_q : Continuous q
  /-- The section over the upper unipotent group. -/
  s : (BlockShape.singletons r).unipotentSubgroup F →* E
  continuous_s : Continuous s
  q_s : ∀ v, q (s v) = v
  n_ne_zero : (n : F) ≠ 0
  pow_eq_one : ∀ z, q z = 1 → z ^ n = 1
  /-- The covering Borel subgroup. -/
  P : Subgroup E
  /-- The covering torus. -/
  M : Subgroup E
  /-- The lifted unipotent radical. -/
  U : Subgroup E
  decomposition : IsSemidirectDecomposition P M U
  mem_P : ∀ y, y ∈ P ↔ q y ∈ (BlockShape.singletons r).parabolic F
  mem_M : ∀ y, y ∈ M ↔ q y ∈ (BlockShape.singletons r).leviSubgroup F
  mem_U : ∀ y, y ∈ U ↔ ∃ v, s v = y
  isClosed_U : IsClosed (U : Set E)
  continuous_projection : Continuous decomposition.projection
  isLimit_U : Jacquet.Localization.IsLimitOfCompactSubgroups U

namespace BorelCoverDatum

section Algebra

variable {F : Type u} [Field F] [TopologicalSpace F] {r n : ℕ} {E : Type u} [Group E]
  [TopologicalSpace E] (X : BorelCoverDatum F r n E)

theorem s_mem_U (v : (BlockShape.singletons r).unipotentSubgroup F) : X.s v ∈ X.U :=
  (X.mem_U _).mpr ⟨v, rfl⟩

theorem q_mem_unipotentSubgroup {y : E} (hy : y ∈ X.U) :
    X.q y ∈ (BlockShape.singletons r).unipotentSubgroup F := by
  obtain ⟨v, rfl⟩ := (X.mem_U y).mp hy
  rw [X.q_s]
  exact v.property

theorem s_q {y : E} (hy : y ∈ X.U) : X.s ⟨X.q y, X.q_mem_unipotentSubgroup hy⟩ = y := by
  obtain ⟨v, rfl⟩ := (X.mem_U y).mp hy
  exact congrArg X.s (Subtype.ext (X.q_s v))

theorem mem_U_of_mem_ker (k : X.decomposition.projection.ker) : ((k : X.P) : E) ∈ X.U :=
  (X.decomposition.projection_eq_one_iff k).mp (MonoidHom.mem_ker.mp k.property)

/-- The element `s v` of the kernel of the Levi projection. -/
def kerOfUnipotent (v : (BlockShape.singletons r).unipotentSubgroup F) :
    X.decomposition.projection.ker :=
  ⟨⟨X.s v, X.decomposition.unipotent_le (X.s_mem_U v)⟩,
    MonoidHom.mem_ker.mpr ((X.decomposition.projection_eq_one_iff _).mpr (X.s_mem_U v))⟩

variable (x : E) (w : Equiv.Perm (Fin r)) (hx : X.q x = permutation r F w)

include hx in
/-- Conjugation by an element over a permutation matrix preserves `M`. -/
theorem conj_mem_M {l : E} (hl : l ∈ X.M) : x⁻¹ * l * x ∈ X.M := by
  rw [X.mem_M] at hl ⊢
  obtain ⟨t, ht⟩ := GeneralLinear.exists_diagonal_of_mem_singletons_leviSubgroup F hl
  rw [map_mul, map_mul, map_inv, hx]
  exact GeneralLinear.mem_singletons_leviSubgroup_of_diagonal F
    (GeneralLinear.permutation_inv_conj_diagonal F w ht)

/-- The conjugation `l ↦ x⁻¹ l x` of `M`. -/
def leviConj : X.M →* X.M where
  toFun l := ⟨x⁻¹ * l * x, X.conj_mem_M x w hx l.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

@[simp] theorem leviConj_apply (l : X.M) :
    ((X.leviConj x w hx l : X.M) : E) = x⁻¹ * l * x := rfl

/-- The stabilizer `P ∩ x P x⁻¹`, read inside `P`. -/
abbrev stabilizer : Subgroup X.P := (geometricTargetIntersection X.P X.P x).subgroupOf X.P

include hx in
/-- The Levi subgroup lies in the stabilizer `P ∩ x P x⁻¹`. -/
theorem levi_mem_target (l : X.M) : Subgroup.inclusion X.decomposition.levi_le l ∈ X.stabilizer x := by
  change (l : E) ∈ geometricTargetIntersection X.P X.P x
  rw [Aubert.General.mem_geometricTargetIntersection]
  exact ⟨X.decomposition.levi_le l.2, X.decomposition.levi_le (X.conj_mem_M x w hx l.2)⟩

/-- On the Levi subgroup, the coefficient of the orbit piece is conjugation by `x⁻¹`. -/
theorem coefficientProjection_levi (l : X.M) :
    geometricCoefficientProjection X.P X.P X.M X.U X.decomposition x
        ⟨_, X.levi_mem_target x w hx l⟩ = X.leviConj x w hx l := by
  rw [Aubert.General.geometricCoefficientProjection_apply]
  exact X.decomposition.projection_levi (X.leviConj x w hx l)

include hx in
/-- An element of the kernel of the Levi projection lies in `P ∩ x P x⁻¹` exactly when its
image lies in `U ∩ w B w⁻¹`. -/
theorem mem_intersection_iff (k : X.decomposition.projection.ker) :
    k ∈ (X.stabilizer x).comap X.decomposition.projection.ker.subtype ↔
      X.q ((k : X.P) : E) ∈ upperCorrection F w := by
  rw [GeneralLinear.mem_upperCorrection_iff]
  change ((k : X.P) : E) ∈ geometricTargetIntersection X.P X.P x ↔ _
  rw [Aubert.General.mem_geometricTargetIntersection, X.mem_P (x⁻¹ * _ * x), map_mul, map_mul,
    map_inv, hx]
  exact ⟨fun h => ⟨X.q_mem_unipotentSubgroup (X.mem_U_of_mem_ker k), h.2⟩,
    fun h => ⟨(k : X.P).property, h.2⟩⟩

include hx in
/-- The coefficient of the orbit piece is trivial on `U ∩ x P x⁻¹`: an element of this group is
the `n`-th power of an element of the same group whose coefficient lies in the `n`-torsion
kernel of `q`. -/
theorem coefficientProjection_eq_one_of_mem_U (h : X.stabilizer x) (hU : ((h : X.P) : E) ∈ X.U) :
    geometricCoefficientProjection X.P X.P X.M X.U X.decomposition x h = 1 := by
  have hu : X.q ((h : X.P) : E) ∈ upperUnipotent r F := by
    rw [← BlockShape.singletons_unipotentSubgroup]
    exact X.q_mem_unipotentSubgroup hU
  have hH := (Aubert.General.mem_geometricTargetIntersection X.P X.P x ((h : X.P) : E)).mp
    h.property
  have hb : ((permutation r F w)⁻¹ * X.q ((h : X.P) : E) * permutation r F w).val.IsUpperTriangular
      := by
    have h2 := (X.mem_P _).mp hH.2
    rw [map_mul, map_mul, map_inv, hx, BlockShape.singletons_mem_parabolic_iff] at h2
    exact h2
  let u : upperUnipotent r F := ⟨_, hu⟩
  let root := GeneralLinear.upperUnipotentPowerRoot n u
  have hroot : (root : GeneralLinear r F) ∈ (BlockShape.singletons r).unipotentSubgroup F := by
    rw [BlockShape.singletons_unipotentSubgroup]
    exact root.property
  let j : E := X.s ⟨root, hroot⟩
  have hjU : j ∈ X.U := X.s_mem_U _
  have hjconj : X.q (x⁻¹ * j * x) ∈ upperUnipotent r F := by
    rw [map_mul, map_mul, map_inv, hx, X.q_s]
    exact GeneralLinear.permutation_inv_conj_powerRoot_mem n u hb
  have hjP : x⁻¹ * j * x ∈ X.P := by
    rw [X.mem_P, BlockShape.singletons_mem_parabolic_iff]
    exact hjconj.1
  have hjH : (⟨j, X.decomposition.unipotent_le hjU⟩ : X.P) ∈ X.stabilizer x := by
    change j ∈ geometricTargetIntersection X.P X.P x
    rw [Aubert.General.mem_geometricTargetIntersection]
    exact ⟨X.decomposition.unipotent_le hjU, hjP⟩
  let jH : X.stabilizer x := ⟨_, hjH⟩
  have hpow : jH ^ n = h := by
    apply Subtype.ext
    apply Subtype.ext
    change X.s ⟨root, hroot⟩ ^ n = ((h : X.P) : E)
    rw [← map_pow]
    have hroot_pow : (⟨root, hroot⟩ ^ n : (BlockShape.singletons r).unipotentSubgroup F) =
        ⟨X.q ((h : X.P) : E), X.q_mem_unipotentSubgroup hU⟩ := by
      apply Subtype.ext
      change (root : GeneralLinear r F) ^ n = X.q ((h : X.P) : E)
      rw [← Subgroup.coe_pow, GeneralLinear.upperUnipotentPowerRoot_pow n X.n_ne_zero u]
    rw [hroot_pow, X.s_q hU]
  let m := geometricCoefficientProjection X.P X.P X.M X.U X.decomposition x jH
  have hm : m = X.decomposition.projection ⟨x⁻¹ * j * x, hjP⟩ :=
    Aubert.General.geometricCoefficientProjection_apply _ _ _ _ _ _ _
  have hqm : X.q (m : E) = 1 := by
    have hmU := X.decomposition.projection_inv_mul_mem ⟨x⁻¹ * j * x, hjP⟩
    rw [← hm] at hmU
    have hqU : X.q ((m : E)⁻¹ * (x⁻¹ * j * x)) ∈ upperUnipotent r F := by
      rw [← BlockShape.singletons_unipotentSubgroup]
      exact X.q_mem_unipotentSubgroup hmU
    have hqm' : X.q (m : E) =
        X.q (x⁻¹ * j * x) * (X.q ((m : E)⁻¹ * (x⁻¹ * j * x)))⁻¹ := by
      rw [map_mul X.q (m : E)⁻¹, mul_inv_rev, map_inv, inv_inv, mul_inv_cancel_left]
    apply GeneralLinear.eq_one_of_mem_leviSubgroup_of_mem_upperUnipotent F
    · exact (X.mem_M _).mp m.property
    · rw [hqm']
      exact (upperUnipotent r F).mul_mem hjconj ((upperUnipotent r F).inv_mem hqU)
  have hmn : m ^ n = 1 := Subtype.ext (by
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact X.pow_eq_one _ hqm)
  rw [← hpow, map_pow]
  exact hmn

end Algebra

section Topology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} {E : Type u} [Group E] [TopologicalSpace E]
  [LocallyCompactSpace E] [T2Space E] [NonarchimedeanGroup E]
  (X : BorelCoverDatum F r n E)

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace

omit [LocallyCompactSpace E] [T2Space E] [NonarchimedeanGroup E] in
theorem isClosed_P : IsClosed (X.P : Set E) := by
  have h : (X.P : Set E) = X.q ⁻¹' ((BlockShape.singletons r).parabolic F : Set _) :=
    Set.ext X.mem_P
  rw [h]
  exact ((BlockShape.singletons r).isClosed_parabolic F).preimage X.continuous_q

omit [T2Space E] [NonarchimedeanGroup E] in
theorem locallyCompactSpace_P : LocallyCompactSpace X.P := X.isClosed_P.locallyCompactSpace

attribute [local instance] locallyCompactSpace_P

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyCompactSpace E] [T2Space E]
  [NonarchimedeanGroup E] in
theorem isClosed_ker :
    IsClosed (X.decomposition.projection.ker : Set X.P) := by
  have h : (X.decomposition.projection.ker : Set X.P) = Subtype.val ⁻¹' (X.U : Set E) :=
    Set.ext fun k => (MonoidHom.mem_ker).trans (X.decomposition.projection_eq_one_iff k)
  rw [h]
  exact X.isClosed_U.preimage continuous_subtype_val

omit [T2Space E] [NonarchimedeanGroup E] in
theorem locallyCompactSpace_ker : LocallyCompactSpace X.decomposition.projection.ker :=
  X.isClosed_ker.locallyCompactSpace

attribute [local instance] locallyCompactSpace_ker

/-- The kernel of the Levi projection is `U`. -/
def kerUnipotentEquiv : X.decomposition.projection.ker ≃ₜ* X.U where
  toFun k := ⟨((k : X.P) : E), X.mem_U_of_mem_ker k⟩
  invFun v := ⟨⟨v, X.decomposition.unipotent_le v.property⟩,
    MonoidHom.mem_ker.mpr ((X.decomposition.projection_eq_one_iff _).mpr v.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The kernel of the Levi projection is identified with the upper unipotent group by `q`. -/
def kerEquiv : X.decomposition.projection.ker ≃ₜ* upperCorrection F (1 : Equiv.Perm (Fin r)) where
  toFun k := ⟨X.q ((k : X.P) : E), (GeneralLinear.mem_upperCorrection_one_iff F _).mpr
    (X.q_mem_unipotentSubgroup (X.mem_U_of_mem_ker k))⟩
  invFun v := X.kerOfUnipotent ⟨v, (GeneralLinear.mem_upperCorrection_one_iff F _).mp v.property⟩
  left_inv k := Subtype.ext (Subtype.ext (X.s_q (X.mem_U_of_mem_ker k)))
  right_inv _ := Subtype.ext (X.q_s _)
  map_mul' _ _ := Subtype.ext (map_mul X.q _ _)
  continuous_toFun :=
    (X.continuous_q.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((X.continuous_s.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _).subtype_mk _

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyCompactSpace E] [T2Space E]
  [NonarchimedeanGroup E] in
@[simp] theorem kerEquiv_apply (k : X.decomposition.projection.ker) :
    ((X.kerEquiv k : upperCorrection F (1 : Equiv.Perm (Fin r))) : GeneralLinear r F) =
      X.q ((k : X.P) : E) := rfl

variable (x : E) (w : Equiv.Perm (Fin r)) (hx : X.q x = permutation r F w)


/-- The kernel intersection `U ∩ x P x⁻¹` is identified with `U ∩ w B w⁻¹` by `q`. -/
def intersectionEquiv :
    (X.stabilizer x).comap X.decomposition.projection.ker.subtype ≃ₜ* upperCorrection F w where
  toFun k := ⟨X.q (((k : X.decomposition.projection.ker) : X.P) : E),
    (X.mem_intersection_iff x w hx k).mp k.property⟩
  invFun v := ⟨X.kerOfUnipotent ⟨v, ((GeneralLinear.mem_upperCorrection_iff F w _).mp
      v.property).1⟩, (X.mem_intersection_iff x w hx _).mpr (by
        change X.q (X.s _) ∈ _
        rw [X.q_s]
        exact v.property)⟩
  left_inv k := Subtype.ext (Subtype.ext (Subtype.ext (X.s_q (X.mem_U_of_mem_ker k))))
  right_inv _ := Subtype.ext (X.q_s _)
  map_mul' _ _ := Subtype.ext (map_mul X.q _ _)
  continuous_toFun :=
    (X.continuous_q.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      continuous_subtype_val))).subtype_mk _
  continuous_invFun :=
    (((X.continuous_s.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _).subtype_mk
      _).subtype_mk _

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyCompactSpace E] [T2Space E]
  [NonarchimedeanGroup E] in
@[simp] theorem intersectionEquiv_apply
    (k : (X.stabilizer x).comap X.decomposition.projection.ker.subtype) :
    ((X.intersectionEquiv x w hx k : upperCorrection F w) : GeneralLinear r F) =
      X.q (((k : X.decomposition.projection.ker) : X.P) : E) := rfl

/-! ### Compactness and closedness -/

omit [T2Space E] in
/-- Every element of the kernel of the Levi projection lies in a compact open subgroup. -/
theorem compactOpenCover_ker (k : X.decomposition.projection.ker) :
    ∃ K : OpenSubgroup X.decomposition.projection.ker,
      IsCompact (K : Set X.decomposition.projection.ker) ∧ k ∈ K := by
  have hlim : Jacquet.Localization.IsLimitOfCompactSubgroups X.decomposition.projection.ker :=
    X.isLimit_U.of_continuousMulEquiv X.kerUnipotentEquiv.symm
  obtain ⟨B, hBc, _⟩ :=
    Langlands.compactOpenSubgroupBasis X.decomposition.projection.ker Set.univ (by simp)
  obtain ⟨K, hKc, hK⟩ := hlim ({k} ∪ (B : Set _)) (isCompact_singleton.union hBc)
  have hBK : (B : Set X.decomposition.projection.ker) ⊆ K :=
    fun y hy => hK (Set.mem_union_right _ hy)
  have hKo : IsOpen (K : Set X.decomposition.projection.ker) :=
    K.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (B.isOpen.mem_nhds B.one_mem) hBK)
  exact ⟨⟨K, hKo⟩, hKc, hK (Set.mem_union_left _ (Set.mem_singleton k))⟩

omit [LocallyCompactSpace E] [T2Space E] [NonarchimedeanGroup E] in
theorem isClosed_stabilizer [IsTopologicalGroup E] (x : E) :
    IsClosed (X.stabilizer x : Set X.P) := by
  have h := Aubert.General.CorrectedFiltration.isClosed_orbitStabilizer X.P X.P X.isClosed_P x
  rwa [Aubert.General.orbitStabilizer_eq_geometricTarget] at h

/-! ### Haar moduli -/

omit [T2Space E] in
/-- The modulus of `U` at an element of `M` lying over the diagonal matrix of `t` is the root
product of the upper unipotent group at `t`. -/
theorem closedRestrictCharacter_eq_upperRootProduct (l : X.M) (t : Fin r → Fˣ)
    (ht : ((X.q (l : E) : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
      Matrix.diagonal fun i => (t i : F)) :
    (HaarModulus.closedRestrictCharacter X.U X.isClosed_U X.M
        X.decomposition.levi_le_normalizer l : ℝ≥0) =
      upperRootProduct F (1 : Equiv.Perm (Fin r)) t := by
  let : MeasurableSpace X.decomposition.projection.ker := borel _
  have : BorelSpace X.decomposition.projection.ker := ⟨rfl⟩
  have hg : Subgroup.inclusion X.decomposition.levi_le l ∈
      Subgroup.normalizer (X.decomposition.projection.ker : Set X.P) := by
    simp only [Subgroup.normalizer_eq_top, Subgroup.mem_top]
  let φ := HaarModulus.normalizerConj X.decomposition.projection.ker ⟨_, hg⟩
  have h1 := Aubert.General.CorrectedFiltration.mulEquivHaarChar_eq_closedNormalizerCharacter
    X.U X.isClosed_U ⟨l, X.decomposition.levi_le_normalizer l.property⟩ X.kerUnipotentEquiv φ
    (fun _ => rfl)
  have h2 := GeneralLinear.mulEquivHaarChar_eq_upperRootProduct F 1 X.kerEquiv φ (X.q (l : E)) t
    ht (fun k => by
      change X.q ((l : E) * ((k : X.P) : E) * (l : E)⁻¹) = _
      rw [map_mul, map_mul, map_inv]
      rfl)
  exact h1.symm.trans h2

omit [T2Space E] in
/-- The ratio of the Haar moduli of `U ∩ x P x⁻¹` and of `U` under conjugation by the inverse of
an element of `M` over the diagonal matrix of `t`. -/
theorem splitKernelHaarRatio_eq (x : E) (w : Equiv.Perm (Fin r))
    (hx : X.q x = permutation r F w)
    [MeasurableSpace X.decomposition.projection.ker] [BorelSpace X.decomposition.projection.ker]
    [MeasurableSpace ((X.stabilizer x).comap X.decomposition.projection.ker.subtype)]
    [BorelSpace ((X.stabilizer x).comap X.decomposition.projection.ker.subtype)]
    (l : X.M) (t : Fin r → Fˣ)
    (ht : ((X.q (l : E) : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
      Matrix.diagonal fun i => (t i : F)) :
    (Induction.splitKernelHaarRatio X.decomposition.projection
        (Subgroup.inclusion X.decomposition.levi_le) (X.stabilizer x) (X.levi_mem_target x w hx)
        (X.isClosed_stabilizer x) l : ℝ≥0) =
      (upperRootProduct F (1 : Equiv.Perm (Fin r)) t : ℝ≥0) / upperRootProduct F w t := by
  let : LocallyCompactSpace ((X.stabilizer x).comap X.decomposition.projection.ker.subtype) :=
    (Induction.isClosed_splitKernelIntersection _ _ (X.isClosed_stabilizer x)).locallyCompactSpace
  have hinv := GeneralLinear.coe_inv_of_diagonal F ht
  rw [Induction.splitKernelHaarRatio_apply,
    GeneralLinear.mulEquivHaarChar_eq_upperRootProduct F w (X.intersectionEquiv x w hx) _
      (X.q (l : E))⁻¹ t⁻¹ hinv ?_,
    GeneralLinear.mulEquivHaarChar_eq_upperRootProduct F 1 X.kerEquiv _ (X.q (l : E))⁻¹ t⁻¹
      hinv ?_,
    GeneralLinear.upperRootProduct_inv, GeneralLinear.upperRootProduct_inv,
    Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_div_inv]
  · intro k
    change X.q (((Induction.splitKernelConjugation X.decomposition.projection
      (Subgroup.inclusion X.decomposition.levi_le) l (k : X.decomposition.projection.ker) :
        X.decomposition.projection.ker) : X.P) : E) = _
    rw [Induction.splitKernelConjugation_apply]
    change X.q ((l : E)⁻¹ * ((k : X.P) : E) * (l : E)) = _
    rw [map_mul, map_mul, map_inv, inv_inv]
    rfl
  · intro k
    change X.q (((Induction.splitKernelConjugation X.decomposition.projection
      (Subgroup.inclusion X.decomposition.levi_le) l
        (k : X.decomposition.projection.ker) : X.decomposition.projection.ker) : X.P) : E) = _
    rw [Induction.splitKernelConjugation_apply]
    change X.q ((l : E)⁻¹ * (((k : X.decomposition.projection.ker) : X.P) : E) * (l : E)) = _
    rw [map_mul, map_mul, map_inv, inv_inv]
    rfl

omit [T2Space E] in
/-- The three Haar scalars of the orbit piece multiply to one: the inverse half modulus of `U`
at `l`, the split-kernel ratio at `l`, and the half modulus of `U` at `x⁻¹ l x`. -/
theorem orbitScalar_eq_one (x : E) (w : Equiv.Perm (Fin r)) (hx : X.q x = permutation r F w)
    [MeasurableSpace X.decomposition.projection.ker] [BorelSpace X.decomposition.projection.ker]
    [MeasurableSpace ((X.stabilizer x).comap X.decomposition.projection.ker.subtype)]
    [BorelSpace ((X.stabilizer x).comap X.decomposition.projection.ker.subtype)] (l : X.M) :
    (HaarModulus.closedInverseHalfCharacter X.U X.isClosed_U X.M
        X.decomposition.levi_le_normalizer l : ℂ) *
      (Jacquet.complexCharacter (Induction.splitKernelHaarRatio X.decomposition.projection
        (Subgroup.inclusion X.decomposition.levi_le) (X.stabilizer x) (X.levi_mem_target x w hx)
        (X.isClosed_stabilizer x)) l : ℂ) *
      (HaarModulus.closedHalfCharacter X.U X.isClosed_U X.M
        X.decomposition.levi_le_normalizer (X.leviConj x w hx l) : ℂ) = 1 := by
  obtain ⟨t, ht⟩ := GeneralLinear.exists_diagonal_of_mem_singletons_leviSubgroup F
    ((X.mem_M _).mp l.property)
  have ht' : ((X.q ((X.leviConj x w hx l : X.M) : E) : GeneralLinear r F) :
      Matrix (Fin r) (Fin r) F) = Matrix.diagonal fun i => ((t ∘ w) i : F) := by
    rw [leviConj_apply, map_mul, map_mul, map_inv, hx]
    exact GeneralLinear.permutation_inv_conj_diagonal F w ht
  have ha := X.closedRestrictCharacter_eq_upperRootProduct l t ht
  have hb := X.closedRestrictCharacter_eq_upperRootProduct _ (t ∘ w) ht'
  have hc := X.splitKernelHaarRatio_eq x w hx l t ht
  have hsq := congrArg Units.val (GeneralLinear.upperRootProduct_one_mul_comp F w t)
  rw [Units.val_mul, Units.val_pow_eq_pow_val] at hsq
  have key := GeneralLinear.sqrt_inv_mul_div_mul_sqrt_eq_one (Units.ne_zero _) hsq
  rw [HaarModulus.closedInverseHalfCharacter, Jacquet.inverseHalfCharacter_apply,
    HaarModulus.closedHalfCharacter, Jacquet.complexCharacter_apply,
    Jacquet.complexCharacter_apply, Jacquet.positiveHalfCharacter_apply, ha, hb, hc]
  have key' := congrArg (fun y : ℝ≥0 => ((y : ℝ) : ℂ)) key
  simp only [NNReal.coe_mul, NNReal.coe_inv, Complex.ofReal_mul, Complex.ofReal_inv,
    NNReal.coe_one, Complex.ofReal_one] at key'
  exact key'

/-! ### The orbit piece -/

/-- The coefficient of compact induction in the orbit piece at `x`: the half modulus twist of
`τ`, composed with the coefficient projection `h ↦ pr(x⁻¹ h x)`. -/
abbrev orbitCoefficient (x : E) (τ : SmoothRep.{0, u, u} ℂ X.M) :
    Representation ℂ (X.stabilizer x) τ :=
  (twist (HaarModulus.closedHalfCharacter X.U X.isClosed_U X.M
      X.decomposition.levi_le_normalizer) τ.representation).comp
    (geometricCoefficientProjection X.P X.P X.M X.U X.decomposition x)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [T2Space E] in
theorem isSmooth_orbitCoefficient (x : E) (τ : SmoothRep.{0, u, u} ℂ X.M) :
    IsSmooth (X.orbitCoefficient x τ) :=
  isSmooth_comp _ (Aubert.General.continuous_geometricCoefficientProjection X.P X.P X.M X.U
      X.decomposition x X.continuous_projection)
    ((HaarModulus.isSmooth_twist_closedHalfCharacter_iff X.U X.isClosed_U X.M _ _).mpr
      τ.isSmooth)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [T2Space E] in
/-- On `U ∩ x P x⁻¹` the coefficient of the orbit piece is trivial. -/
theorem orbitCoefficient_kernel (x : E) (w : Equiv.Perm (Fin r))
    (hx : X.q x = permutation r F w) (τ : SmoothRep.{0, u, u} ℂ X.M)
    (i : (X.stabilizer x).comap X.decomposition.projection.ker.subtype) :
    (X.orbitCoefficient x τ).comp
      (X.decomposition.projection.ker.subtype.subgroupComap (X.stabilizer x)) i = 1 := by
  have h1 := X.coefficientProjection_eq_one_of_mem_U x w hx
    (X.decomposition.projection.ker.subtype.subgroupComap (X.stabilizer x) i)
    (X.mem_U_of_mem_ker (i : X.decomposition.projection.ker))
  simp only [MonoidHom.comp_apply, h1, map_one]

/-- The coinvariants of a trivial representation are the representation space. -/
def coinvariantsTrivialEquiv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (h : ∀ g, ρ g = 1) : ρ.Coinvariants ≃ₗ[ℂ] V :=
  LinearEquiv.ofLinearMap
    (Representation.Coinvariants.lift ρ LinearMap.id fun g => by rw [h g]; rfl)
    (Representation.Coinvariants.mk ρ)
    (LinearMap.ext fun _ => rfl)
    (Representation.Coinvariants.hom_ext (LinearMap.ext fun _ => rfl))

@[simp] theorem coinvariantsTrivialEquiv_mk {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (h : ∀ g, ρ g = 1) (v : V) :
    coinvariantsTrivialEquiv ρ h (Representation.Coinvariants.mk ρ v) = v := rfl

/-- The orbit piece of the geometric lemma at `x`, as a representation of `M`, is
`τ ∘ Ad(x⁻¹)`. -/
def orbitGradedEquiv (x : E) (w : Equiv.Perm (Fin r)) (hx : X.q x = permutation r F w)
    (τ : SmoothRep.{0, u, u} ℂ X.M) :
    Representation.Equiv
      (twist (HaarModulus.closedInverseHalfCharacter X.U X.isClosed_U X.M
          X.decomposition.levi_le_normalizer)
        (((Induction.compactInduced (X.stabilizer x) (X.orbitCoefficient x τ)).toCoinvariants
          X.decomposition.projection.ker).comp (Subgroup.inclusion X.decomposition.levi_le)))
      (τ.representation.comp (X.leviConj x w hx)) := by
  letI : MeasurableSpace X.decomposition.projection.ker := borel _
  haveI : BorelSpace X.decomposition.projection.ker := ⟨rfl⟩
  letI : MeasurableSpace ((X.stabilizer x).comap X.decomposition.projection.ker.subtype) :=
    borel _
  haveI : BorelSpace ((X.stabilizer x).comap X.decomposition.projection.ker.subtype) := ⟨rfl⟩
  refine (twistEquiv _ (Induction.splitKernelCompactCoverEquiv X.decomposition.projection
    (Subgroup.inclusion X.decomposition.levi_le) (X.stabilizer x) (X.levi_mem_target x w hx)
    X.decomposition.projection_levi X.continuous_projection
    (continuous_subtype_val.subtype_mk _) (X.isClosed_stabilizer x) X.compactOpenCover_ker
    (X.orbitCoefficient x τ) (X.isSmooth_orbitCoefficient x τ))).trans ?_
  refine Representation.Equiv.mk
    (coinvariantsTrivialEquiv _ (X.orbitCoefficient_kernel x w hx τ)) fun l => ?_
  apply Representation.Coinvariants.hom_ext
  apply LinearMap.ext
  intro v
  have hf : geometricCoefficientProjection X.P X.P X.M X.U X.decomposition x
      (Induction.splitKernelSection (Subgroup.inclusion X.decomposition.levi_le) (X.stabilizer x)
        (X.levi_mem_target x w hx) l) = X.leviConj x w hx l :=
    X.coefficientProjection_levi x w hx l
  have hscalar := X.orbitScalar_eq_one x w hx l
  change coinvariantsTrivialEquiv _ (X.orbitCoefficient_kernel x w hx τ)
      ((HaarModulus.closedInverseHalfCharacter X.U X.isClosed_U X.M
        X.decomposition.levi_le_normalizer l : ℂ) •
        ((Jacquet.complexCharacter (Induction.splitKernelHaarRatio X.decomposition.projection
          (Subgroup.inclusion X.decomposition.levi_le) (X.stabilizer x)
          (X.levi_mem_target x w hx) (X.isClosed_stabilizer x)) l : ℂ) •
          Induction.splitKernelCoefficientAction X.decomposition.projection
            (Subgroup.inclusion X.decomposition.levi_le) (X.stabilizer x)
            (X.levi_mem_target x w hx) (X.orbitCoefficient x τ) l
            (Representation.Coinvariants.mk _ v))) =
    τ.representation (X.leviConj x w hx l) v
  rw [Induction.splitKernelCoefficientAction_mk, map_smul, map_smul,
    coinvariantsTrivialEquiv_mk, MonoidHom.comp_apply, hf, smul_smul]
  change _ • (((HaarModulus.closedHalfCharacter X.U X.isClosed_U X.M
    X.decomposition.levi_le_normalizer (X.leviConj x w hx l) : ℂˣ) : ℂ) •
      τ.representation (X.leviConj x w hx l) v) = _
  rw [smul_smul, hscalar, one_smul]

/-- The orbit piece at `x` of the geometric lemma for `P`, evaluated at `τ`, is `τ ∘ Ad(x⁻¹)`. -/
def orbitGradedIso (x : E) (w : Equiv.Perm (Fin r)) (hx : X.q x = permutation r F w)
    (τ : SmoothRep.{0, u, u} ℂ X.M) :
    (Aubert.General.geometricCompactInducingFunctor (PI := X.P) X.decomposition x X.isClosed_U ⋙
        Aubert.General.normalParabolicCoinvariantsFunctor X.decomposition X.isClosed_U).obj τ ≅
      Rep.of (τ.representation.comp (X.leviConj x w hx)) :=
  Rep.mkIso (X.orbitGradedEquiv x w hx τ)

/-! ### The graded pieces of the Jacquet support filtration -/

variable [SigmaCompactSpace E] [CompactSpace (Induction.LeftQuotient X.P)]

/-- The `i`-th graded piece of the Jacquet support filtration of normalized induction from `P`,
followed by normalized `U`-coinvariants, evaluated at `τ`, is `τ ∘ Ad(x⁻¹)` for the
representative `x` of the `i`-th double coset, when `x` lies over the permutation matrix of
`w`. -/
def jacquetGradedIso {m : ℕ} (s : Geometric.OrderedDoubleCosets X.P X.P m) (i : Fin m)
    (w : Equiv.Perm (Fin r)) (hx : X.q (s.representative i) = permutation r F w)
    (τ : SmoothRep.{0, u, u} ℂ X.M) :
    ((Aubert.General.jacquetSupportFiltration.{u, u} X.decomposition X.isClosed_U
        X.decomposition X.isClosed_U s).graded i).obj τ ≅
      Rep.of (τ.representation.comp (X.leviConj (s.representative i) w hx)) :=
  (Aubert.General.jacquetSupportOrbitIso X.decomposition X.isClosed_U X.continuous_projection
      X.decomposition X.isClosed_U X.isClosed_P X.isClosed_P
      (Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _ X.isClosed_P X.isLimit_U) s i ≪≫
    Aubert.General.orbitPieceCoinvariantsIso X.decomposition X.decomposition (s.representative i)
      X.isClosed_U X.isClosed_U X.continuous_projection X.isLimit_U).app τ ≪≫
    X.orbitGradedIso (s.representative i) w hx τ

end Topology

end BorelCoverDatum

end Langlands.KazhdanPatterson
