import Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement
import Langlands.Covering.KazhdanPatterson.KPRootPowerWeyl
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Covering.KazhdanPatterson.KPRankOneComparison
import Langlands.Covering.KazhdanPatterson.KPCentralLiftIntertwiners

/-! # The standard intertwiner of a simple reflection on spherical vectors -/

noncomputable section

open scoped NNReal ENNReal
open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape InversionRoot permutation simpleReflection upperUnipotent)
open GeneralLinear.Iwasawa (torus diagonalUnits)
open GeneralLinear.PositiveSpherical (transvectionUnit lt_of_succ ne_of_succ maximalCompact
  simpleRootUnique)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

section Integral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_integralSubgroup_of_mem_maximalCompact {k : GeneralLinear (m + 1) F}
    (hk : k ∈ maximalCompact F m) :
    k ∈ GeneralLinearGroup.integralSubgroup (Fin (m + 1)) (FML.ringOfIntegers F) :=
  (Conductor.mem_integralSubgroup _ m k).mp hk

/-- An element of `GL_{m+1}(𝒪_F)`, as an element of the base of a normalized splitting. -/
def IsKPNormalizedIntegralSplitData.baseElement (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (k : GeneralLinear (m + 1) F) (hk : k ∈ maximalCompact F m) : D.base :=
  ⟨k, by
    change k ∈ D.base.toSubgroup
    rw [hD.1]
    exact mem_integralSubgroup_of_mem_maximalCompact hk⟩

theorem IsKPNormalizedIntegralSplitData.lift_mem_range (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (k : GeneralLinear (m + 1) F) (hk : k ∈ maximalCompact F m) :
    D.lift (hD.baseElement k hk) ∈ D.lift.range :=
  ⟨_, rfl⟩

theorem IsKPNormalizedIntegralSplitData.projection_lift (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (k : GeneralLinear (m + 1) F) (hk : k ∈ maximalCompact F m) :
    projection σ (D.lift (hD.baseElement k hk)) = k :=
  D.projects _

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

include hk in
/-- The canonical lift of an integral elementary matrix lies in the lifted integral subgroup. -/
theorem IsKPNormalizedIntegralSplitData.kpTransvectionLift_mem
    (hD : IsKPNormalizedIntegralSplitData σ D hn) {c : F}
    (hc : c ∈ (ValuativeRel.valuation F).integer) :
    kpTransvectionLift σ hn hk c ∈ D.lift.range := by
  let T := transvectionUnit k k' (ne_of_succ hk) c
  have hT : T ∈ maximalCompact F m :=
    GeneralLinear.PositiveSpherical.transvectionUnit_mem_maximalCompact _ _ _ hc
  have hU : T ∈ upperUnipotent (m + 1) F :=
    GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent (lt_of_succ hk) c
  have hmem : D.lift (hD.baseElement T hT) ∈ kpWhittakerSubgroup σ D hn :=
    hD.2.2.2 _ hU
  have hq : projection σ (D.lift (hD.baseElement T hT)) ∈ upperUnipotent (m + 1) F := by
    rw [hD.projection_lift]
    exact hU
  have h := kpUpperUnipotentLift_projection σ D hn hmem hq
  have he : kpTransvectionLift σ hn hk c = D.lift (hD.baseElement T hT) := by
    rw [← h, kpTransvectionLift]
    congr 1
    apply Subtype.ext
    exact (hD.projection_lift T hT).symm
  rw [he]
  exact ⟨_, rfl⟩

end Integral

/-! ### The rank-one Bruhat decomposition in the cover -/

section RankOne

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- Conjugating `1 + c E_{k k'}` by the permutation matrix of the swap of `k` and `k'` gives the
lower elementary matrix `1 + c E_{k' k}`. -/
theorem permutation_inv_conj_transvectionUnit_simple (c : F) :
    (permutation (m + 1) F (simpleReflection k k'))⁻¹ * transvectionUnit k k' (ne_of_succ hk) c *
        permutation (m + 1) F (simpleReflection k k') =
      transvectionUnit k' k (ne_of_succ hk).symm c := by
  apply Units.ext
  ext i j
  rw [GeneralLinear.permutation_inv_conj_entry]
  change Matrix.transvection k k' c (simpleReflection k k' i) (simpleReflection k k' j) =
    Matrix.transvection k' k c i j
  have h1 : ∀ a : Fin (m + 1), (k = simpleReflection k k' a ↔ k' = a) := fun a => by
    rw [eq_comm, simpleReflection, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
  have h2 : ∀ a : Fin (m + 1), (k' = simpleReflection k k' a ↔ k = a) := fun a => by
    rw [eq_comm, simpleReflection, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    (simpleReflection k k').injective.eq_iff, h1, h2]

variable (σ) in
/-- The element `g⁻¹ x̃(c⁻¹) g`; for a lift `g` of the simple reflection it lies over the lower
elementary matrix `1 + c⁻¹ E_{k' k}`. -/
def kpRankOneLower (g : σ.Extension) (c : F) : σ.Extension :=
  g⁻¹ * kpTransvectionLift σ hn hk c⁻¹ * g

variable (σ) in
/-- The torus factor `x̃(c⁻¹)⁻¹ (g⁻¹ x̃(c)) (g⁻¹ x̃(c⁻¹) g)⁻¹` of the rank-one Bruhat
decomposition of `g⁻¹ x̃(c)`. -/
def kpRankOneTorus (g : σ.Extension) (c : F) : σ.Extension :=
  (kpTransvectionLift σ hn hk c⁻¹)⁻¹ * (g⁻¹ * kpTransvectionLift σ hn hk c) *
    (kpRankOneLower σ hn hk g c)⁻¹

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The rank-one Bruhat decomposition `g⁻¹ x̃(c) = x̃(c⁻¹) τ(c) κ(c)`. -/
theorem inv_mul_kpTransvectionLift_eq (g : σ.Extension) (c : F) :
    g⁻¹ * kpTransvectionLift σ hn hk c =
      kpTransvectionLift σ hn hk c⁻¹ * kpRankOneTorus σ hn hk g c * kpRankOneLower σ hn hk g c := by
  simp only [kpRankOneTorus]
  group

variable (k k') in
/-- The diagonal entries `-c⁻¹` at `k` and `c` at `k'`. -/
def kpRankOneDiagonal (c : Fˣ) : Fin (m + 1) → Fˣ :=
  fun i => if i = k then -c⁻¹ else if i = k' then c else 1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The torus factor of the rank-one decomposition lies over `diag(-c⁻¹, c)` in the coordinates
`k, k'`. -/
theorem projection_kpRankOneTorus {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F (simpleReflection k k')) (c : Fˣ) :
    projection σ (kpRankOneTorus σ hn hk g c) = diagonalUnits (kpRankOneDiagonal k k' c) := by
  have h1 := GeneralLinear.PositiveSpherical.permutation_inv_mul_transvectionUnit hk c.ne_zero
  have h2 := permutation_inv_conj_transvectionUnit_simple hk ((c : F)⁻¹)
  have hd : (fun i => if i = k then -(Units.mk0 (c : F) c.ne_zero)⁻¹
      else if i = k' then Units.mk0 (c : F) c.ne_zero else 1) = kpRankOneDiagonal k k' c := by
    simp only [Units.mk0_val]
    rfl
  simp only [kpRankOneTorus, kpRankOneLower, map_mul, map_inv, hg, projection_kpTransvectionLift]
  rw [h1, h2, hd]
  group

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_leviPreimage_of_projection_eq_diagonalUnits {r : ℕ}
    {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)} {x : σ.Extension}
    {t : Fin r → Fˣ} (hx : projection σ x = diagonalUnits t) :
    x ∈ leviPreimage (BlockShape.singletons r) σ :=
  mem_leviPreimage_singletons_of_projection_eq (s := t) σ
    (hx.trans (Units.ext (BlockShape.leviEmbedding_singletonLevi_val F t)).symm)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Scaling: for `b` over `diag(t)` and `a = t_k⁻¹ t_{k'}`, `τ(a c) = (g⁻¹ b g)⁻¹ τ(c) b`. -/
theorem kpRankOneTorus_scale {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F (simpleReflection k k')) {b : σ.Extension}
    {t : Fin (m + 1) → Fˣ} (ht : projection σ b = diagonalUnits t) (c : F) :
    kpRankOneTorus σ hn hk g (((t k : F))⁻¹ * (t k' : F) * c) =
      (g⁻¹ * b * g)⁻¹ * kpRankOneTorus σ hn hk g c * b := by
  have hb₁ : projection σ (g⁻¹ * b * g) = diagonalUnits (t ∘ simpleReflection k k') := by
    rw [map_mul, map_mul, map_inv, hg, ht]
    exact permutation_inv_conj_diagonalUnits (simpleReflection k k') t
  have hss : (simpleReflection k k')⁻¹ = simpleReflection k k' := Equiv.swap_inv k k'
  have hβ : projection σ (g * b * g⁻¹) = diagonalUnits (t ∘ simpleReflection k k') := by
    have h := permutation_inv_conj_diagonalUnits (F := F) (simpleReflection k k')⁻¹ t
    rw [GeneralLinear.permutation_inv, inv_inv, hss] at h
    rw [map_mul, map_mul, map_inv, hg, ht, ← h, GeneralLinear.permutation_inv, hss]
  have hts : ((t ∘ simpleReflection k k') k : F)⁻¹ * ((t ∘ simpleReflection k k') k' : F) =
      ((t k' : F))⁻¹ * (t k : F) := by
    simp only [Function.comp_apply, simpleReflection, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  have hinv : (((t k : F))⁻¹ * (t k' : F) * c)⁻¹ = ((t k' : F))⁻¹ * (t k : F) * c⁻¹ := by
    rw [mul_inv, mul_inv, inv_inv]
    ring
  have e1 : kpTransvectionLift σ hn hk (((t k : F))⁻¹ * (t k' : F) * c) =
      b⁻¹ * kpTransvectionLift σ hn hk c * b :=
    (inv_mul_kpTransvectionLift_mul hn hk ht c).symm
  have e2 : kpTransvectionLift σ hn hk (((t k : F))⁻¹ * (t k' : F) * c)⁻¹ =
      (g⁻¹ * b * g)⁻¹ * kpTransvectionLift σ hn hk c⁻¹ * (g⁻¹ * b * g) := by
    rw [inv_mul_kpTransvectionLift_mul hn hk hb₁, hts, hinv]
  have e3 : kpTransvectionLift σ hn hk (((t k : F))⁻¹ * (t k' : F) * c)⁻¹ =
      (g * b * g⁻¹)⁻¹ * kpTransvectionLift σ hn hk c⁻¹ * (g * b * g⁻¹) := by
    rw [inv_mul_kpTransvectionLift_mul hn hk hβ, hts, hinv]
  have e4 : kpRankOneLower σ hn hk g (((t k : F))⁻¹ * (t k' : F) * c) =
      b⁻¹ * kpRankOneLower σ hn hk g c * b := by
    rw [kpRankOneLower, kpRankOneLower, e3]
    group
  rw [kpRankOneTorus, e4, e2, e1, kpRankOneTorus]
  group

end RankOne

/-! ### Spherical vectors and the canonical tame datum -/

section Spherical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mulSingle_mem_unitGroup (k : Fin (m + 1)) {u : Fˣ} (hu : u ∈ FML.unitGroup F) (i : Fin (m + 1)) :
    (Pi.mulSingle k u : Fin (m + 1) → Fˣ) i ∈ FML.unitGroup F := by
  by_cases h : i = k
  · subst h
    rw [Pi.mulSingle_eq_same]
    exact hu
  · rw [Pi.mulSingle_eq_of_ne h]
    exact one_mem _

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Tuples of integral units lie in the tame inducing subgroup. -/
theorem mem_kpTameInducingSubgroup_of_units (c : ℤ)
    {x : leviPreimage (BlockShape.singletons (m + 1)) σ}
    (hx : ∀ i, torusUnits σ x i ∈ FML.unitGroup F) : x ∈ kpTameInducingSubgroup σ c :=
  pi_mem_scalarPiSubgroup fun j => Subgroup.mem_sup_left (hx j)

/-- The half modulus is trivial over integral diagonal matrices. -/
theorem kpTorusHalfModulus_of_units {x : leviPreimage (BlockShape.singletons (m + 1)) σ}
    {t : Fin (m + 1) → Fˣ} (hx : projection σ x.val = diagonalUnits t)
    (ht : ∀ i, t i ∈ FML.unitGroup F) : kpTorusHalfModulus σ D hn x = 1 := by
  have h1 : ∀ i, (LocalFieldData.ofInstances F).normalizedAbsUnits (t i) = 1 := fun i => by
    apply Units.ext
    rw [normalizedAbsUnits_val, Units.val_one]
    apply NNReal.eq
    exact LocalField.residueNormalizedAbsoluteValue_unit F (t i) (ht i)
  apply Units.ext
  rw [kpTorusHalfModulus_val, kpTorusModulus_eq hn x t (by rw [hx]; rfl)]
  simp [GeneralLinear.upperRootProduct, h1]

namespace IsKPNormalizedIntegralSplitData

variable {hn} (hD : IsKPNormalizedIntegralSplitData σ D hn)
include hD

/-- The section over an integral diagonal matrix lies in the lifted integral subgroup. -/
theorem sectionMap_diagonalUnits_mem {t : Fin (m + 1) → Fˣ} (ht : ∀ i, t i ∈ FML.unitGroup F) :
    sectionMap σ (diagonalUnits t) ∈ D.lift.range := by
  have hT : diagonalUnits t ∈ maximalCompact F m :=
    GeneralLinear.PositiveSpherical.diagonalUnits_mem_maximalCompact fun i =>
      by simpa only [FML.unitGroup, Valuation.mem_unitGroup_iff] using ht i
  exact ⟨hD.baseElement _ hT, hD.2.1 _ ⟨t, rfl⟩⟩

/-- The lift of a permutation matrix in the lifted integral subgroup is its section. -/
theorem lift_baseElement_permutation (w : Equiv.Perm (Fin (m + 1))) :
    D.lift (hD.baseElement _ (GeneralLinear.PositiveSpherical.permutation_mem_maximalCompact w)) =
      sectionMap σ (permutation (m + 1) F w) :=
  hD.2.2.1 _ ⟨w, rfl⟩

end IsKPNormalizedIntegralSplitData

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- A vector fixed by the lifted integral subgroup has right invariant scalar values. -/
theorem scalarValue_mul_of_mem_fixedVectors {f : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology;
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    (y : σ.Extension) {x : σ.Extension} (hx : x ∈ D.lift.range) :
    P.scalarValue hn f (y * x) = P.scalarValue hn f y := by
  let : TopologicalSpace σ.Extension := D.topology
  rw [← P.scalarValue_action hn x y f]
  exact congrArg (P.scalarValue hn · y) ((Representation.mem_invariants _ f).mp hf ⟨x, hx⟩)

/-- For a canonical tame datum, a vector fixed by the lifted integral subgroup has scalar values
left invariant under the elements of the covered torus over integral diagonal matrices that lie
in the lifted integral subgroup. -/
theorem scalarValue_units_mul_of_isCanonicalTame {c : ℤ} (hP : P.IsCanonicalTame σ D c)
    (f : letI := D.topology; (P.principalSeries hn).obj)
    {x : leviPreimage (BlockShape.singletons (m + 1)) σ}
    (hxu : ∀ i, torusUnits σ x i ∈ FML.unitGroup F) (hxK : x.val ∈ D.lift.range)
    (y : σ.Extension) :
    P.scalarValue hn f (x.val * y) = P.scalarValue hn f y := by
  have hmem : x ∈ P.subgroup := hP.1 ▸ mem_kpTameInducingSubgroup_of_units c hxu
  have h := P.scalarValue_mul hn f ⟨x, hmem⟩ y
  rw [kpTorusHalfModulus_of_units hn (diagonalUnits_kpTorusCoordinates σ x).symm hxu,
    hP.2 ⟨x, hmem⟩ hxK] at h
  simpa using h

end KPPrincipalSeriesCharacter

end Spherical

/-! ### Commutators in the covered torus and vanishing -/

section Commutator

variable {G A : Type*} [Group G] [CommGroup A]

/-- In a central extension, elements over commuting elements commute up to the commutator of
the cocycle. -/
theorem centralExtension_mul_eq_inl_mul (σ : CentralTwoCocycle G A) {x y : σ.Extension}
    (h : x.right * y.right = y.right * x.right) :
    x * y = inl σ (σ (x.right, y.right) * (σ (y.right, x.right))⁻¹) * (y * x) := by
  apply NormalizedTwoCocycle.Extension.ext
  · change x.left * y.left * σ (x.right, y.right) =
      σ (x.right, y.right) * (σ (y.right, x.right))⁻¹ *
        (y.left * x.left * σ (y.right, x.right)) * σ (1, y.right * x.right)
    rw [NormalizedTwoCocycle.one_left, mul_one,
      show σ (x.right, y.right) * (σ (y.right, x.right))⁻¹ *
          (y.left * x.left * σ (y.right, x.right)) =
        y.left * x.left * σ (x.right, y.right) *
          ((σ (y.right, x.right))⁻¹ * σ (y.right, x.right)) by ac_rfl,
      inv_mul_cancel, mul_one, mul_comm y.left]
  · change x.right * y.right = 1 * (y.right * x.right)
    rw [one_mul, h]

end Commutator

section Vanishing

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
theorem prod_kpRankOneDiagonal (a : Fˣ) : ∏ i, kpRankOneDiagonal k k' a i = -1 := by
  have hne : k' ≠ k := (ne_of_succ hk).symm
  rw [Finset.prod_eq_mul k k' (ne_of_succ hk)
    (fun i _ hi => by simp only [kpRankOneDiagonal, hi.1, hi.2, ↓reduceIte])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [kpRankOneDiagonal, hne, ↓reduceIte, neg_mul, inv_mul_cancel]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- The Kazhdan–Patterson pairing of `diag(-a⁻¹, a)` (in coordinates `k, k'`) with `u e_k`. -/
theorem torusPairing_kpRankOneDiagonal_mulSingle {A : Type*} [CommGroup A]
    (H : Fˣ →* Fˣ →* A) (c : ℤ) (a u : Fˣ) :
    torusPairing H c (kpRankOneDiagonal k k' a) (Pi.mulSingle k u) = H (-1) u ^ c := by
  rw [torusPairing_apply, Fintype.prod_pi_mulSingle', prod_kpRankOneDiagonal hk]
  have h : (∏ ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      (fun ij => ij.1 < ij.2),
      H (kpRankOneDiagonal k k' a ij.1) ((Pi.mulSingle k u : Fin (m + 1) → Fˣ) ij.2)) = 1 := by
    apply Finset.prod_eq_one
    intro ij hij
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    by_cases h2 : ij.2 = k
    · rw [h2] at hlt
      have h1k : ij.1 ≠ k := hlt.ne
      have h1k' : ij.1 ≠ k' := (hlt.trans (lt_of_succ hk)).ne
      simp only [kpRankOneDiagonal, h1k, h1k', ↓reduceIte, map_one, MonoidHom.one_apply]
    · rw [Pi.mulSingle_eq_of_ne h2, map_one]
  rw [h, one_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- The Kazhdan–Patterson pairing of `u e_k` with `diag(-a⁻¹, a)` (in coordinates `k, k'`). -/
theorem torusPairing_mulSingle_kpRankOneDiagonal {A : Type*} [CommGroup A]
    (H : Fˣ →* Fˣ →* A) (c : ℤ) (a u : Fˣ) :
    torusPairing H c (Pi.mulSingle k u) (kpRankOneDiagonal k k' a) = H u a * H u (-1) ^ c := by
  rw [torusPairing_apply, Fintype.prod_pi_mulSingle', prod_kpRankOneDiagonal hk]
  congr 1
  rw [Finset.prod_eq_single (k, k')]
  · simp only [Pi.mulSingle_eq_same, kpRankOneDiagonal, (ne_of_succ hk).symm, ↓reduceIte]
  · intro ij hij hne
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    by_cases h1 : ij.1 = k
    · have h2k : ij.2 ≠ k := fun h => lt_irrefl k (by rw [h1, h] at hlt; exact hlt)
      have h2k' : ij.2 ≠ k' := fun h => hne (Prod.ext h1 h)
      simp only [kpRankOneDiagonal, h2k, h2k', ↓reduceIte, map_one]
    · rw [Pi.mulSingle_eq_of_ne h1, map_one, MonoidHom.one_apply]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (k, k'), lt_of_succ hk⟩) h

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- A spherical vector of a canonical tame datum vanishes on every element of the covered
torus that fails to commute with the section over some integral diagonal matrix. -/
theorem scalarValue_eq_zero_of_cocycle_ne {c : ℤ} (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hP : P.IsCanonicalTame σ D c) {f : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology;
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    {x : σ.Extension} {t s : Fin (m + 1) → Fˣ} (hx : projection σ x = diagonalUnits t)
    (hs : ∀ i, s i ∈ FML.unitGroup F)
    (hne : σ (diagonalUnits t, diagonalUnits s) ≠ σ (diagonalUnits s, diagonalUnits t)) :
    P.scalarValue hn f x = 0 := by
  set ι := sectionMap σ (diagonalUnits s) with hι
  have hιp : projection σ ι = diagonalUnits s :=
    NormalizedTwoCocycle.Extension.projection_sectionMap σ _
  have hιK : ι ∈ D.lift.range := hD.sectionMap_diagonalUnits_mem hs
  have hιL : ι ∈ leviPreimage (BlockShape.singletons (m + 1)) σ :=
    mem_leviPreimage_of_projection_eq_diagonalUnits hιp
  have hιu : ∀ i, torusUnits σ ⟨ι, hιL⟩ i ∈ FML.unitGroup F := by
    rw [torusUnits_eq_of_projection_eq σ (y := ⟨ι, hιL⟩) hιp]
    exact hs
  have h1 := P.scalarValue_mul_of_mem_fixedVectors hn hf x hιK
  have h2 := P.scalarValue_units_mul_of_isCanonicalTame hn hP f (x := ⟨ι, hιL⟩) hιu hιK x
  have hxr : x.right = diagonalUnits t := hx
  have hιr : ι.right = diagonalUnits s := hιp
  have hcomm : x.right * ι.right = ι.right * x.right := by
    rw [hxr, hιr, ← map_mul, ← map_mul, mul_comm]
  have h3 := centralExtension_mul_eq_inl_mul σ hcomm
  rw [h3, P.scalarValue_inl_mul hn, h2, hxr, hιr] at h1
  set β := σ (diagonalUnits t, diagonalUnits s) * (σ (diagonalUnits s, diagonalUnits t))⁻¹
  have hβ : ((ε.val β : ℂˣ) : ℂ) ≠ 1 := by
    intro h
    apply hne
    have h' : ε.val β = ε.val 1 := by
      rw [map_one]
      exact Units.ext h
    exact mul_inv_eq_one.mp (ε.property h')
  have h4 : (((ε.val β : ℂˣ) : ℂ) - 1) * P.scalarValue hn f x = 0 := by
    rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hβ)

end KPPrincipalSeriesCharacter

end Vanishing

/-! ### Integrals over the shells of the local field -/

section Shell

open GeneralLinear.PositiveSpherical (residueUnit residueAbsoluteNNReal_pow_inv)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

include hπ in
/-- Multiplication by `π^j` maps exactly the elements of order at least `-j` into the valuation
ring. -/
theorem mem_preimage_pow_mul_integer_iff (j : ℕ) (c : F) :
    c ∈ (fun c : F => (π : F) ^ j * c) ⁻¹' ((ValuativeRel.valuation F).integer : Set F) ↔
      ((-(j : ℤ) : ℤ) : WithTop ℤ) ≤ FML.ord F c := by
  rw [Set.mem_preimage, SetLike.mem_coe, ← FML.ord_nonneg_iff_mem_integer, FML.ord_mul,
    (FML.ord F).map_pow, hπ]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr hc)
  rw [← he, nsmul_one, ← WithTop.coe_natCast, ← WithTop.coe_add, ← WithTop.coe_zero,
    WithTop.coe_le_coe, WithTop.coe_le_coe]
  omega

include hπ in
/-- The Haar measure of `π^{-j} 𝒪` is `q^j` times the measure of `𝒪`. -/
theorem measure_preimage_pow_mul_integer [MeasurableSpace F] [BorelSpace F] (μF : Measure F)
    [μF.IsAddHaarMeasure] (j : ℕ) :
    μF ((fun c : F => (π : F) ^ j * c) ⁻¹' ((ValuativeRel.valuation F).integer : Set F)) =
      ((residueUnit F : ℝ≥0) : ℝ≥0∞) ^ j * μF ((ValuativeRel.valuation F).integer : Set F) := by
  have hO : MeasurableSet ((ValuativeRel.valuation F).integer : Set F) :=
    (Valuation.isOpen_integer (v := ValuativeRel.valuation F)).measurableSet
  have hmeas : Measurable fun c : F => (π : F) ^ j * c :=
    (continuous_const.mul continuous_id).measurable
  rw [← Measure.map_apply hmeas hO,
    BaseChange.map_mul_residueAbsolute F μF _ (pow_ne_zero j π.ne_zero), Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul, residueAbsoluteNNReal_pow_inv hπ, ENNReal.coe_pow]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem exists_nat_of_dvd_neg {n : ℕ} {e : ℤ} (he : e < 0)
    (hd : (n : ℤ) ∣ e) : ∃ j : ℕ, e = -((n * (j + 1) : ℕ) : ℤ) := by
  obtain ⟨d, rfl⟩ := hd
  have hd : d < 0 := by
    by_contra h
    push Not at h
    exact absurd he (not_lt.mpr (mul_nonneg (Int.natCast_nonneg n) h))
  refine ⟨(-d - 1).toNat, ?_⟩
  have h1 : (((-d - 1).toNat : ℕ) : ℤ) = -d - 1 := Int.toNat_of_nonneg (by omega)
  push_cast
  rw [h1]
  ring

include hπ in
/-- The integral of a function of the order that is `S` on the valuation ring, vanishes on the
shells of negative order `e` with `n ∤ e`, and is `q^{-n(j+1)} l^{j+1} S` on the shell of order
`-n(j+1)`. -/
theorem integral_eq_of_shell [MeasurableSpace F] [BorelSpace F] (μF : Measure F)
    [μF.IsAddHaarMeasure] {n : ℕ} (hn : 0 < n) (φ : F → ℂ) (S l : ℂ) (hl : ‖l‖ < 1)
    (h0 : ∀ c, (0 : WithTop ℤ) ≤ FML.ord F c → φ c = S)
    (hz : ∀ (c : F) (e : ℤ), FML.ord F c = e → e < 0 → ¬ (n : ℤ) ∣ e → φ c = 0)
    (hj : ∀ (c : F) (j : ℕ), FML.ord F c = ((-((n * (j + 1) : ℕ) : ℤ) : ℤ) : WithTop ℤ) →
      φ c = (((residueUnit F : ℝ≥0) : ℂ) ^ (n * (j + 1)))⁻¹ * l ^ (j + 1) * S) :
    ∫ c, φ c ∂μF = ((μF ((ValuativeRel.valuation F).integer : Set F)).toReal : ℂ) *
      ((1 - ((residueUnit F : ℝ≥0) : ℂ)⁻¹ * l) / (1 - l)) * S := by
  set O : Set F := ((ValuativeRel.valuation F).integer : Set F) with hOdef
  set q : ℝ := ((residueUnit F : ℝ≥0) : ℝ) with hqdef
  have hq0 : 0 < q := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (residueUnit F).ne_zero)
  have hqC : ((residueUnit F : ℝ≥0) : ℂ) = (q : ℂ) := rfl
  have hO : MeasurableSet O := (Valuation.isOpen_integer (v := ValuativeRel.valuation F)).measurableSet
  have hOfin : μF O ≠ ⊤ := (IsNonarchimedeanLocalField.isCompact_closedBall F 1).measure_lt_top.ne
  let B : ℕ → Set F := fun j => (fun c : F => (π : F) ^ j * c) ⁻¹' O
  have hBmeas : ∀ j, MeasurableSet (B j) := fun j =>
    hO.preimage (continuous_const.mul continuous_id).measurable
  have hBfin : ∀ j, μF (B j) ≠ ⊤ := fun j => by
    rw [measure_preimage_pow_mul_integer hπ μF j]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hOfin
  have hBμ : ∀ j, μF.real (B j) = q ^ j * μF.real O := fun j => by
    rw [measureReal_def, measureReal_def, measure_preimage_pow_mul_integer hπ μF j,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  let N : ℕ → ℕ := fun j => n * (j + 1)
  have hN1 : ∀ j, 1 ≤ N j := fun j => Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hn.ne' (by omega))
  let E : ℕ → Set F := fun j => B (N j) \ B (N j - 1)
  have hEmeas : ∀ j, MeasurableSet (E j) := fun j => (hBmeas _).diff (hBmeas _)
  have hBmem : ∀ j c, c ∈ B j ↔ ((-(j : ℤ) : ℤ) : WithTop ℤ) ≤ FML.ord F c := fun j c =>
    mem_preimage_pow_mul_integer_iff hπ j c
  have hEmem : ∀ j c, c ∈ E j ↔ FML.ord F c = ((-(N j : ℤ) : ℤ) : WithTop ℤ) := by
    intro j c
    have h1 := hN1 j
    change c ∈ B (N j) ∧ c ∉ B (N j - 1) ↔ _
    rw [hBmem, hBmem]
    rcases eq_or_ne c 0 with rfl | hc
    · have h0 : FML.ord F (0 : F) = ⊤ := by simp
      rw [h0]
      simp only [le_top, not_true_eq_false, and_false, false_iff]
      exact WithTop.top_ne_coe
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr hc)
    rw [← he, WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_inj]
    generalize N j = K at h1 ⊢
    omega
  have hEμ : ∀ j, μF.real (E j) = q ^ N j * (1 - q⁻¹) * μF.real O := fun j => by
    have hsub : B (N j - 1) ⊆ B (N j) := fun c hc => by
      rw [hBmem] at hc ⊢
      refine le_trans ?_ hc
      rw [WithTop.coe_le_coe]
      omega
    rw [measureReal_sdiff hsub (hBmeas _) (hBfin _), hBμ, hBμ]
    obtain ⟨K, hK⟩ : ∃ K, N j = K + 1 := ⟨N j - 1, by have := hN1 j; omega⟩
    rw [hK, Nat.add_sub_cancel, pow_succ]
    field_simp
  let a : ℕ → ℂ := fun j => ((q : ℂ) ^ N j)⁻¹ * l ^ (j + 1) * S
  let G : ℕ → F → ℂ := fun j =>
    Nat.casesOn j (O.indicator fun _ => S) fun j => (E j).indicator fun _ => a j
  have hnotE : ∀ c ∈ O, ∀ j, c ∉ E j := fun c hc j h => by
    rw [hEmem] at h
    have h0' := (FML.ord_nonneg_iff_mem_integer F c).mpr hc
    rw [h, ← WithTop.coe_zero, WithTop.coe_le_coe] at h0'
    have := hN1 j
    omega
  have hpt : ∀ c, φ c = ∑' j, G j c := by
    intro c
    by_cases hc : c ∈ O
    · rw [tsum_eq_single 0]
      · change φ c = O.indicator (fun _ => S) c
        rw [Set.indicator_of_mem hc]
        exact h0 c ((FML.ord_nonneg_iff_mem_integer F c).mpr hc)
      · intro j hj0
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        exact Set.indicator_of_notMem (hnotE c hc j) _
    · have hc0 : c ≠ 0 := fun h => hc (h ▸ (ValuativeRel.valuation F).integer.zero_mem)
      obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr hc0)
      have hneg : e < 0 := by
        by_contra h
        push Not at h
        apply hc
        rw [hOdef, SetLike.mem_coe, ← FML.ord_nonneg_iff_mem_integer, ← he]
        exact_mod_cast h
      by_cases hdvd : (n : ℤ) ∣ e
      · obtain ⟨j, hj'⟩ := exists_nat_of_dvd_neg hneg hdvd
        have hcj : FML.ord F c = ((-(N j : ℤ) : ℤ) : WithTop ℤ) := by rw [← he, hj']
        rw [tsum_eq_single (j + 1)]
        · change φ c = (E j).indicator (fun _ => a j) c
          rw [Set.indicator_of_mem ((hEmem j c).mpr hcj), hj c j hcj, hqC]
        · intro j' hj'ne
          rcases j' with _ | j'
          · exact Set.indicator_of_notMem hc _
          · apply Set.indicator_of_notMem
            rw [hEmem, hcj, WithTop.coe_inj, neg_inj, Nat.cast_inj]
            intro h
            exact hj'ne (by
              have := Nat.eq_of_mul_eq_mul_left hn h
              omega)
      · have hnot : ∀ j, G j c = 0 := fun j => by
          rcases j with _ | j
          · exact Set.indicator_of_notMem hc _
          · apply Set.indicator_of_notMem
            rw [hEmem, ← he, WithTop.coe_inj]
            intro h
            apply hdvd
            rw [h]
            exact ⟨-((j : ℤ) + 1), by push_cast [N]; ring⟩
        rw [tsum_congr hnot, tsum_zero]
        exact hz c e he.symm hneg hdvd
  have hint0 : Integrable (O.indicator fun _ => S) μF :=
    (integrable_indicator_iff hO).mpr (integrableOn_const hOfin)
  have hintE : ∀ j, Integrable ((E j).indicator fun _ => a j) μF := fun j =>
    (integrable_indicator_iff (hEmeas j)).mpr
      (integrableOn_const (measure_ne_top_of_subset Set.sdiff_subset (hBfin _)))
  have hint : ∀ j, Integrable (G j) μF := fun j => by
    rcases j with _ | j
    exacts [hint0, hintE j]
  have hEval : ∀ j, ∫ c, (E j).indicator (fun _ => a j) c ∂μF =
      ((1 - q⁻¹) * μF.real O : ℝ) * l * S * l ^ j := fun j => by
    rw [integral_indicator_const _ (hEmeas j), hEμ, Complex.real_smul]
    simp only [a]
    have hq : (q : ℂ) ^ N j ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq0.ne')
    push_cast
    field_simp
    ring
  have hEnorm : ∀ j, ∫ c, ‖(E j).indicator (fun _ => a j) c‖ ∂μF =
      ((1 - q⁻¹) * μF.real O * ‖l‖ * ‖S‖) * ‖l‖ ^ j := fun j => by
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator_const _ (hEmeas j), hEμ, smul_eq_mul]
    simp only [a, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq0]
    have hq : q ^ N j ≠ 0 := pow_ne_zero _ hq0.ne'
    field_simp
    ring
  have hsumE : Summable fun j => ∫ c, ‖(E j).indicator (fun _ => a j) c‖ ∂μF := by
    simp_rw [hEnorm]
    exact (summable_geometric_of_lt_one (norm_nonneg l) hl).mul_left _
  have hsum : Summable fun j => ∫ c, ‖G j c‖ ∂μF :=
    (summable_nat_add_iff 1).mp hsumE
  have hsumI : Summable fun j => ∫ c, G j c ∂μF :=
    hsum.of_norm_bounded fun j => norm_integral_le_integral_norm _
  have hl1 : (1 : ℂ) - l ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hl
    exact lt_irrefl _ hl
  calc ∫ c, φ c ∂μF = ∫ c, ∑' j, G j c ∂μF := integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∑' j, ∫ c, G j c ∂μF := (integral_tsum_of_summable_integral_norm hint hsum).symm
    _ = ∫ c, G 0 c ∂μF + ∑' j, ∫ c, G (j + 1) c ∂μF := hsumI.tsum_eq_zero_add
    _ = (μF.real O : ℂ) * S + ∑' j, ((1 - q⁻¹) * μF.real O : ℝ) * l * S * l ^ j := by
        rw [show ∫ c, G 0 c ∂μF = (μF.real O : ℂ) * S from by
          rw [show G 0 = O.indicator fun _ => S from rfl, integral_indicator_const _ hO,
            Complex.real_smul]]
        congr 1
        exact tsum_congr hEval
    _ = _ := by
        rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hl, measureReal_def, hqC]
        have hq : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
        push_cast
        field_simp
        ring

end Shell

/-! ### Values of a spherical vector along the rank-one integrand -/

section Values

open GeneralLinear.PositiveSpherical (residueUnit)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {hn : (n : F) ≠ 0} {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

theorem val_mem_integer_of_mem_unitGroup {u : Fˣ} (hu : u ∈ FML.unitGroup F) :
    (u : F) ∈ (ValuativeRel.valuation F).integer := by
  rw [← FML.ord_nonneg_iff_mem_integer, FML.ord_unitGroup F u hu]

theorem inv_val_mem_integer_of_mem_unitGroup {u : Fˣ} (hu : u ∈ FML.unitGroup F) :
    (u : F)⁻¹ ∈ (ValuativeRel.valuation F).integer := by
  rw [← Units.val_inv_eq_inv_val]
  exact val_mem_integer_of_mem_unitGroup (inv_mem hu)

theorem ne_zero_of_ord_eq {z : F} {e : ℤ} (hze : FML.ord F z = e) : z ≠ 0 :=
  (FML.ord_ne_top_iff F).mp (by rw [hze]; exact WithTop.coe_ne_top)

theorem inv_mem_integer_of_ord_eq_neg {z : F} {e : ℤ} (hze : FML.ord F z = e) (he : e < 0) :
    z⁻¹ ∈ (ValuativeRel.valuation F).integer := by
  rw [← FML.ord_nonneg_iff_mem_integer, AddValuation.map_inv, hze, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
    ← WithTop.coe_zero, WithTop.coe_le_coe]
  omega

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- On the valuation ring the rank-one integrand of a spherical vector is its value at `1`. -/
theorem scalarValue_inv_mul_kpTransvectionLift_of_mem_integer
    (hD : IsKPNormalizedIntegralSplitData σ D hn) {f : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology;
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    {g : σ.Extension} (hgK : g ∈ D.lift.range) {z : F}
    (hz : z ∈ (ValuativeRel.valuation F).integer) :
    P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk z) = P.scalarValue hn f 1 := by
  have h := P.scalarValue_mul_of_mem_fixedVectors hn hf 1
    (mul_mem (inv_mem hgK) (hD.kpTransvectionLift_mem hk hz))
  rwa [one_mul] at h

/-- Outside the valuation ring the rank-one integrand of a spherical vector is its value at the
torus factor of the Bruhat decomposition. -/
theorem scalarValue_inv_mul_kpTransvectionLift_eq_torus
    (hD : IsKPNormalizedIntegralSplitData σ D hn) {f : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology;
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    {g : σ.Extension} (hgK : g ∈ D.lift.range) {z : F}
    (hz : z⁻¹ ∈ (ValuativeRel.valuation F).integer) :
    P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk z) =
      P.scalarValue hn f (kpRankOneTorus σ hn hk g z) := by
  have hκ : kpRankOneLower σ hn hk g z ∈ D.lift.range :=
    mul_mem (mul_mem (inv_mem hgK) (hD.kpTransvectionLift_mem hk hz)) hgK
  rw [inv_mul_kpTransvectionLift_eq hn hk g z, P.scalarValue_mul_of_mem_fixedVectors hn hf _ hκ]
  exact P.scalarValue_unipotent_mul hn f (kpUpperUnipotentLift_mem σ D hn _) _

/-- The torus factor at an integral unit lies in the lifted integral subgroup. -/
theorem kpRankOneTorus_mem_of_mem_unitGroup (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {g : σ.Extension} (hgK : g ∈ D.lift.range) {u : Fˣ} (hu : u ∈ FML.unitGroup F) :
    kpRankOneTorus σ hn hk g u ∈ D.lift.range := by
  have h1 := hD.kpTransvectionLift_mem hk (val_mem_integer_of_mem_unitGroup hu)
  have h2 := hD.kpTransvectionLift_mem hk (inv_val_mem_integer_of_mem_unitGroup hu)
  exact mul_mem (mul_mem (inv_mem h2) (mul_mem (inv_mem hgK) h1))
    (inv_mem (mul_mem (mul_mem (inv_mem hgK) h2) hgK))

/-- For a canonical tame datum, a spherical vector vanishes at the torus factor `τ(z)` as soon
as some integral unit pairs nontrivially with `z`. -/
theorem scalarValue_kpRankOneTorus_eq_zero {c : ℤ} (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hP : P.IsCanonicalTame σ D c) {f : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology;
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hunit : ∀ u v : Fˣ, u ∈ FML.unitGroup F → v ∈ FML.unitGroup F → H u v = 1)
    {z u : Fˣ} (hu : u ∈ FML.unitGroup F) (hzu : H u z ≠ 1) :
    P.scalarValue hn f (kpRankOneTorus σ hn hk g z) = 0 := by
  have h1 : (-1 : Fˣ) ∈ FML.unitGroup F := by
    rw [FML.mem_unitGroup_iff_ord_eq_zero, Units.val_neg, Units.val_one, FML.ord_neg, FML.ord_one]
  refine P.scalarValue_eq_zero_of_cocycle_ne hn hD hP hf (projection_kpRankOneTorus hn hk hg z)
    (mulSingle_mem_unitGroup k hu) ?_
  rw [hσ, hσ, torusPairing_kpRankOneDiagonal_mulSingle hk,
    torusPairing_mulSingle_kpRankOneDiagonal hk, hunit _ _ h1 hu, hunit _ _ hu h1, one_zpow,
    mul_one]
  exact fun h => hzu h.symm

/-- For a canonical tame datum, the value of a spherical vector at the torus factor
`τ(π^{-nJ} u)`, `u` an integral unit, is `q^{-nJ} χ_{k k'}(π)^J` times its value at `1`. -/
theorem scalarValue_kpRankOneTorus_pow_mul {c : ℤ} (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {f : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology;
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
    (hgK : g ∈ D.lift.range) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1) (J : ℕ) {u : Fˣ} (hu : u ∈ FML.unitGroup F) :
    P.scalarValue hn f (kpRankOneTorus σ hn hk g ((((π : F) ^ J)⁻¹) ^ n * u)) =
      (((residueUnit F : ℝ≥0) : ℂ) ^ (n * J))⁻¹ *
        ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂˣ) : ℂ) ^ J *
          P.scalarValue hn f 1 := by
  set y : Fˣ := (π ^ J)⁻¹ with hy
  set t : Fin (m + 1) → Fˣ := Pi.mulSingle k' y ^ n with ht
  set b := sectionMap σ (diagonalUnits t) with hb
  have hbp : projection σ b = diagonalUnits t :=
    NormalizedTwoCocycle.Extension.projection_sectionMap σ _
  have hscale := kpRankOneTorus_scale hn hk hg hbp (u : F)
  have htk : t k = 1 := by
    simp only [t, Pi.pow_apply, Pi.mulSingle_eq_of_ne (ne_of_succ hk), one_pow]
  have htk' : t k' = y ^ n := by
    simp only [t, Pi.pow_apply, Pi.mulSingle_eq_same]
  have harg : ((t k : F))⁻¹ * (t k' : F) * (u : F) = (((π : F) ^ J)⁻¹) ^ n * u := by
    rw [htk, htk', hy]
    simp
  rw [harg] at hscale
  rw [hscale]
  have hss : (simpleReflection k k')⁻¹ k' = k := by
    simp [simpleReflection]
  have hconj : g⁻¹ * b * g = sectionMap σ (diagonalUnits (Pi.mulSingle k y ^ n)) := by
    have h := conj_sectionMap_diagonalUnits_mulSingle_pow σ H c n hA hσ hg k' y
    rwa [hss] at h
  let Zk := kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle k y)
  let Zk' := kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle k' y)
  let Z := kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal k k' (π ^ J))
  have hZ : Z = Zk⁻¹ * Zk' := by
    have hd : kpRootDiagonal k k' (π ^ J) = (Pi.mulSingle k y)⁻¹ * Pi.mulSingle k' y := by
      rw [kpRootDiagonal, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.mulSingle_apply,
        MonoidHom.mulSingle_apply, hy, Pi.mulSingle_inv, Pi.mulSingle_inv, inv_inv]
    simp only [Z, Zk, Zk', hd, map_mul, map_inv]
  have hZv : ((Z.val : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) =
      (g⁻¹ * b * g)⁻¹ * b := by
    rw [hZ, hconj]
    rfl
  have hτL : kpRankOneTorus σ hn hk g u ∈ leviPreimage (BlockShape.singletons (m + 1)) σ :=
    mem_leviPreimage_of_projection_eq_diagonalUnits (projection_kpRankOneTorus hn hk hg u)
  have hcomm : kpRankOneTorus σ hn hk g u * b = b * kpRankOneTorus σ hn hk g u :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp Zk'.property ⟨_, hτL⟩)
  have hprod : (g⁻¹ * b * g)⁻¹ * kpRankOneTorus σ hn hk g u * b =
      ((Z.val : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) *
        kpRankOneTorus σ hn hk g u := by
    rw [hZv, mul_assoc, hcomm, ← mul_assoc]
  rw [hprod]
  have hmul := P.scalarValue_mul hn f ⟨Z.val, P.maximal.center_le Z.property⟩
    (kpRankOneTorus σ hn hk g u)
  have h1 : P.scalarValue hn f (kpRankOneTorus σ hn hk g u) = P.scalarValue hn f 1 := by
    have h := P.scalarValue_mul_of_mem_fixedVectors hn hf 1
      (kpRankOneTorus_mem_of_mem_unitGroup hk hD hgK hu)
    rwa [one_mul] at h
  have hχ : P.character ⟨Z.val, P.maximal.center_le Z.property⟩ =
      kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π ^ J := by
    rw [← map_pow]
    rfl
  -- the half modulus
  set lam : Fin (m + 1) → ℤ := Pi.single k 1 - Pi.single k' 1 with hlam
  have hproj : projection σ (Z.val : leviPreimage (BlockShape.singletons (m + 1)) σ).val =
      projection σ ((torusLift σ π lam) ^ (J * n)).val := by
    have hfun : (kpRootDiagonal k k' (π ^ J)) ^ n = (fun a => π ^ lam a) ^ (J * n) := by
      rw [map_pow, kpRootDiagonal_eq_zpow (ne_of_succ hk), ← pow_mul]
    change projection σ (sectionMap σ (diagonalUnits ((kpRootDiagonal k k' (π ^ J)) ^ n))) = _
    rw [NormalizedTwoCocycle.Extension.projection_sectionMap, SubmonoidClass.coe_pow,
      map_pow (projection σ),
      show projection σ (torusLift σ π lam).val = diagonalUnits (fun a => π ^ lam a) from
        projection_torusLift π lam, hfun, map_pow]
  have hδ := kpTorusHalfModulus_eq_of_projection_eq hn (D := D) hproj
  have hδ1 := kpTorusHalfModulus_torusLift_simple hn (σ := σ) (D := D) hk hπ
  have hδ2 : ((kpTorusHalfModulus σ D hn (torusLift σ π lam) : ℝ≥0)) =
      ((residueUnit F : ℝ≥0))⁻¹ := eq_inv_of_mul_eq_one_left hδ1
  have hδZ : (((kpTorusHalfModulus σ D hn
      (⟨Z.val, P.maximal.center_le Z.property⟩ : P.subgroup) : ℝ≥0) : ℝ) : ℂ) =
      (((residueUnit F : ℝ≥0) : ℂ) ^ (n * J))⁻¹ := by
    change (((kpTorusHalfModulus σ D hn Z.val : ℝ≥0) : ℝ) : ℂ) = _
    rw [hδ, map_pow, Units.val_pow_eq_pow_val, hδ2, mul_comm J n]
    push_cast
    rw [inv_pow]
  change P.scalarValue hn f
      (((⟨Z.val, P.maximal.center_le Z.property⟩ : P.subgroup) :
        leviPreimage (BlockShape.singletons (m + 1)) σ) * kpRankOneTorus σ hn hk g u) = _
  rw [hmul, hδZ, hχ, h1, Units.val_pow_eq_pow_val]

/-- The rank-one integral of a spherical vector of a canonical tame datum:
`∫_F S_f(g⁻¹ x̃(z)) dz = m (1 - q⁻¹ λ) / (1 - λ) S_f(1)` with `λ = χ_{k k'}(π)` and `m` the mass of
the valuation ring. -/
theorem integral_scalarValue_inv_mul_kpTransvectionLift {c : ℤ}
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hP : P.IsCanonicalTame σ D c)
    {f : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology;
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
    (hgK : g ∈ D.lift.range) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hunit : ∀ u v : Fˣ, u ∈ FML.unitGroup F → v ∈ FML.unitGroup F → H u v = 1)
    (htest : ∀ (a : Fˣ) (e : ℤ), FML.ord F (a : F) = e → ¬ (n : ℤ) ∣ e →
      ∃ u ∈ FML.unitGroup F, H u a ≠ 1)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hl : ‖((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂˣ) : ℂ)‖ < 1)
    [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure] :
    ∫ z, P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk z) ∂μF =
      ((μF ((ValuativeRel.valuation F).integer : Set F)).toReal : ℂ) *
        ((1 - ((residueUnit F : ℝ≥0) : ℂ)⁻¹ *
            ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂˣ) : ℂ)) /
          (1 - ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂˣ) : ℂ))) *
        P.scalarValue hn f 1 := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  refine integral_eq_of_shell hπ μF hnpos _ _ _ hl ?_ ?_ ?_
  · intro z hz
    exact P.scalarValue_inv_mul_kpTransvectionLift_of_mem_integer hk hD hf hgK
      ((FML.ord_nonneg_iff_mem_integer F z).mp hz)
  · intro z e hze he hnd
    have hz0 := ne_zero_of_ord_eq hze
    obtain ⟨u, hu, hne⟩ := htest (Units.mk0 z hz0) e hze hnd
    rw [P.scalarValue_inv_mul_kpTransvectionLift_eq_torus hk hD hf hgK
      (inv_mem_integer_of_ord_eq_neg hze he)]
    have h := P.scalarValue_kpRankOneTorus_eq_zero hk hD hP hf hg H hσ hunit hu hne
    rw [Units.val_mk0] at h
    exact h
  · intro z j hzj
    have hneg : -((n * (j + 1) : ℕ) : ℤ) < 0 := by
      have : 0 < n * (j + 1) := Nat.mul_pos hnpos (Nat.succ_pos j)
      omega
    have hz0 := ne_zero_of_ord_eq hzj
    set u : Fˣ := Units.mk0 z hz0 * (π ^ (j + 1)) ^ n with hudef
    have huF : (u : F) = z * ((π : F) ^ (j + 1)) ^ n := by
      simp only [hudef, Units.val_mul, Units.val_mk0, Units.val_pow_eq_pow_val]
    have hu : u ∈ FML.unitGroup F := by
      rw [FML.mem_unitGroup_iff_ord_eq_zero F, huF, FML.ord_mul, ← pow_mul, (FML.ord F).map_pow,
        hπ, hzj, nsmul_one, ← WithTop.coe_natCast, ← WithTop.coe_add, ← WithTop.coe_zero,
        WithTop.coe_inj]
      push_cast
      ring
    have hzu : z = (((π : F) ^ (j + 1))⁻¹) ^ n * u := by
      have hπ0 : ((π : F) ^ (j + 1)) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ π.ne_zero)
      rw [huF, inv_pow, mul_comm, mul_assoc, mul_inv_cancel₀ hπ0, mul_one]
    rw [P.scalarValue_inv_mul_kpTransvectionLift_eq_torus hk hD hf hgK
      (inv_mem_integer_of_ord_eq_neg hzj hneg), hzu,
      P.scalarValue_kpRankOneTorus_pow_mul hk hD hf hg hgK H hA hσ hπ (j + 1) hu]

include hk in
/-- The standard intertwiner of a lift of a simple reflection in the lifted integral subgroup,
on a spherical vector of a canonical tame datum: its value at `1` is
`m (1 - q⁻¹ λ) / (1 - λ)` times the value of the vector at `1`, with `λ = χ_{k k'}(π)` and `m` the
mass of the valuation ring. -/
theorem scalarValue_one_of_hasKPIntertwiningIntegral_simple {c : ℤ}
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hP : P.IsCanonicalTame σ D c)
    {f : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology;
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
    (hgK : g ∈ D.lift.range) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hunit : ∀ u v : Fˣ, u ∈ FML.unitGroup F → v ∈ FML.unitGroup F → H u v = 1)
    (htest : ∀ (a : Fˣ) (e : ℤ), FML.ord F (a : F) = e → ¬ (n : ℤ) ∣ e →
      ∃ u ∈ FML.unitGroup F, H u a ≠ 1)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hl : ‖((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂˣ) : ℂ)‖ < 1)
    (μF : @Measure F (borel F)) (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : IsKPIntertwiningHaarMeasure σ D hn μF (simpleReflection k k') g μ)
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg μ I) :
    (P.weylTwist hg).scalarValue hn (I f) 1 =
      ((μF (FML.ringOfIntegers F : Set F)).toReal : ℂ) *
        ((1 - ((residueUnit F : ℝ≥0) : ℂ)⁻¹ *
            ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂˣ) : ℂ)) /
          (1 - ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂˣ) : ℂ))) *
        P.scalarValue hn f 1 := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : μF.IsAddHaarMeasure := hF
  obtain rfl := eq_kpInversionMeasure hg μF μ hμ
  have hp : MeasurePreserving (@MeasurableEquiv.funUnique _ F (simpleRootUnique hk) _)
      (Measure.pi fun _ : InversionRoot (simpleReflection k k') => μF) μF := by
    let _ := simpleRootUnique hk
    convert measurePreserving_funUnique μF (InversionRoot (simpleReflection k k'))
  let φ : F → ℂ := fun z => P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk z)
  have hfun : (fun X => P.scalarValue hn f
      (g⁻¹ * (⟨kpInversionLift σ hn (simpleReflection k k') X, kpInversionLift_mem hg X⟩ :
        kpIntertwiningSubgroup σ D hn g).val * 1)) =
      φ ∘ (@MeasurableEquiv.funUnique _ F (simpleRootUnique hk) _) := by
    funext X
    change P.scalarValue hn f (g⁻¹ * kpInversionLift σ hn (simpleReflection k k') X * 1) =
      P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk (X (simpleRootUnique hk).default))
    rw [kpInversionLift_simpleReflection hn hk X, mul_one]
  rw [(hI f 1).2, integral_kpInversionMeasure hg μF, hfun]
  refine (hp.integral_comp' φ).trans ?_
  exact P.integral_scalarValue_inv_mul_kpTransvectionLift hk hD hP hf hg hgK H hA hσ hunit htest
    hπ hl μF

end KPPrincipalSeriesCharacter

end Values

end Langlands.KazhdanPatterson
