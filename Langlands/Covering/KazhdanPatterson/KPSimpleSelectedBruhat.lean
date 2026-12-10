import Langlands.Covering.GenuineBorelSimpleRootLift
import Langlands.Covering.KazhdanPatterson.KPAdelicSignedWeyl
import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerHolomorphyProof
import Langlands.Covering.KazhdanPatterson.KPSimpleSignedBruhat
import Langlands.Covering.KazhdanPatterson.KPUnipotentLocalFamily
import Langlands.Group.GL.MirabolicTailConullProof

/-! # The simple Bruhat chart at a finite set of adelic places -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter KTheory Langlands.Global NumberField
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.GeneralLinear hiding transvectionUnit
open Langlands.Covering.GenuineAutomorphic
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

variable {K A : Type u} [Field K] [NumberField K] [CommGroup A] {n r : ℕ} [NeZero n]

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "L" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r

variable (D : RestrictedProductCocycleData
  (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

private theorem kpAdelicGLEval_transvection {i j : Fin r} (hij : i ≠ j) (v : V) (t : Adeles K) :
    kpAdelicGLEval r v (transvectionUnit hij t) = transvectionUnit hij (kpAdeleEval v t) := by
  apply Units.ext
  ext a b
  rw [kpAdelicGLEval_apply_val]
  change kpAdeleEval v ((transvectionUnit hij t).val a b) =
    (transvectionUnit hij (kpAdeleEval v t)).val a b
  simp only [coe_transvectionUnit, Matrix.transvection, Matrix.add_apply, map_add,
    Matrix.one_apply, Matrix.single_apply]
  congr 1 <;> split <;> simp

private def rootFamilySection (x : Πʳ v : V, [GeneralLinear r (F v), L v]) :
    D.RestrictedLocalCovers :=
  ⟨fun v : V => sectionMap (D.localCocycle v) (x v),
    x.eventually.mono fun v hv => (D.mem_liftedLevel_iff v _).mpr ⟨rfl, hv⟩⟩

private theorem projection_coverMap_rootFamilySection
    (x : Πʳ v : V, [GeneralLinear r (F v), L v]) :
    p (D.coverMap (rootFamilySection D x)) = kpNumberFieldAdelicLinearHomeomorph n r x := by
  rw [kpNumberFieldAdelicProjection_apply]
  congr 1

private def rootFamily {i j : Fin r} (hij : i ≠ j) (t : Adeles K) : D.RestrictedLocalCovers :=
  rootFamilySection D ((kpNumberFieldAdelicLinearHomeomorph n r).symm
    (transvectionUnit hij (algebraMap K (Adeles K) ((n : K)⁻¹) * t))) ^ n

private theorem coverMap_rootFamily (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) (t : Adeles K) :
    D.coverMap (rootFamily D hij t) = kpAdelicTransvectionLift D hij t := by
  rw [rootFamily, map_pow, kpAdelicTransvectionLift, ← kpAdelicPowerOfLift_eq D hA,
    projection_coverMap_rootFamilySection, ContinuousMulEquiv.apply_symm_apply]

private theorem rootFamily_apply {i j : Fin r} (hij : i ≠ j) (t : Adeles K) (v : V) :
    rootFamily D hij t v = kpLocalPowerRootLift (D.localCocycle v) n hij (kpAdeleEval v t) := by
  rw [rootFamily, ← RestrictedProduct.evalMonoidHom_apply, map_pow]
  change sectionMap (D.localCocycle v) (((kpNumberFieldAdelicLinearHomeomorph n r).symm
    (transvectionUnit hij (algebraMap K (Adeles K) ((n : K)⁻¹) * t))) v) ^ n = _
  rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply, kpAdelicGLEval_transvection,
    kpLocalPowerRootLift, map_mul]
  have hc : kpAdeleEval v (algebraMap K (Adeles K) ((n : K)⁻¹)) = (n : F v)⁻¹ := by
    change ((kpAdeleEval v).comp (algebraMap K (Adeles K))) ((n : K)⁻¹) = _
    rw [map_inv₀, map_natCast]
  rw [hc]

/-- The inversion coordinates of an adjacent transposition have exactly one index. -/
@[instance_reducible]
def kpAdjacentInversionUnique {i j : Fin r} (hij : i.val + 1 = j.val) :
    Unique (permutationInversions r (Equiv.swap i j)⁻¹) where
  default := ⟨(i, j), by
    rw [Equiv.swap_inv, permutationInversions_adjacentSwap hij, Finset.mem_singleton]⟩
  uniq := by
    rintro ⟨a, ha⟩
    apply Subtype.ext
    change a = (i, j)
    rwa [Equiv.swap_inv, permutationInversions_adjacentSwap hij, Finset.mem_singleton] at ha

private theorem weylInversionMatrix_adjacent {i j : Fin r} (hij : i.val + 1 = j.val)
    (Y : permutationInversions r (Equiv.swap i j)⁻¹ → Adeles K) :
    weylInversionMatrix (Equiv.swap i j) Y =
      Matrix.single i j (Y (kpAdjacentInversionUnique hij).default) := by
  ext a b
  have hmem : (a, b) ∈ permutationInversions r (Equiv.swap i j)⁻¹ ↔ a = i ∧ b = j := by
    rw [Equiv.swap_inv, permutationInversions_adjacentSwap hij, Finset.mem_singleton, Prod.mk.injEq]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    rw [weylInversionMatrix, Matrix.of_apply, dite_eq_left (hmem.mpr ⟨rfl, rfl⟩),
      Matrix.single_apply, ite_eq_left (And.intro rfl rfl)]
    rfl
  · have h' : ¬ (i = a ∧ j = b) := fun hab => h ⟨hab.1.symm, hab.2.symm⟩
    rw [weylInversionMatrix, Matrix.of_apply, dite_eq_right (hmem.not.mpr h),
      Matrix.single_apply, ite_eq_right h']

private theorem borelMatrixUpperUnipotent_single {i j : Fin r} (hij : i < j) (t : Adeles K) :
    (borelMatrixUpperUnipotent (Matrix.single i j t)).val = transvectionUnit hij.ne t := by
  apply Units.ext
  ext a b
  rw [coe_transvectionUnit, Matrix.transvection, Matrix.add_apply]
  by_cases hab : a < b
  · rw [Matrix.one_apply_ne hab.ne, zero_add]
    exact unitriangularEntryEquiv_symm_apply_upper _ hab
  · have hneq : ¬ (i = a ∧ j = b) := fun h => hab (h.1 ▸ h.2 ▸ hij)
    rw [Matrix.single_apply, ite_eq_right hneq, add_zero]
    by_cases h : a = b
    · subst b
      rw [Matrix.one_apply_eq]
      exact (borelMatrixUpperUnipotent (Matrix.single i j t)).property.2 a
    · rw [Matrix.one_apply_ne h]
      exact (borelMatrixUpperUnipotent (Matrix.single i j t)).property.1
        (lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm h))

section Borel

variable [TopologicalSpace D.cocycle.Extension] {σ : RationalGL K r →* D.cocycle.Extension}

private def borelSingleRootHom (U : UnipotentLiftFamily p σ)
    (i j : Fin r) : Multiplicative (Adeles K) →* E where
  toFun t := borelUnipotentLift U (Matrix.single i j t.toAdd)
  map_one' := by
    change borelUnipotentLift U (Matrix.single i j (0 : Adeles K)) = 1
    rw [Matrix.single_zero, borelUnipotentLift_eq_borelColumnLift U (j₀ := j)
      (fun a b _ => Matrix.zero_apply a b)]
    exact borelColumnLift_eq_one U fun a => Matrix.zero_apply a j
  map_mul' t s := by
    change borelUnipotentLift U (Matrix.single i j (t.toAdd + s.toAdd)) = _
    rw [Matrix.single_add]
    exact borelUnipotentLift_add_of_column U (j₀ := j)
      (fun a b hb => by simp [Ne.symm hb])
      (fun a b hb => by simp [Ne.symm hb])

/-- In the upper root group, the compatible column lift is the canonical power lift. -/
theorem borelUnipotentLift_single_eq_kpAdelicTransvectionLift
    (U : UnipotentLiftFamily p σ) (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i < j) (t : Adeles K) :
    borelUnipotentLift U (Matrix.single i j t) = kpAdelicTransvectionLift D hij.ne t := by
  let d := algebraMap K (Adeles K) ((n : K)⁻¹) * t
  have hd : n • d = t := by
    rw [nsmul_eq_mul, ← map_natCast (algebraMap K (Adeles K)), show d = _ from rfl, ← mul_assoc,
      ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), map_one, one_mul]
  rw [kpAdelicTransvectionLift, ← borelMatrixUpperUnipotent_single hij d,
    ← map_borelUnipotentLift U, kpAdelicPowerOfLift_eq D hA]
  change borelSingleRootHom D U i j (Multiplicative.ofAdd t) =
    (borelSingleRootHom D U i j (Multiplicative.ofAdd d)) ^ n
  rw [← map_pow]
  exact congrArg (borelSingleRootHom D U i j) hd.symm

end Borel

/-- A restricted representative of the signed Weyl word followed by the upper root lift. -/
theorem exists_kpAdelicSignedWeyl_mul_root_family (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) (t : Adeles K) :
    ∃ x : D.RestrictedLocalCovers,
      D.coverMap x = kpAdelicWeylRootLift D hij (-1) * kpAdelicTransvectionLift D hij t ∧
      ∀ v : V, x v = kpLocalWeylRootLift (D.localCocycle v) n hij (-1) *
        kpLocalPowerRootLift (D.localCocycle v) n hij (kpAdeleEval v t) := by
  obtain ⟨w, hw, hwv⟩ := exists_kpAdelicWeylRootLift_family D hA hij (-1)
  refine ⟨w * rootFamily D hij t, by rw [map_mul, hw, coverMap_rootFamily D hA], ?_⟩
  intro v
  change w v * rootFamily D hij t v = _
  have hwv' : w v = kpLocalWeylRootLift (D.localCocycle v) n hij
      (Units.map (kpAdeleEval v).toMonoidHom (-1 : Ideles K)) := hwv v
  have hneg : Units.map (kpAdeleEval v).toMonoidHom (-1 : Ideles K) = -1 :=
    Units.map_neg_one (kpAdeleEval v)
  rw [hwv', rootFamily_apply, hneg]

omit [NeZero n] in
private theorem inv_degree_mem_integral (v : V) (hv : v ∈ kpNumberFieldTamePlaces n) :
    (n : F v)⁻¹ ∈ O v := by
  rcases v with v | w
  · let Q := (HeightOneSpectrum.adicAbv K v).Completion
    have hv' : HeightOneSpectrum.adicAbv K v (n : K) = 1 := hv
    apply (mem_kpNumberFieldIntegralRings_iff_norm v _).mpr
    change ‖(n : Q)⁻¹‖ ≤ 1
    rw [norm_inv, ← map_natCast (algebraMap K Q) n, norm_algebraMap_finitePlaceCompletion,
      hv', inv_one]
  · exact False.elim hv

omit [NeZero n] in
private theorem transvection_mem_level (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    {i j : Fin r} (hij : i ≠ j) {t : F v} (ht : t ∈ O v) :
    transvectionUnit hij t ∈ L v := by
  rw [adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup]
  have hentry (x : F v) (hx : x ∈ O v) (a b : Fin r) :
      (transvectionUnit hij x).val a b ∈ O v := by
    rw [coe_transvectionUnit, Matrix.transvection, Matrix.add_apply]
    apply Subring.add_mem
    · rw [Matrix.one_apply]
      split
      · exact (O v).one_mem
      · exact (O v).zero_mem
    · rw [Matrix.single_apply]
      split
      · exact hx
      · exact (O v).zero_mem
  have htrans (x : F v) : transvectionUnit hij x = GeneralLinear.transvectionUnit i j hij x :=
    Units.ext rfl
  refine ⟨hentry t ht, ?_⟩
  rw [htrans t, inv_transvectionUnit, ← htrans]
  exact hentry (-t) ((O v).neg_mem ht)

omit [NeZero n] in
private theorem root_mem_liftedLevel (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    {i j : Fin r} (hij : i ≠ j) {t : F v} (ht : t ∈ O v) :
    kpLocalPowerRootLift (D.localCocycle v) n hij t ∈ D.liftedLevel v := by
  unfold kpLocalPowerRootLift
  apply Subgroup.pow_mem
  exact (D.mem_liftedLevel_iff v _).mpr ⟨rfl,
    transvection_mem_level v hv hij ((O v).mul_mem (inv_degree_mem_integral v hv) ht)⟩

omit [NeZero n] in
private theorem signedWeyl_mul_root_mem_liftedLevel (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    {i j : Fin r} (hij : i ≠ j) {t : F v} (ht : t ∈ O v) :
    kpLocalWeylRootLift (D.localCocycle v) n hij (-1) *
      kpLocalPowerRootLift (D.localCocycle v) n hij t ∈ D.liftedLevel v := by
  have hneg : ((-1 : (F v)ˣ) : F v) ∈ O v := (O v).neg_mem (O v).one_mem
  have hpos : -(((-1 : (F v)ˣ)⁻¹ : (F v)ˣ) : F v) ∈ O v := by simp
  exact mul_mem (mul_mem (root_mem_liftedLevel D v hv hij hneg)
    (mul_mem (root_mem_liftedLevel D v hv hij.symm hpos) (root_mem_liftedLevel D v hv hij hneg)))
    (root_mem_liftedLevel D v hv hij ht)

private theorem degree_ne_zero (v : V) : (n : F v) ≠ 0 := by
  rw [← map_natCast (algebraMap K (F v))]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))

omit [NeZero n] in
private theorem rootLift_zero {i j : Fin r} (hij : i ≠ j) (v : V) :
    kpLocalPowerRootLift (D.localCocycle v) n hij 0 = 1 := by
  have hz : transvectionUnit (R := F v) hij 0 = 1 :=
    Units.ext (Matrix.transvection_zero i j)
  rw [kpLocalPowerRootLift, mul_zero, hz]
  exact one_pow n

private theorem corootLift_one (hA : ∀ a : A, a ^ n = 1) {i j : Fin r} (hij : i ≠ j) (v : V) :
    kpLocalCorootLift (D.localCocycle v) n hij 1 = 1 := by
  have h := kpLocalWeylRootLift_inv_mul (D.localCocycle v) hA (degree_ne_zero (K := K) (n := n) v)
    hij (1 : (F v)ˣ)
  rw [inv_mul_cancel, inv_one] at h
  exact h.symm

private def selectedBruhatAt {i j : Fin r} (hij : i ≠ j) (S : Finset V) (T : Set V)
    (x : ∀ v : S, F v.1) (v : V) : (D.localCocycle v).Extension := by
  classical
  exact if hv : v ∈ S then
    if v ∈ T then kpLocalPowerRootLift (D.localCocycle v) n hij.symm (x ⟨v, hv⟩)
    else kpLocalWeylRootLift (D.localCocycle v) n hij (-1) *
      kpLocalPowerRootLift (D.localCocycle v) n hij (x ⟨v, hv⟩)
  else 1

private def selectedBruhatFamily {i j : Fin r} (hij : i ≠ j) (S : Finset V) (T : Set V)
    (x : ∀ v : S, F v.1) : D.RestrictedLocalCovers := by
  have hS : ∀ᶠ v : V in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  refine ⟨selectedBruhatAt D hij S T x, hS.mono fun v hv => ?_⟩
  change selectedBruhatAt D hij S T x v ∈ D.liftedLevel v
  rw [selectedBruhatAt, dite_eq_right hv]
  exact (D.liftedLevel v).one_mem

/-- In the selected coordinates, use the lower root at the places of `T` and the signed
Weyl word times the upper root at the other places. The argument at a place of `T` is
the inverse of its original root coordinate. -/
def kpSimpleSelectedBruhatRemainder {i j : Fin r} (hij : i ≠ j) (S : Finset V) (T : Set V)
    (x : ∀ v : S, F v.1) : E :=
  D.coverMap (selectedBruhatFamily D hij S T x)

omit [NeZero n] in
theorem kpSimpleSelectedBruhatRemainder_zero {i j : Fin r} (hij : i ≠ j) (S : Finset V) :
    kpSimpleSelectedBruhatRemainder D hij S (S : Set V) 0 = 1 := by
  rw [kpSimpleSelectedBruhatRemainder, ← map_one D.coverMap]
  apply congrArg D.coverMap
  apply RestrictedProduct.ext
  intro v
  change selectedBruhatAt D hij S (S : Set V) 0 v = 1
  by_cases hv : v ∈ S
  · simp only [selectedBruhatAt, dite_eq_left hv, ite_eq_left (show v ∈ (S : Set V) from hv),
      Pi.zero_apply, rootLift_zero]
  · simp only [selectedBruhatAt, dite_eq_right hv]

section Topology

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

omit [NeZero n] in
private theorem continuous_localPowerRootLift (hA : ∀ a : A, a ^ n = 1) (v : V)
    (hπ : IsLocalHomeomorph (projection (D.localCocycle v))) {i j : Fin r} (hij : i ≠ j) :
    Continuous (kpLocalPowerRootLift (D.localCocycle v) n hij) := by
  let τ := D.localCocycle v
  let P (g : GeneralLinear r (F v)) : τ.Extension := sectionMap τ g ^ n
  have hq : IsOpenQuotientMap (projection τ) :=
    ⟨NormalizedTwoCocycle.Extension.projection_surjective τ, hπ.continuous, hπ.isOpenMap⟩
  have he (x : τ.Extension) : P (projection τ x) = x ^ n :=
    pow_eq_of_map_eq_of_central_kernel n (projection τ) τ.ker_projection_le_center
      (τ.ker_projection_pow n hA) (projection_sectionMap τ _)
  have hp : Continuous P := by
    apply hq.continuous_comp_iff.mp
    rw [show P ∘ projection τ = (fun x : τ.Extension => x ^ n) from funext he]
    exact continuous_id.pow n
  have htrans : Continuous (transvectionUnit (R := F v) hij) := by
    convert GeneralLinear.continuous_transvectionUnit (K := F v) i j hij using 1
    funext x
    exact Units.ext rfl
  exact hp.comp (htrans.comp (continuous_const.mul continuous_id))

omit [NeZero n] in
/-- The remainder extends continuously to zero in each inverse coordinate. -/
theorem continuous_kpSimpleSelectedBruhatRemainder (hA : ∀ a : A, a ^ n = 1)
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    {i j : Fin r} (hij : i ≠ j) (S : Finset V) (T : Set V) :
    letI := D.adelicTopology
    Continuous (kpSimpleSelectedBruhatRemainder D hij S T) := by
  let := D.adelicTopology
  let f (x : ∀ v : S, F v.1) :
      Πʳ v : V, [(D.localCocycle v).Extension, D.liftedLevel v]_[𝓟 (S : Set V)ᶜ] :=
    ⟨selectedBruhatAt D hij S T x, eventually_principal.mpr fun v hv => by
      simp only [selectedBruhatAt, dite_eq_right (show v ∉ S from hv)]
      exact (D.liftedLevel v).one_mem⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr (continuous_pi fun v => by
    change Continuous (fun x => selectedBruhatAt D hij S T x v)
    by_cases hv : v ∈ S
    · by_cases ht : v ∈ T
      · simp only [selectedBruhatAt, dite_eq_left hv, ite_eq_left ht]
        exact (continuous_localPowerRootLift D hA v (hπ v) hij.symm).comp (continuous_apply _)
      · simp only [selectedBruhatAt, dite_eq_left hv, ite_eq_right ht]
        exact continuous_const.mul
          ((continuous_localPowerRootLift D hA v (hπ v) hij).comp (continuous_apply _))
    · simp only [selectedBruhatAt, dite_eq_right hv]
      exact continuous_const)
  have hS : cofinite ≤ 𝓟 (S : Set V)ᶜ := le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
  exact (D.coverMap_isOpenQuotientMap hOpen).continuous.comp
    ((RestrictedProduct.continuous_inclusion hS).comp hf)

end Topology

/-- Invert the root coordinate at the places where the open Bruhat chart is used. -/
def kpSimpleSelectedBruhatCoordinates (S : Finset V) (T : Set V) (t : Adeles K) :
    ∀ v : S, F v.1 := by
  classical
  exact fun v => if v.1 ∈ T then (kpAdeleEval v.1 t)⁻¹ else kpAdeleEval v.1 t

/-- At the places of `T`, the signed Weyl word followed by the upper root lift
is a product of an upper root lift, the canonical coroot of the inverse
coordinate, and a lower root lift. The selected remainder retains the original
word at the other places of `S`. Integral coordinates at tame places outside
`S` contribute an element of the lifted level away from `S`. -/
def KPSimpleSelectedBruhatStatement : Prop :=
  (∀ a : A, a ^ n = 1) → ∀ {i j : Fin r} (hij : i ≠ j) (S : Finset V),
    (∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n) →
    ∀ (T : Set V), T ⊆ (S : Set V) →
    ∀ (t : Adeles K), (∀ v ∉ S, kpAdeleEval v t ∈ O v) →
    ∀ (a : Ideles K),
    (∀ v ∈ T, kpAdeleEval v (a : Adeles K) = (kpAdeleEval v t)⁻¹) →
    (∀ v ∉ T, kpAdeleEval v (a : Adeles K) = 1) →
    ∃ k ∈ D.liftedLevelAway (S : Set V),
      kpAdelicWeylRootLift D hij (-1) * kpAdelicTransvectionLift D hij t =
        kpAdelicTransvectionLift D hij (-(kpPlaceSetIdempotent T * (a : Adeles K))) *
          kpAdelicCorootLift D hij a *
          kpSimpleSelectedBruhatRemainder D hij S T (kpSimpleSelectedBruhatCoordinates S T t) * k

theorem kpSimpleSelectedBruhat : KPSimpleSelectedBruhatStatement D := by
  intro hA i j hij S hS T hT t ht a haTail haOff
  obtain ⟨x, hx, hxv⟩ := exists_kpAdelicSignedWeyl_mul_root_family D hA hij t
  obtain ⟨c, hc, hcv⟩ := exists_kpAdelicCorootLift_family D hA hij a
  let u := -(kpPlaceSetIdempotent T * (a : Adeles K))
  have hcv' (v : V) :
      c v = kpLocalCorootLift (D.localCocycle v) n hij (Units.map (kpAdeleEval v).toMonoidHom a) :=
    hcv v
  have huTail (v : V) (hv : v ∈ T) : kpAdeleEval v u = -(kpAdeleEval v t)⁻¹ := by
    rw [show u = _ from rfl, map_neg, map_mul, kpAdeleEval_kpPlaceSetIdempotent_of_mem hv,
      one_mul, haTail v hv]
  have huOff (v : V) (hv : v ∉ T) : kpAdeleEval v u = 0 := by
    rw [show u = _ from rfl, map_neg, map_mul, kpAdeleEval_kpPlaceSetIdempotent_of_notMem hv,
      zero_mul, neg_zero]
  have hcOff (v : V) (hv : v ∉ T) : c v = 1 := by
    rw [hcv', show Units.map (kpAdeleEval v).toMonoidHom a = 1 from Units.ext (haOff v hv),
      corootLift_one D hA]
  have hfac : D.restrictIn (S : Set V) x = rootFamily D hij u * c *
      selectedBruhatFamily D hij S T (kpSimpleSelectedBruhatCoordinates S T t) := by
    apply RestrictedProduct.ext
    intro v
    change D.restrictIn (S : Set V) x v =
      rootFamily D hij u v * c v * selectedBruhatAt D hij S T (kpSimpleSelectedBruhatCoordinates S T t) v
    rw [rootFamily_apply]
    by_cases hv : v ∈ S
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem x (show v ∈ (S : Set V) from hv),
        hxv, selectedBruhatAt, dite_eq_left hv]
      by_cases hvT : v ∈ T
      · let aᵥ := Units.map (kpAdeleEval v).toMonoidHom a
        have haᵥ : (aᵥ : F v) = (kpAdeleEval v t)⁻¹ := haTail v hvT
        have htᵥ : kpAdeleEval v t ≠ 0 := by
          intro h
          rw [h, inv_zero] at haᵥ
          exact aᵥ.ne_zero haᵥ
        let tᵥ := Units.mk0 (kpAdeleEval v t) htᵥ
        have hae : Units.map (kpAdeleEval v).toMonoidHom a = tᵥ⁻¹ := Units.ext haᵥ
        rw [ite_eq_left hvT, kpSimpleSelectedBruhatCoordinates, ite_eq_left hvT, huTail v hvT,
          hcv', hae]
        exact kpLocalSimpleSignedBruhat (D.localCocycle v) hA (degree_ne_zero (n := n) v) hij tᵥ
      · rw [ite_eq_right hvT, kpSimpleSelectedBruhatCoordinates, ite_eq_right hvT,
          huOff v hvT, hcOff v hvT, rootLift_zero, one_mul, one_mul]
    · have hvT : v ∉ T := fun h => hv (hT h)
      rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem x (show v ∉ (S : Set V) from hv),
        selectedBruhatAt, dite_eq_right hv, huOff v hvT, hcOff v hvT, rootLift_zero, mul_one, mul_one]
  let k := D.restrictIn (S : Set V)ᶜ x
  refine ⟨D.coverMap k, D.mem_liftedLevelAway_iff.mpr ⟨k, ?_, ?_, rfl⟩, ?_⟩
  · intro v
    by_cases hv : v ∈ S
    · rw [show k = _ from rfl, RestrictedProductCocycleData.restrictIn_apply_of_notMem x
        (Set.notMem_compl_iff.mpr (show v ∈ (S : Set V) from hv))]
      exact (D.liftedLevel v).one_mem
    · rw [show k = _ from rfl,
        RestrictedProductCocycleData.restrictIn_apply_of_mem x (Set.mem_compl hv), hxv]
      exact signedWeyl_mul_root_mem_liftedLevel D v (hS v hv) hij (ht v hv)
  · intro v hv
    exact RestrictedProductCocycleData.restrictIn_apply_of_notMem x (Set.notMem_compl_iff.mpr hv)
  · rw [← hx, ← D.coverMap_restrictIn_mul_restrictIn_compl (S : Set V) x, hfac, map_mul, map_mul,
      coverMap_rootFamily D hA, hc, kpSimpleSelectedBruhatRemainder]

section TameSlice

open scoped Classical

omit [NeZero n] in
/-- The embedding of a local lifted level at a place outside the selected set
belongs to the complementary adelic lifted level. -/
theorem kpLocalEmbedding_mem_liftedLevelAway (S : Finset V) {q : V} (hq : q ∉ S)
    {z : (D.localCocycle q).Extension} (hz : z ∈ D.liftedLevel q) :
    D.localEmbedding q z ∈ D.liftedLevelAway (S : Set V) := by
  classical
  refine D.mem_liftedLevelAway_iff.mpr ⟨RestrictedProduct.mulSingle D.liftedLevel q z, ?_, ?_, rfl⟩
  · intro j
    by_cases hj : j = q
    · subst j
      rwa [RestrictedProduct.mulSingle_eq_same]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]
      exact one_mem _
  · intro j hj
    exact RestrictedProduct.mulSingle_eq_of_ne _ _ (fun h => hq (h ▸ hj))

omit [NeZero n] in
/-- The coroot word of an integral unit is in the lifted tame level. -/
theorem kpSimpleLocalCorootLift_mem_liftedLevel (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    {i j : Fin r} (hij : i ≠ j) (a : (F v)ˣ) (ha : a ∈ (O v).toSubmonoid.units) :
    kpLocalCorootLift (D.localCocycle v) n hij a ∈ D.liftedLevel v := by
  have hw (b : (F v)ˣ) (hb : b ∈ (O v).toSubmonoid.units) :
      kpLocalWeylRootLift (D.localCocycle v) n hij b ∈ D.liftedLevel v :=
    mul_mem (root_mem_liftedLevel D v hv hij hb.1)
      (mul_mem (root_mem_liftedLevel D v hv hij.symm ((O v).neg_mem hb.2))
        (root_mem_liftedLevel D v hv hij hb.1))
  exact mul_mem (hw a ha) (hw (-1) ⟨(O v).neg_mem (O v).one_mem, by simp⟩)

omit [NeZero n] in
/-- The remainder supported on the selected set commutes with any lift from a
place outside that set. -/
theorem kpSimpleSelectedBruhatRemainder_commute_localEmbedding
    {i j : Fin r} (hij : i ≠ j) (S : Finset V) (T : Set V)
    (x : ∀ v : S, F v.1) {q : V} (hq : q ∉ S) (z : (D.localCocycle q).Extension) :
    Commute (D.localEmbedding q z) (kpSimpleSelectedBruhatRemainder D hij S T x) := by
  classical
  change Commute (D.coverMap (RestrictedProduct.mulSingle D.liftedLevel q z))
    (D.coverMap (selectedBruhatFamily D hij S T x))
  refine Commute.map ?_ D.coverMap
  apply RestrictedProduct.ext
  intro v
  change RestrictedProduct.mulSingle D.liftedLevel q z v * selectedBruhatAt D hij S T x v =
    selectedBruhatAt D hij S T x v * RestrictedProduct.mulSingle D.liftedLevel q z v
  by_cases hv : v = q
  · subst v
    simp [selectedBruhatAt, hq]
  · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hv]

omit [NeZero n] in
/-- Inserting a tame place in the inverted chart appends a lower root lift at
the inverse coordinate. If that coordinate is integral, the new factor is in
the lifted level away from the original selected set. -/
theorem kpSimpleSelectedBruhatRemainder_insert_integral
    {i j : Fin r} (hij : i ≠ j) (S : Finset V) {q : V} (hq : q ∉ S)
    (hqTame : q ∈ kpNumberFieldTamePlaces n) (t t₀ : Adeles K)
    (ht : ∀ v ∈ S, kpAdeleEval v t = kpAdeleEval v t₀)
    (hInv : (kpAdeleEval q t)⁻¹ ∈ O q) :
    ∃ k ∈ D.liftedLevelAway (S : Set V),
      kpSimpleSelectedBruhatRemainder D hij (insert q S) {q}
        (kpSimpleSelectedBruhatCoordinates (insert q S) {q} t) =
      kpSimpleSelectedBruhatRemainder D hij S ∅ (kpSimpleSelectedBruhatCoordinates S ∅ t₀) * k := by
  classical
  let z := kpLocalPowerRootLift (D.localCocycle q) n hij.symm (kpAdeleEval q t)⁻¹
  refine ⟨D.localEmbedding q z, kpLocalEmbedding_mem_liftedLevelAway D S hq
    (root_mem_liftedLevel D q hqTame hij.symm hInv), ?_⟩
  change D.coverMap (selectedBruhatFamily D hij (insert q S) {q}
        (kpSimpleSelectedBruhatCoordinates (insert q S) {q} t)) =
    D.coverMap (selectedBruhatFamily D hij S ∅ (kpSimpleSelectedBruhatCoordinates S ∅ t₀)) *
      D.coverMap (RestrictedProduct.mulSingle D.liftedLevel q z)
  rw [← map_mul]
  apply congrArg D.coverMap
  apply RestrictedProduct.ext
  intro v
  change selectedBruhatAt D hij (insert q S) {q}
      (kpSimpleSelectedBruhatCoordinates (insert q S) {q} t) v =
    selectedBruhatAt D hij S ∅ (kpSimpleSelectedBruhatCoordinates S ∅ t₀) v *
      RestrictedProduct.mulSingle D.liftedLevel q z v
  by_cases hv : v = q
  · subst v
    simp [selectedBruhatAt, kpSimpleSelectedBruhatCoordinates, hq, z]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hv, mul_one]
    by_cases hvS : v ∈ S
    · simp [selectedBruhatAt, kpSimpleSelectedBruhatCoordinates, hv, hvS, ht v hvS]
    · simp [selectedBruhatAt, hv, hvS]

end TameSlice

section Integrand

variable [TopologicalSpace D.cocycle.Extension] {σ : RationalGL K r →* D.cocycle.Extension}

/-- In the simple intertwining integrand the rational diagonal and upper unipotent factors
act trivially from the left. Right invariance of the translated section under the lifted level
away from `S` removes the complementary factor. -/
theorem borelIntertwiningIntegrand_eq_selectedBruhat
    (U : UnipotentLiftFamily p σ) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (hA : ∀ a : A, a ^ n = 1) {i j : Fin r} (hij : i.val + 1 = j.val)
    (S : Finset V) (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n)
    (T : Set V) (hT : T ⊆ (S : Set V))
    (f : E → ℂ) (g : E)
    (hfdiag : ∀ (b : Fin r → Kˣ) (z : E), f (σ (diagonalMatrixUnits K b) * z) = f z)
    (hfupper : ∀ (X : Matrix (Fin r) (Fin r) (Adeles K)) (z : E),
      f (borelUnipotentLift U X * z) = f z)
    (hfright : ∀ (x k : E), k ∈ D.liftedLevelAway (S : Set V) → f (x * k * g) = f (x * g))
    (Y : permutationInversions r (Equiv.swap i j)⁻¹ → Adeles K)
    (a : Ideles K) :
    let t := Y (kpAdjacentInversionUnique hij).default
    let hne : i ≠ j := by
      intro h
      subst j
      omega
    (∀ v ∉ S, kpAdeleEval v t ∈ O v) →
    (∀ v ∈ T, kpAdeleEval v (a : Adeles K) = (kpAdeleEval v t)⁻¹) →
    (∀ v ∉ T, kpAdeleEval v (a : Adeles K) = 1) →
    borelIntertwiningIntegrand U (Equiv.swap i j) f g Y =
      f (kpAdelicCorootLift D hne a *
        kpSimpleSelectedBruhatRemainder D hne S T (kpSimpleSelectedBruhatCoordinates S T t) * g) := by
  dsimp only
  intro ht haTail haOff
  let t := Y (kpAdjacentInversionUnique hij).default
  have hlt : i < j := by
    rw [Fin.lt_def]
    omega
  obtain ⟨k, hk, hfac⟩ := kpSimpleSelectedBruhat D hA hlt.ne S hS T hT t ht a haTail haOff
  let B := kpAdelicCorootLift D hlt.ne a *
    kpSimpleSelectedBruhatRemainder D hlt.ne S T (kpSimpleSelectedBruhatCoordinates S T t)
  let u := -(kpPlaceSetIdempotent T * (a : Adeles K))
  calc
    _ = f ((kpAdelicWeylRootLift D hlt.ne (-1) * kpAdelicTransvectionLift D hlt.ne t) * g) := by
      rw [borelIntertwiningIntegrand, weylInversionMatrix_adjacent hij,
        borelUnipotentLift_single_eq_kpAdelicTransvectionLift D U hA hlt]
      simpa only [mul_assoc] using
        (kpAdelicSignedWeyl_apply D hA σ hσ hlt.ne f hfdiag
          (kpAdelicTransvectionLift D hlt.ne t * g)).symm
    _ = f ((kpAdelicTransvectionLift D hlt.ne u * B) * g) := by
      rw [hfac, mul_assoc (kpAdelicTransvectionLift D hlt.ne u), hfright _ k hk]
    _ = f (B * g) := by
      rw [mul_assoc, ← borelUnipotentLift_single_eq_kpAdelicTransvectionLift D U hA hlt]
      exact hfupper _ _

open scoped Classical in
/-- At a complementary tame place, an integral coordinate contributes the
empty-chart value. A nonintegral coordinate with integral inverse contributes
only the coroot of that inverse at the place. -/
def KPSimpleTameSliceStatement : Prop :=
  ∀ (U : UnipotentLiftFamily p σ), (∀ γ, p (σ γ) = AdelicGL.rational K r γ) →
  (∀ a : A, a ^ n = 1) → ∀ {i j : Fin r} (hij : i.val + 1 = j.val)
  (hne : i ≠ j) (S : Finset V), (∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n) →
  ∀ (f : E → ℂ) (g : E),
    (∀ (b : Fin r → Kˣ) (z : E), f (σ (diagonalMatrixUnits K b) * z) = f z) →
    (∀ (X : Matrix (Fin r) (Fin r) (Adeles K)) (z : E), f (borelUnipotentLift U X * z) = f z) →
    (∀ (x k : E), k ∈ D.liftedLevelAway (S : Set V) → f (x * k * g) = f (x * g)) →
    ∀ q ∉ S, ∀ (Y : permutationInversions r (Equiv.swap i j)⁻¹ → Adeles K),
    let t := Y (kpAdjacentInversionUnique hij).default
    (∀ v ∉ insert q S, kpAdeleEval v t ∈ O v) →
    let R := kpSimpleSelectedBruhatRemainder D hne S ∅ (kpSimpleSelectedBruhatCoordinates S ∅ t)
    let value := borelIntertwiningIntegrand U (Equiv.swap i j) f g Y
    (kpAdeleEval q t ∈ O q → value = f (R * g)) ∧
    ((kpAdeleEval q t)⁻¹ ∈ O q → ∀ a : Ideles K,
      kpAdeleEval q (a : Adeles K) = (kpAdeleEval q t)⁻¹ →
      (∀ w ≠ q, kpAdeleEval w (a : Adeles K) = 1) →
      value = f (kpAdelicCorootLift D hne a * R * g))

set_option maxHeartbeats 650000 in
/-- Remove the extra tame root or opposite root factor by right invariance. -/
theorem kpSimpleTameSlice : KPSimpleTameSliceStatement D (σ := σ) := by
  intro U hσ hA i j hij hne S hS f g hdiag hupper hright q hq Y t hInt R value
  classical
  refine ⟨?_, ?_⟩
  · intro hqInt
    have ht (v : V) (hv : v ∉ S) : kpAdeleEval v t ∈ O v := by
      by_cases h : v = q
      · exact h ▸ hqInt
      · exact hInt v (fun hv' => (Finset.mem_insert.mp hv').elim h hv)
    have he := borelIntertwiningIntegrand_eq_selectedBruhat D U hσ hA hij S hS ∅
      (Set.empty_subset _) f g hdiag hupper hright Y 1 ht (by simp) (fun v _ => by simp)
    have hone : kpAdelicCorootLift D hne (1 : Ideles K) = 1 := by
      simpa only [inv_mul_cancel, inv_one] using
        (kpAdelicWeylRootLift_inv_mul D hA hne (1 : Ideles K)).symm
    simpa only [hone, one_mul] using he
  · intro hInv a haq haOff
    have hS' (v : V) (hv : v ∉ insert q S) : v ∈ kpNumberFieldTamePlaces n :=
      hS v (fun h => hv (Finset.mem_insert_of_mem h))
    have hright' (x k : E) (hk : k ∈ D.liftedLevelAway ((insert q S : Finset V) : Set V)) :
        f (x * k * g) = f (x * g) := by
      apply hright x k
      obtain ⟨y, hy, hy', rfl⟩ := D.mem_liftedLevelAway_iff.mp hk
      exact D.mem_liftedLevelAway_iff.mpr ⟨y, hy, fun w hw => hy' w (Finset.mem_insert_of_mem hw), rfl⟩
    have hT : ({q} : Set V) ⊆ ((insert q S : Finset V) : Set V) := by simp
    have he := borelIntertwiningIntegrand_eq_selectedBruhat D U hσ hA hij (insert q S) hS' {q}
      hT f g hdiag hupper hright' Y a hInt (fun w hw => (Set.mem_singleton_iff.mp hw).symm ▸ haq) haOff
    obtain ⟨k, hk, hR⟩ := kpSimpleSelectedBruhatRemainder_insert_integral D hne S hq (hS q hq)
      t t (fun _ _ => rfl) hInv
    change value = f (kpAdelicCorootLift D hne a * R * g)
    rw [show value = _ from he, hR, ← mul_assoc, hright _ k hk]

end Integrand

end Langlands.KazhdanPatterson
