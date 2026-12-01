import Langlands.AbelianScheme.SemistableCurve
import Langlands.RingTheory.AdicQuotientSystem
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Truncations of the complete node ring `k[[u, v]]/(uv)` -/

noncomputable section

universe u

open IsLocalRing Langlands.RingTheory
open scoped TensorProduct

namespace Langlands.AbelianScheme

variable (F : Type u) [Field F]

/-- The polynomial node ring `F[u, v]/(uv)`. -/
abbrev NodePolynomialRing : Type u :=
  MvPolynomial (Fin 2) F ⧸
    Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) F)}

/-- The ideal `(u, v)` of `F[u, v]/(uv)`. -/
abbrev nodePolynomialIdeal : Ideal (NodePolynomialRing F) :=
  (MvPolynomial.idealOfVars (Fin 2) F).map (Ideal.Quotient.mk _)

/-- The ideal `(u, v)` of `F[[u, v]]`. -/
abbrev powerSeriesVarsIdeal : Ideal (MvPowerSeries (Fin 2) F) :=
  Ideal.span (Set.range MvPowerSeries.X)

/-- The ideal `(u, v)` of `F[[u, v]]/(uv)`. -/
abbrev nodeRingIdeal : Ideal (NodeRing F) :=
  (powerSeriesVarsIdeal F).map (Ideal.Quotient.mk _)

section Truncation

local notation "P" => MvPolynomial (Fin 2) F
local notation "P̂" => MvPowerSeries (Fin 2) F

/-- The variables of `F[[u, v]]` are the images of the variables of `F[u, v]`. -/
lemma powerSeries_X_eq_algebraMap (i : Fin 2) :
    (MvPowerSeries.X i : P̂) = algebraMap P P̂ (MvPolynomial.X i) := by
  rw [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id,
    RingHom.id_apply, MvPolynomial.coe_X]

/-- The extension of `(u, v) ⊆ F[u, v]` to `F[[u, v]]` is `(u, v)`. -/
lemma map_idealOfVars_powerSeries :
    (MvPolynomial.idealOfVars (Fin 2) F).map (algebraMap P P̂) = powerSeriesVarsIdeal F := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
  congr 1
  ext f
  simp [powerSeries_X_eq_algebraMap]

/-- Truncating a polynomial below total degree `n` gives its class modulo `(u, v) ^ n`. -/
lemma truncTotalAlgHom_algebraMap (n : ℕ) (p : P) :
    MvPowerSeries.truncTotalAlgHom (Fin 2) F n (algebraMap P P̂ p) = Ideal.Quotient.mk _ p :=
  (MvPowerSeries.truncTotalAlgHom (Fin 2) F n).commutes p

lemma truncTotalAlgHom_comp_algebraMap (n : ℕ) :
    ((MvPowerSeries.truncTotalAlgHom (Fin 2) F n).toRingHom.comp (algebraMap P P̂)) =
      Ideal.Quotient.mk _ :=
  RingHom.ext fun p ↦ truncTotalAlgHom_algebraMap F n p

/-- Truncation below total degree `n` kills `(u, v) ^ n ⊆ F[[u, v]]`. -/
lemma pow_powerSeriesVarsIdeal_le_ker (n : ℕ) :
    powerSeriesVarsIdeal F ^ n ≤ RingHom.ker (MvPowerSeries.truncTotalAlgHom (Fin 2) F n) := by
  intro f hf
  have h1 : (powerSeriesVarsIdeal F ^ n).map
      (MvPowerSeries.truncTotalAlgHom (Fin 2) F n).toRingHom = ⊥ := by
    rw [Ideal.map_pow, ← map_idealOfVars_powerSeries, Ideal.map_map,
      truncTotalAlgHom_comp_algebraMap, ← Ideal.map_pow, Ideal.map_quotient_self]
  have h2 := Ideal.mem_map_of_mem
    (MvPowerSeries.truncTotalAlgHom (Fin 2) F n).toRingHom hf
  rw [h1, Ideal.mem_bot] at h2
  exact h2

/-- A power series whose truncation below total degree `n` vanishes lies in
`(u, v) ^ n ⊆ F[[u, v]]`; this uses `MvPowerSeries.toAdicCompletionAlgEquiv`. -/
lemma ker_truncTotalAlgHom_le (n : ℕ) :
    RingHom.ker (MvPowerSeries.truncTotalAlgHom (Fin 2) F n) ≤ powerSeriesVarsIdeal F ^ n := by
  intro f hf
  rw [RingHom.mem_ker] at hf
  let Φ := MvPowerSeries.toAdicCompletionAlgEquiv (Fin 2) F
  have h1 : AdicCompletion.evalₐ (MvPolynomial.idealOfVars (Fin 2) F) n (Φ f) = 0 := hf
  have h2 : Φ f ∈ ((MvPolynomial.idealOfVars (Fin 2) F).map
      (algebraMap P (AdicCompletion (MvPolynomial.idealOfVars (Fin 2) F) P))) ^ n := by
    rw [← QuotientPowEquiv.ker_evalₐ_eq_pow P (MvPolynomial.idealOfVars_fg (Fin 2) F) n,
      RingHom.mem_ker]
    exact h1
  have h3 := Ideal.mem_map_of_mem (Φ.symm : AdicCompletion _ P →+* P̂) h2
  have hcomp : (Φ.symm : AdicCompletion (MvPolynomial.idealOfVars (Fin 2) F) P →+* P̂).comp
      (algebraMap P _) = algebraMap P P̂ :=
    RingHom.ext fun p ↦ Φ.symm.commutes p
  rw [Ideal.map_pow, Ideal.map_map, hcomp, map_idealOfVars_powerSeries] at h3
  simpa using h3

/-- A power series is congruent to its truncation below total degree `n` modulo
`(u, v) ^ n`. -/
lemma sub_truncTotal_mem (n : ℕ) (f : P̂) :
    f - algebraMap P P̂ (MvPowerSeries.truncTotal n f) ∈ powerSeriesVarsIdeal F ^ n := by
  apply ker_truncTotalAlgHom_le
  rw [RingHom.mem_ker, map_sub, truncTotalAlgHom_algebraMap]
  simp

end Truncation

section NodeMap

local notation "P" => MvPolynomial (Fin 2) F
local notation "P̂" => MvPowerSeries (Fin 2) F

lemma algebraMap_node :
    algebraMap P P̂ (MvPolynomial.X 0 * MvPolynomial.X 1) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  rw [map_mul, ← powerSeries_X_eq_algebraMap, ← powerSeries_X_eq_algebraMap]

/-- The inclusion of polynomials into power series, as an `F`-algebra map. -/
def polyToPowerSeries : P →ₐ[F] P̂ := MvPolynomial.coeToMvPowerSeries.algHom F

lemma polyToPowerSeries_apply (p : P) : polyToPowerSeries F p = algebraMap P P̂ p := rfl

/-- The map `F[u, v]/(uv) → F[[u, v]]/(uv)`. -/
def nodePolynomialToNodeRing : NodePolynomialRing F →ₐ[F] NodeRing F :=
  Ideal.quotientMapₐ _ (polyToPowerSeries F) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      polyToPowerSeries_apply, algebraMap_node]
    exact Ideal.subset_span rfl)

@[simp]
lemma nodePolynomialToNodeRing_mk (p : P) :
    nodePolynomialToNodeRing F (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (algebraMap P P̂ p) :=
  rfl

/-- `F[u, v]/(uv) → F[[u, v]]/(uv)` carries `(u, v)` onto `(u, v)`. -/
lemma map_nodePolynomialIdeal :
    (nodePolynomialIdeal F).map (nodePolynomialToNodeRing F) = nodeRingIdeal F := by
  change Ideal.map (nodePolynomialToNodeRing F).toRingHom _ = _
  rw [nodePolynomialIdeal, Ideal.map_map, nodeRingIdeal, ← map_idealOfVars_powerSeries,
    Ideal.map_map]
  rfl

/-- `F[u, v]/(uv) → F[[u, v]]/(uv)` induces bijections modulo the `n`-th powers of
`(u, v)`. -/
lemma nodePolynomialToNodeRing_bijective (n : ℕ) :
    Function.Bijective (QuotientPowEquiv.quotientPowMap (nodePolynomialToNodeRing F)
      (map_nodePolynomialIdeal F) n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [QuotientPowEquiv.quotientPowMap_mk, nodePolynomialToNodeRing_mk,
      Ideal.Quotient.eq_zero_iff_mem, nodeRingIdeal, ← Ideal.map_pow, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, Submodule.mem_sup] at hx
    obtain ⟨r, hr, s, hs, hrs⟩ := hx
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    have htr := congrArg (MvPowerSeries.truncTotalAlgHom (Fin 2) F n) hrs
    rw [map_add, RingHom.mem_ker.mp (pow_powerSeriesVarsIdeal_le_ker F n hr), zero_add, map_mul,
      ← algebraMap_node, truncTotalAlgHom_algebraMap, truncTotalAlgHom_algebraMap] at htr
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (MvPowerSeries.truncTotalAlgHom (Fin 2) F n g)
    rw [← ht, ← map_mul, Ideal.Quotient.eq] at htr
    rw [Ideal.Quotient.eq_zero_iff_mem, nodePolynomialIdeal, ← Ideal.map_pow]
    have hp : p = (p - t * (MvPolynomial.X 0 * MvPolynomial.X 1)) +
        t * (MvPolynomial.X 0 * MvPolynomial.X 1) := by ring
    rw [hp, map_add]
    refine Ideal.add_mem _ (Ideal.mem_map_of_mem _ ?_) ?_
    · rw [← neg_sub]
      exact neg_mem htr
    · have h0 : Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : P)})
          (t * (MvPolynomial.X 0 * MvPolynomial.X 1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      rw [h0]
      exact zero_mem _
  · intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPowerSeries.truncTotal n f)), ?_⟩
    rw [QuotientPowEquiv.quotientPowMap_mk, nodePolynomialToNodeRing_mk, Ideal.Quotient.eq,
      ← map_sub, nodeRingIdeal, ← Ideal.map_pow]
    apply Ideal.mem_map_of_mem
    rw [← neg_sub]
    exact neg_mem (sub_truncTotal_mem F n f)

/-- The compatible system of `F[u, v]/(uv)` at `(u, v)` and `F[[u, v]]/(uv)` at `(u, v)`. -/
def nodeQuotientPowEquiv :
    QuotientPowEquiv F (nodePolynomialIdeal F) (nodeRingIdeal F) :=
  QuotientPowEquiv.ofBijective (nodePolynomialToNodeRing F) (map_nodePolynomialIdeal F)
    (nodePolynomialToNodeRing_bijective F)

end NodeMap

section Local

local notation "P" => MvPolynomial (Fin 2) F
local notation "P̂" => MvPowerSeries (Fin 2) F

/-- `(u, v) ⊆ F[u, v]` is the kernel of the constant coefficient. -/
lemma idealOfVars_eq_ker :
    MvPolynomial.idealOfVars (Fin 2) F = RingHom.ker (MvPolynomial.constantCoeff (R := F)) := by
  ext p
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 2) F), MvPolynomial.mem_pow_idealOfVars_iff',
    RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h x hx
    have hx0 : x = 0 := (Finsupp.degree_eq_zero_iff x).mp (by omega)
    rw [hx0]
    exact h

/-- `(u, v) ⊆ F[u, v]` is a maximal ideal. -/
instance isMaximal_idealOfVars : (MvPolynomial.idealOfVars (Fin 2) F).IsMaximal := by
  rw [idealOfVars_eq_ker]
  exact RingHom.ker_isMaximal_of_surjective _
    fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C _ _⟩

lemma node_mem_idealOfVars :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : P) ∈ MvPolynomial.idealOfVars (Fin 2) F :=
  Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)

/-- `(u, v) ⊆ F[u, v]/(uv)` is a maximal ideal. -/
instance isMaximal_nodePolynomialIdeal : (nodePolynomialIdeal F).IsMaximal :=
  Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]
    exact node_mem_idealOfVars F)

lemma powerSeriesVarsIdeal_le_ker :
    powerSeriesVarsIdeal F ≤ RingHom.ker (MvPowerSeries.constantCoeff (R := F)) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp

/-- `(uv)` is a proper ideal of `F[[u, v]]`. -/
lemma span_node_ne_top :
    Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : P̂)} ≠ ⊤ := by
  intro h
  have h1 : (1 : P̂) ∈ Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : P̂)} :=
    h ▸ Submodule.mem_top
  have h2 : Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : P̂)} ≤
      powerSeriesVarsIdeal F := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)
  have h3 := powerSeriesVarsIdeal_le_ker F (h2 h1)
  simp at h3

instance : Nontrivial (NodeRing F) := Ideal.Quotient.nontrivial_iff.mpr (span_node_ne_top F)

/-- `F[[u, v]]/(uv)` is a local ring. -/
instance : IsLocalRing (NodeRing F) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- `F[u, v]/(uv)` modulo `(u, v)` and `F[[u, v]]/(uv)` modulo `(u, v)`. -/
def nodeResidueEquiv :
    (NodePolynomialRing F ⧸ nodePolynomialIdeal F) ≃ₐ[F] (NodeRing F ⧸ nodeRingIdeal F) :=
  (Ideal.quotientEquivAlgOfEq F (pow_one (nodePolynomialIdeal F)).symm).trans
    (((nodeQuotientPowEquiv F).equiv 1).trans
      (Ideal.quotientEquivAlgOfEq F (pow_one (nodeRingIdeal F))))

/-- `(u, v) ⊆ F[[u, v]]/(uv)` is a maximal ideal. -/
instance isMaximal_nodeRingIdeal : (nodeRingIdeal F).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance)
    (nodeResidueEquiv F).symm.toMulEquiv

/-- The maximal ideal of `F[[u, v]]/(uv)` is `(u, v)`. -/
lemma maximalIdeal_nodeRing : maximalIdeal (NodeRing F) = nodeRingIdeal F :=
  (IsLocalRing.eq_maximalIdeal (isMaximal_nodeRingIdeal F)).symm

/-- `F[[u, v]]/(uv)` is precomplete for `(u, v) ⊆ F[[u, v]]`, being a quotient of the
complete ring `F[[u, v]]`. -/
lemma isPrecomplete_nodeRing :
    IsPrecomplete (powerSeriesVarsIdeal F) (NodeRing F) := by
  rw [← AdicCompletion.of_surjective_iff]
  intro y
  let q := (Ideal.Quotient.mkₐ P̂
    (Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : P̂)})).toLinearMap
  obtain ⟨z, rfl⟩ := AdicCompletion.map_surjective (powerSeriesVarsIdeal F) (f := q)
    Ideal.Quotient.mk_surjective y
  obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective (powerSeriesVarsIdeal F) P̂ z
  exact ⟨q x, (AdicCompletion.map_of _ _ _).symm⟩

/-- `F[[u, v]]/(uv)` is complete for its maximal ideal. -/
instance isAdicComplete_nodeRing :
    IsAdicComplete (maximalIdeal (NodeRing F)) (NodeRing F) where
  toIsHausdorff := inferInstance
  toIsPrecomplete := by
    rw [maximalIdeal_nodeRing, nodeRingIdeal, ← Ideal.Quotient.algebraMap_eq,
      IsPrecomplete.map_algebraMap_iff]
    exact isPrecomplete_nodeRing F

/-- The compatible system of `F[u, v]/(uv)` at `(u, v)` and `F[[u, v]]/(uv)` at its maximal
ideal. -/
def nodeMaximalQuotientPowEquiv :
    QuotientPowEquiv F (nodePolynomialIdeal F) (maximalIdeal (NodeRing F)) :=
  (nodeQuotientPowEquiv F).trans (QuotientPowEquiv.ofEq (maximalIdeal_nodeRing F).symm)

/-- Every element of `F[u, v]/(uv)` is congruent to a constant modulo `(u, v)`. -/
lemma algebraMap_nodePolynomial_surjective :
    Function.Surjective (algebraMap F (NodePolynomialRing F ⧸ nodePolynomialIdeal F ^ 1)) := by
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨MvPolynomial.constantCoeff p, ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq,
    pow_one, nodePolynomialIdeal, ← map_sub]
  apply Ideal.mem_map_of_mem
  rw [idealOfVars_eq_ker, RingHom.mem_ker, map_sub, MvPolynomial.algebraMap_eq,
    MvPolynomial.constantCoeff_C, sub_self]

end Local

section BaseChange

variable (K k : Type u) [Field K] [Field k] [Algebra K k]

/-- Extension of coefficients `K[u, v] → k[u, v]`, as a `K`-algebra map. -/
def polyBaseChangeMap : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.X i

@[simp]
lemma polyBaseChangeMap_X (i : Fin 2) :
    polyBaseChangeMap K k (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.aeval_X _ _

/-- Extension of coefficients `K[u, v]/(uv) → k[u, v]/(uv)`, as a `K`-algebra map. -/
def nodePolynomialBaseChangeMap : NodePolynomialRing K →ₐ[K] NodePolynomialRing k :=
  Ideal.quotientMapₐ _ (polyBaseChangeMap K k) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_mul,
      polyBaseChangeMap_X, polyBaseChangeMap_X]
    exact Ideal.mem_span_singleton_self _)

@[simp]
lemma nodePolynomialBaseChangeMap_mk_X (i : Fin 2) :
    nodePolynomialBaseChangeMap K k (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  simp [nodePolynomialBaseChangeMap]

/-- The images `1 ⊗ u` and `1 ⊗ v` in `k ⊗[K] K[u, v]/(uv)`. -/
def nodeTensorGen (i : Fin 2) : k ⊗[K] NodePolynomialRing K :=
  (1 : k) ⊗ₜ[K] (Ideal.Quotient.mk _ (MvPolynomial.X i : MvPolynomial (Fin 2) K))

/-- The map `k[u, v]/(uv) → k ⊗[K] K[u, v]/(uv)`. -/
def nodePolynomialToTensor : NodePolynomialRing k →ₐ[k] k ⊗[K] NodePolynomialRing K :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (R := k) (nodeTensorGen K k)) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have h0 : nodeTensorGen K k 0 * nodeTensorGen K k 1 = 0 := by
      rw [nodeTensorGen, nodeTensorGen, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
        TensorProduct.tmul_zero]
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, h0]
    exact mul_zero (M₀ := k ⊗[K] NodePolynomialRing K) _)

@[simp]
lemma nodePolynomialToTensor_mk_X (i : Fin 2) :
    nodePolynomialToTensor K k (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      (1 : k) ⊗ₜ[K] Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  change (MvPolynomial.aeval (R := k) (nodeTensorGen K k)) (MvPolynomial.X i) = _
  rw [MvPolynomial.aeval_X]
  rfl

/-- `k ⊗[K] K[u, v]/(uv) ≃ₐ[k] k[u, v]/(uv)`. -/
def nodePolynomialTensorEquiv : k ⊗[K] NodePolynomialRing K ≃ₐ[k] NodePolynomialRing k :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId k _) (nodePolynomialBaseChangeMap K k)
      fun _ _ ↦ Commute.all _ _)
    (nodePolynomialToTensor K k)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      simp)
    (by
      apply Algebra.TensorProduct.ext
      · exact Subsingleton.elim _ _
      · apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        simp)

@[simp]
lemma nodePolynomialTensorEquiv_one_tmul_mk_X (i : Fin 2) :
    nodePolynomialTensorEquiv K k ((1 : k) ⊗ₜ[K] Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  simp [nodePolynomialTensorEquiv]

/-- The compatible system of `k ⊗[K] K[u, v]/(uv)` at the extension of `(u, v)` and
`k[u, v]/(uv)` at `(u, v)`. -/
def nodePolynomialTensorQuotientPowEquiv :
    QuotientPowEquiv k (Ideal.map (Algebra.TensorProduct.includeRight :
      NodePolynomialRing K →ₐ[K] k ⊗[K] NodePolynomialRing K) (nodePolynomialIdeal K))
      (nodePolynomialIdeal k) :=
  QuotientPowEquiv.ofAlgEquivOfMapEq (nodePolynomialTensorEquiv K k) _ _ (by
    rw [nodePolynomialIdeal, nodePolynomialIdeal, MvPolynomial.idealOfVars,
      MvPolynomial.idealOfVars, Ideal.map_span, Ideal.map_span, Ideal.map_span, Ideal.map_span,
      ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
    congr 2
    funext i
    exact nodePolynomialTensorEquiv_one_tmul_mk_X K k i)

end BaseChange

end Langlands.AbelianScheme
