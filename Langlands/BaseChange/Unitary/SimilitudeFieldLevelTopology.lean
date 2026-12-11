import Langlands.BaseChange.Unitary.SimilitudeFieldLevel
import Langlands.BaseChange.Unitary.SimilitudeFieldCompletedTopology
import Langlands.BaseChange.Unitary.SimilitudeSplitLevel
import Langlands.Group.GL.LocalFieldTopology

/-! # The Kottwitz level of the field case as a topological level -/

noncomputable section

set_option autoImplicit false

open Topology
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

section Generic

/-- A homomorphism that is a topological embedding onto a subgroup is a topological isomorphism
onto that subgroup. -/
def subgroupEquivOfIsEmbedding {H A : Type*} [Group H] [Group A]
    [TopologicalSpace H] [TopologicalSpace A] (f : H →* A) (hf : IsEmbedding f)
    (S : Subgroup A) (hS : ∀ a, a ∈ S ↔ a ∈ f.range) : H ≃ₜ* S := by
  let g := f.codRestrict S fun x => (hS _).mpr ⟨x, rfl⟩
  have hg : IsEmbedding g := hf.codRestrict _ _
  let e := MulEquiv.ofBijective g ⟨hg.injective, fun a => by
    obtain ⟨x, hx⟩ := (hS a).mp a.property
    exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨e, hg.continuous, hg.isInducing.continuous_iff.mpr ?_⟩
  have h : (g : H → S) ∘ e.symm = id := funext e.apply_symm_apply
  change Continuous ((g : H → S) ∘ (e.symm : S → H))
  rw [h]
  exact continuous_id

@[simp] theorem subgroupEquivOfIsEmbedding_val {H A : Type*} [Group H] [Group A]
    [TopologicalSpace H] [TopologicalSpace A] (f : H →* A) (hf : IsEmbedding f)
    (S : Subgroup A) (hS : ∀ a, a ∈ S ↔ a ∈ f.range) (x : H) :
    ((subgroupEquivOfIsEmbedding f hf S hS x : S) : A) = f x := rfl

theorem continuous_cyclicShiftAut {K : Type*} [Group K] [TopologicalSpace K] (σ₀ : MulAut K)
    (h : Continuous σ₀) (k : ℕ) : Continuous (cyclicShiftAut σ₀ k) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [cyclicShiftAut_last]
    exact h.comp (continuous_apply 0)
  | cast i =>
    simp only [cyclicShiftAut_castSucc]
    exact continuous_apply _

theorem continuous_revTranspose {R : Type*} [CommRing R] [TopologicalSpace R] {n : ℕ} :
    Continuous (revTranspose : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i.rev).comp (continuous_apply j.rev)

/-- Compact powers are reflected along closed embeddings. -/
theorem hasCompactPowers_map_iff {R S : Type*} [Monoid R] [Monoid S] [TopologicalSpace R]
    [TopologicalSpace S] (f : R →* S) (hf : IsClosedEmbedding f) (x : R) :
    HasCompactPowers (f x) ↔ HasCompactPowers x := by
  refine ⟨fun ⟨K, hK, hx⟩ => ⟨f ⁻¹' K, hf.isCompact_preimage hK, fun k => ?_⟩,
    fun hx => hx.map f hf.continuous⟩
  change f (x ^ k) ∈ K
  rw [map_pow]
  exact hx k

/-- A unit of the target comes from a unit of an injectively embedded ring exactly when it and
its inverse come from the ring. -/
theorem units_mem_range_map_of {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (hf : Function.Injective f) (u : Kˣ) (h₁ : (u : K) ∈ Set.range f)
    (h₂ : ((u⁻¹ : Kˣ) : K) ∈ Set.range f) : u ∈ (Units.map f.toMonoidHom).range := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hab : a * b = 1 := hf (by rw [map_mul, ha, hb, Units.mul_inv, map_one])
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, Units.ext ha⟩

end Generic

section Completed

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

theorem mem_range_cyclicSimilitudeIntegralMap_iff (k : ℕ)
    (x : Fin (k + 1) → CompletedSimilitudeAmbient F n) :
    x ∈ (cyclicSimilitudeIntegralMap F n k).range ↔
      ∀ r, x r ∈ (similitudeIntegralMap F n).range := by
  constructor
  · rintro ⟨a, rfl⟩ r
    exact ⟨a r, rfl⟩
  · intro h
    choose a ha using h
    exact ⟨a, funext ha⟩

variable {F n} in
private theorem similitudePair_entries_mem (S : Subring (FractionRing (Integers F)))
    (x : CompletedSimilitudeAmbient F n) (hG : ∀ i j, (x.1 : CompletedGL F n).val i j ∈ S)
    (hGi : ∀ i j, ((x.1⁻¹ : CompletedGL F n)).val i j ∈ S)
    (hN : ((x.2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) ∈ S) (i j : Fin n) :
    (similitudePair F n x).1 i j ∈ S ∧ (similitudePair F n x).2 i j ∈ S := by
  refine ⟨hG i j, ?_⟩
  change ((x.2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) *
    ((x.1⁻¹ : CompletedGL F n)).val j.rev i.rev ∈ S
  exact mul_mem hN (hGi _ _)

variable {F n} in
private theorem matrix_mul_mem {S : Subring (FractionRing (Integers F))}
    {A B : Matrix (Fin n) (Fin n) (FractionRing (Integers F))} (hA : ∀ i j, A i j ∈ S)
    (hB : ∀ i j, B i j ∈ S) (i j : Fin n) : (A * B) i j ∈ S := by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun l _ => mul_mem (hA i l) (hB l j)

/-- A completed similitude point is integral exactly when the entries of its similitude pair and
of that of its inverse are integral. -/
theorem mem_range_similitudeIntegralMap_iff [IsDomain (Integers F)] [NeZero n]
    (x : CompletedSimilitudeAmbient F n) :
    x ∈ (similitudeIntegralMap F n).range ↔
      ∀ i j, ((similitudePair F n x).1 i j ∈
          Set.range (algebraMap (Integers F) (FractionRing (Integers F))) ∧
        (similitudePair F n x).2 i j ∈
          Set.range (algebraMap (Integers F) (FractionRing (Integers F)))) ∧
        ((similitudePair F n x⁻¹).1 i j ∈
          Set.range (algebraMap (Integers F) (FractionRing (Integers F))) ∧
        (similitudePair F n x⁻¹).2 i j ∈
          Set.range (algebraMap (Integers F) (FractionRing (Integers F)))) := by
  let f := algebraMap (Integers F) (FractionRing (Integers F))
  have hf : Function.Injective f := IsFractionRing.injective _ _
  let S : Subring (FractionRing (Integers F)) := f.range
  have hS (y : FractionRing (Integers F)) : y ∈ Set.range f ↔ y ∈ S := RingHom.mem_range.symm
  constructor
  · rintro ⟨⟨a, u⟩, rfl⟩ i j
    have hG (i j : Fin n) : (completedGLIntegralMap F n a).val i j ∈ S := ⟨a.val i j, rfl⟩
    have hGi (i j : Fin n) : ((completedGLIntegralMap F n a)⁻¹).val i j ∈ S := by
      rw [← map_inv]
      exact ⟨(a⁻¹).val i j, rfl⟩
    have hN : ((Units.map f.toMonoidHom u : (FractionRing (Integers F))ˣ) :
        FractionRing (Integers F)) ∈ S := ⟨u.val, rfl⟩
    have hNi : (((Units.map f.toMonoidHom u)⁻¹ : (FractionRing (Integers F))ˣ) :
        FractionRing (Integers F)) ∈ S := ⟨u.inv, rfl⟩
    have hGi' (i j : Fin n) : ((completedGLIntegralMap F n a)⁻¹⁻¹).val i j ∈ S := by
      rw [inv_inv]
      exact hG i j
    obtain ⟨h₁, h₂⟩ := similitudePair_entries_mem S (similitudeIntegralMap F n (a, u)) hG hGi hN i j
    obtain ⟨h₃, h₄⟩ := similitudePair_entries_mem S (similitudeIntegralMap F n (a, u))⁻¹ hGi hGi'
      hNi i j
    exact ⟨⟨(hS _).mpr h₁, (hS _).mpr h₂⟩, ⟨(hS _).mpr h₃, (hS _).mpr h₄⟩⟩
  · intro h
    obtain ⟨G, N⟩ := x
    have hG (i j : Fin n) : G.val i j ∈ S := (hS _).mp (h i j).1.1
    have hGi (i j : Fin n) : (G⁻¹).val i j ∈ S := (hS _).mp (h i j).2.1
    have hrG (i j : Fin n) : revTranspose G.val i j ∈ S := hG _ _
    have hrGi (i j : Fin n) : revTranspose (G⁻¹).val i j ∈ S := hGi _ _
    have hG' : G ∈ (completedGLIntegralMap F n).range := by
      rw [completedGLIntegralMap, generalLinear_mem_range_map hf]
      exact ⟨fun i j => (h i j).1.1, fun i j => (h i j).2.1⟩
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hN : (N : FractionRing (Integers F)) ∈ S := by
      have hm := matrix_mul_mem (fun i j => (hS _).mp (h i j).1.2) hrG i₀ i₀
      have he : (similitudePair F n (G, N)).2 * revTranspose G.val =
          (N : FractionRing (Integers F)) • 1 := by
        change ((N : FractionRing (Integers F)) • revTranspose (G⁻¹).val) * revTranspose G.val = _
        rw [Matrix.smul_mul, ← revTranspose_mul, Units.mul_inv, revTranspose_one]
      rw [he, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hm
      exact hm
    have hNi : ((N⁻¹ : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) ∈ S := by
      have hm := matrix_mul_mem (fun i j => (hS _).mp (h i j).2.2) hrGi i₀ i₀
      have he : (similitudePair F n (G, N)⁻¹).2 * revTranspose (G⁻¹).val =
          ((N⁻¹ : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) • 1 := by
        change (((N⁻¹ : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) •
          revTranspose (G⁻¹⁻¹).val) * revTranspose (G⁻¹).val = _
        rw [inv_inv, Matrix.smul_mul, ← revTranspose_mul, Units.inv_mul, revTranspose_one]
      rw [he, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hm
      exact hm
    obtain ⟨a, ha⟩ := hG'
    obtain ⟨u, hu⟩ := units_mem_range_map_of f hf N ((hS _).mpr hN) ((hS _).mpr hNi)
    exact ⟨(a, u), Prod.ext ha hu⟩

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

private local instance : TopologicalSpace (FractionRing (Integers F)) := frobeniusCompletionTopology F
private local instance : ValuativeRel (FractionRing (Integers F)) := frobeniusCompletionValuativeRel F
private local instance : IsValuativeTopology (FractionRing (Integers F)) :=
  frobeniusCompletion_isValuativeTopology F

theorem completedSimilitudeAmbient_isTopologicalGroup :
    IsTopologicalGroup (CompletedSimilitudeAmbient F n) :=
  inferInstance

theorem completedSimilitudeAmbient_t2Space : T2Space (CompletedSimilitudeAmbient F n) :=
  inferInstance

theorem continuous_completedSimilitudeFrobenius (J : GL (Fin n) (Integers F)) :
    Continuous (completedSimilitudeFrobenius F n J) := by
  have hφ : Continuous (Units.map (fractionArithmeticFrobenius F).toRingHom.toMonoidHom) :=
    Continuous.units_map _ (continuous_fractionArithmeticFrobenius F)
  have hs : Continuous (Matrix.GeneralLinearGroup.scalar (Fin n) :
      (FractionRing (Integers F))ˣ → CompletedGL F n) := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · change Continuous fun u : (FractionRing (Integers F))ˣ =>
        Matrix.diagonal fun _ : Fin n => (u : FractionRing (Integers F))
      exact Continuous.matrix_diagonal (continuous_pi fun _ => Units.continuous_val)
    · change Continuous fun u : (FractionRing (Integers F))ˣ =>
        Matrix.diagonal fun _ : Fin n => ((u⁻¹ : (FractionRing (Integers F))ˣ) :
          FractionRing (Integers F))
      exact Continuous.matrix_diagonal (continuous_pi fun _ => Units.continuous_coe_inv)
  change Continuous fun x : CompletedSimilitudeAmbient F n =>
    (Matrix.GeneralLinearGroup.scalar (Fin n)
        (Units.map (fractionArithmeticFrobenius F).toRingHom.toMonoidHom x.2) *
      completedHermitianTwist F J x.1,
      Units.map (fractionArithmeticFrobenius F).toRingHom.toMonoidHom x.2)
  exact ((hs.comp (hφ.comp continuous_snd)).mul
    ((continuous_completedHermitianTwist F J).comp continuous_fst)).prodMk
    (hφ.comp continuous_snd)

theorem continuous_antidiagonalSimilitudeFrobenius :
    Continuous (antidiagonalSimilitudeFrobenius F n) :=
  continuous_completedSimilitudeFrobenius F n _

theorem continuous_similitudePair : Continuous (similitudePair F n) := by
  refine (Units.continuous_val.comp continuous_fst).prodMk ?_
  exact (Units.continuous_val.comp continuous_snd).smul
    (continuous_revTranspose.comp (Units.continuous_coe_inv.comp continuous_fst))

end Completed

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- Scalar extension of matrix units preserves and reflects integrality. -/
theorem ambientExtend_mem_KH_iff (y : D.base.H) :
    D.ambientExtend y ∈ D.upper.unitary.KH.subgroup ↔ y ∈ D.base.unitary.KH.subgroup := by
  have key (Y : D.base.unitary.R) :
      D.matrixExtend Y ∈ D.upper.unitary.order ↔ Y ∈ D.base.unitary.order := by
    have hc (i j : Fin n) :
        HasCompactPowers (D.coefficientExtend fun v => Y v i j) ↔
          HasCompactPowers (fun v => Y v i j) :=
      hasCompactPowers_map_iff D.coefficientExtend.toMonoidHom D.coefficientExtend_closed _
    constructor
    · intro h w i j
      have h' : HasCompactPowers (fun v => Y v i j) := by
        rw [← hc, HasCompactPowers.pi_iff]
        exact fun w' => (HasCompactPowers.iff_mem_integers _ _).mpr (h w' i j)
      rw [HasCompactPowers.pi_iff] at h'
      exact (HasCompactPowers.iff_mem_integers _ _).mp (h' w)
    · intro h w i j
      have h' : HasCompactPowers (D.coefficientExtend fun v => Y v i j) := by
        rw [hc, HasCompactPowers.pi_iff]
        exact fun w' => (HasCompactPowers.iff_mem_integers _ _).mpr (h w' i j)
      rw [HasCompactPowers.pi_iff] at h'
      exact (HasCompactPowers.iff_mem_integers _ _).mp (h' w)
  exact and_congr (key _) (key _)

/-- Base change preserves and reflects hyperspecial membership. -/
theorem baseChange_mem_upper_K_iff [NeZero n] (g : D.base.G) :
    D.baseChange g ∈ D.upper.K.subgroup ↔ g ∈ D.base.K.subgroup :=
  D.ambientExtend_mem_KH_iff (D.base.matrixUnit g)

theorem secondCountableTopology_upper_G [NeZero n] : SecondCountableTopology D.upper.G := by
  let (w : D.upper.unitary.W) : SecondCountableTopology (D.upper.unitary.B w) :=
    Langlands.LocalFieldTopology.secondCountableTopology _
  let (w : D.upper.unitary.W) :
      SecondCountableTopology (Matrix (Fin n) (Fin n) (D.upper.unitary.B w)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → D.upper.unitary.B w))
  let : SecondCountableTopology D.upper.unitary.R :=
    inferInstanceAs (SecondCountableTopology (∀ w : D.upper.unitary.W,
      Matrix (Fin n) (Fin n) (D.upper.unitary.B w)))
  let : SecondCountableTopology D.upper.unitary.Rᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology D.upper.H := Units.isInducing_embedProduct.secondCountableTopology
  exact D.upper.isClosedEmbedding_matrixUnit.isInducing.secondCountableTopology

namespace FieldCompletedCoordinates

variable {D} (P : D.FieldCompletedCoordinates)

theorem mem_order_iff [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]
    (Y : D.upper.unitary.R) :
    Y ∈ D.upper.unitary.order ↔ ∀ r i j,
      (P.matrixPair r (D.upper.unitary.matrixCoordinates.symm Y)).1 i j ∈
          Set.range (algebraMap (Integers F) (FractionRing (Integers F))) ∧
        (P.matrixPair r (D.upper.unitary.matrixCoordinates.symm Y)).2 i j ∈
          Set.range (algebraMap (Integers F) (FractionRing (Integers F))) := by
  constructor
  · intro hY r i j
    exact (P.forall_mem_integers_iff (fun w => Y w i j)).mp (fun w => hY w i j) r
  · intro h w i j
    exact (P.forall_mem_integers_iff (fun w => Y w i j)).mpr (fun r => h r i j) w

theorem matrixUnit_mem_KH_iff [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]
    (g : D.upper.G) :
    D.upper.matrixUnit g ∈ D.upper.unitary.KH.subgroup ↔ ∀ r i j,
      ((similitudePair F n (P.groupMap g r)).1 i j ∈
          Set.range (algebraMap (Integers F) (FractionRing (Integers F))) ∧
        (similitudePair F n (P.groupMap g r)).2 i j ∈
          Set.range (algebraMap (Integers F) (FractionRing (Integers F)))) ∧
      ((similitudePair F n (P.groupMap g r)⁻¹).1 i j ∈
          Set.range (algebraMap (Integers F) (FractionRing (Integers F))) ∧
        (similitudePair F n (P.groupMap g r)⁻¹).2 i j ∈
          Set.range (algebraMap (Integers F) (FractionRing (Integers F)))) := by
  change (D.upper.matrixUnit g : D.upper.unitary.R) ∈ D.upper.unitary.order ∧
    ((D.upper.matrixUnit g)⁻¹ : D.upper.H).val ∈ D.upper.unitary.order ↔ _
  rw [show (D.upper.matrixUnit g)⁻¹ = D.upper.matrixUnit g⁻¹ from (map_inv _ _).symm,
    P.mem_order_iff, P.mem_order_iff]
  simp only [P.matrixPair_matrixUnit]
  simp only [map_inv, Pi.inv_apply]
  exact ⟨fun h r i j => ⟨h.1 r i j, h.2 r i j⟩,
    fun h => ⟨fun r i j => (h r i j).1, fun r i j => (h r i j).2⟩⟩

/-- Completed coordinates are integral exactly on the hyperspecial subgroup. -/
theorem groupMap_mem_KL_iff [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]
    [NeZero n] (g : D.upper.G) :
    P.groupMap g ∈ P.level.KL ↔ g ∈ D.upper.K.subgroup := by
  change P.groupMap g ∈ (cyclicSimilitudeIntegralMap F n P.k).range ↔
    D.upper.matrixUnit g ∈ D.upper.unitary.KH.subgroup
  rw [P.matrixUnit_mem_KH_iff, mem_range_cyclicSimilitudeIntegralMap_iff]
  simp only [mem_range_similitudeIntegralMap_iff]

section Topology

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

private local instance : TopologicalSpace (FractionRing (Integers F)) := frobeniusCompletionTopology F
private local instance : ValuativeRel (FractionRing (Integers F)) := frobeniusCompletionValuativeRel F
private local instance : IsValuativeTopology (FractionRing (Integers F)) :=
  frobeniusCompletion_isValuativeTopology F

theorem continuous_matrixCoord (r : Fin (P.k + 1)) : Continuous (P.matrixCoord r) := by
  change Continuous fun X : D.upper.unitary.R =>
    (D.upper.unitary.matrixCoordinatesHomeomorph.symm X).map (P.coord r)
  exact D.upper.unitary.matrixCoordinatesHomeomorph.symm.continuous.matrix_map
    (P.continuous_coord r)

theorem continuous_groupMap : Continuous P.groupMap := by
  refine continuous_pi fun r => ?_
  change Continuous fun g : D.upper.G =>
    (Units.map (P.matrixCoord r).toMonoidHom (D.upper.matrixUnit g),
      Units.map ((P.coord r).comp D.upper.scalar).toMonoidHom (D.upper.multiplier g))
  refine Continuous.prodMk ?_ ?_
  · exact (Continuous.units_map _ (P.continuous_matrixCoord r)).comp
      D.upper.continuous_matrixUnit
  · have hs : Continuous fun s : D.extension.L => P.coord r (D.upper.scalar s) :=
      (P.continuous_coord r).comp D.upper.scalar_closedEmbedding.continuous
    exact (Continuous.units_map _ hs).comp (continuous_snd.comp continuous_subtype_val)

/-- Entrywise completed coordinates of a matrix and of its conjugate form an embedding. -/
theorem isEmbedding_matrixPair :
    IsEmbedding fun (Y : D.upper.unitary.R) (r : Fin (P.k + 1)) =>
      P.matrixPair r (D.upper.unitary.matrixCoordinates.symm Y) := by
  have hmc := D.upper.unitary.matrixCoordinatesHomeomorph.symm.continuous
  let T : (Fin (P.k + 1) → Matrix (Fin n) (Fin n) (FractionRing (Integers F)) ×
      Matrix (Fin n) (Fin n) (FractionRing (Integers F))) →
      Matrix (Fin n) (Fin n) (Fin (P.k + 1) → FractionRing (Integers F) ×
        FractionRing (Integers F)) :=
    fun y => Matrix.of fun i j r => ((y r).1 i j, (y r).2 i j)
  have hT : Continuous T := by
    refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun r => ?_
    change Continuous fun y : Fin (P.k + 1) → Matrix (Fin n) (Fin n) (FractionRing (Integers F)) ×
      Matrix (Fin n) (Fin n) (FractionRing (Integers F)) => ((y r).1 i j, (y r).2 i j)
    exact ((continuous_fst.comp (continuous_apply r)).matrix_elem i j).prodMk
      ((continuous_snd.comp (continuous_apply r)).matrix_elem i j)
  have hc : Continuous fun (Y : D.upper.unitary.R) (r : Fin (P.k + 1)) =>
      P.matrixPair r (D.upper.unitary.matrixCoordinates.symm Y) := by
    refine continuous_pi fun r => ?_
    change Continuous fun Y : D.upper.unitary.R =>
      ((D.upper.unitary.matrixCoordinatesHomeomorph.symm Y).map (P.coord r),
        (D.upper.unitary.matrixCoordinatesHomeomorph.symm Y).map
          ((P.coord r).comp D.upper.unitary.coefficientConjugation.toRingHom))
    exact (hmc.matrix_map (P.continuous_coord r)).prodMk
      (hmc.matrix_map (P.continuous_coord_conj r))
  refine IsEmbedding.of_comp hc hT ?_
  have he : IsEmbedding fun Y : D.upper.unitary.R =>
      (D.upper.unitary.matrixCoordinatesHomeomorph.symm Y).map P.pairMap :=
    P.isClosedEmbedding_pairMap.isEmbedding.matrix_map.comp
      D.upper.unitary.matrixCoordinatesHomeomorph.symm.isEmbedding
  exact he

/-- The completed coordinates are a topological embedding of the extended similitudes. -/
theorem isEmbedding_groupMap [NeZero n] : IsEmbedding P.groupMap := by
  let Q : (Fin (P.k + 1) → CompletedSimilitudeAmbient F n) →
      (Fin (P.k + 1) → Matrix (Fin n) (Fin n) (FractionRing (Integers F)) ×
        Matrix (Fin n) (Fin n) (FractionRing (Integers F))) ×
      (Fin (P.k + 1) → Matrix (Fin n) (Fin n) (FractionRing (Integers F)) ×
        Matrix (Fin n) (Fin n) (FractionRing (Integers F))) :=
    fun x => (fun r => similitudePair F n (x r), fun r => similitudePair F n (x r)⁻¹)
  have hQ : Continuous Q :=
    (continuous_pi fun r => (continuous_similitudePair F n).comp (continuous_apply r)).prodMk
      (continuous_pi fun r => (continuous_similitudePair F n).comp
        ((continuous_apply r).inv))
  let E := fun (Y : D.upper.unitary.R) (r : Fin (P.k + 1)) =>
    P.matrixPair r (D.upper.unitary.matrixCoordinates.symm Y)
  have hU : IsEmbedding fun u : D.upper.H =>
      ((u : D.upper.unitary.R), ((u⁻¹ : D.upper.H) : D.upper.unitary.R)) :=
    ((Homeomorph.refl D.upper.unitary.R).prodCongr
      MulOpposite.opHomeomorph.symm).isEmbedding.comp Units.isEmbedding_embedProduct
  have hcomp : Q ∘ P.groupMap = Prod.map E E ∘ (fun u : D.upper.H =>
      ((u : D.upper.unitary.R), ((u⁻¹ : D.upper.H) : D.upper.unitary.R))) ∘
        D.upper.matrixUnit := by
    funext g
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · exact (P.matrixPair_matrixUnit g r).symm
    · change similitudePair F n (P.groupMap g r)⁻¹ =
        P.matrixPair r (D.upper.unitary.matrixCoordinates.symm
          ((D.upper.matrixUnit g)⁻¹ : D.upper.H).val)
      rw [← map_inv D.upper.matrixUnit, ← Pi.inv_apply, ← map_inv P.groupMap]
      exact (P.matrixPair_matrixUnit g⁻¹ r).symm
  refine IsEmbedding.of_comp P.continuous_groupMap hQ ?_
  rw [hcomp]
  exact (P.isEmbedding_matrixPair.prodMap P.isEmbedding_matrixPair).comp
    (hU.comp D.upper.isClosedEmbedding_matrixUnit.isEmbedding)

theorem continuous_level_σ : Continuous P.level.σ :=
  continuous_cyclicShiftAut _ (continuous_antidiagonalSimilitudeFrobenius F n) P.k

/-- The extended similitudes are topologically isomorphic to the group `G_E` of the level. -/
def upperEquiv [NeZero n] : D.upper.G ≃ₜ* P.level.GE :=
  subgroupEquivOfIsEmbedding P.groupMap P.isEmbedding_groupMap P.level.GE P.mem_GE_iff

@[simp] theorem upperEquiv_val [NeZero n] (x : D.upper.G) :
    ((P.upperEquiv x : P.level.GE) : Fin (P.k + 1) → CompletedSimilitudeAmbient F n) =
      P.groupMap x := rfl

/-- The base similitudes are topologically isomorphic to the group `G` of the level. -/
def baseEquiv [NeZero n] : D.base.G ≃ₜ* P.level.G :=
  subgroupEquivOfIsEmbedding (P.groupMap.comp D.baseChange)
    (P.isEmbedding_groupMap.comp D.isClosedEmbedding_baseChange.isEmbedding) P.level.G
    P.mem_G_iff

@[simp] theorem baseEquiv_val [NeZero n] (x : D.base.G) :
    ((P.baseEquiv x : P.level.G) : Fin (P.k + 1) → CompletedSimilitudeAmbient F n) =
      P.groupMap (D.baseChange x) := rfl

theorem upperEquiv_action [NeZero n] (x : D.upper.G) :
    P.upperEquiv (D.action x) = P.level.theta P.twist (P.upperEquiv x) :=
  Subtype.ext (P.groupMap_action x)

theorem upperEquiv_norm [NeZero n] (x : D.upper.G) :
    P.level.norm P.twist (P.upperEquiv x) = P.upperEquiv (D.norm x) := by
  change orderedNorm (P.level.theta P.twist) D.degree (P.upperEquiv x) =
    P.upperEquiv (orderedNorm D.action D.degree x)
  exact (orderedNorm_hom P.upperEquiv.toMulEquiv.toMonoidHom D.action (P.level.theta P.twist)
    P.upperEquiv_action D.degree x).symm

theorem upperEquiv_mem_level [NeZero n] (x : D.upper.G) :
    P.upperEquiv x ∈ P.level.KE ↔ x ∈ D.upper.K.subgroup :=
  P.groupMap_mem_KL_iff x

theorem baseEquiv_mem_level [NeZero n] (x : D.base.G) :
    P.baseEquiv x ∈ P.level.K ↔ x ∈ D.base.K.subgroup :=
  (P.groupMap_mem_KL_iff (D.baseChange x)).trans (D.baseChange_mem_upper_K_iff x)

theorem preimage_level_KE [NeZero n] :
    P.upperEquiv.toHomeomorph ⁻¹' (P.level.KE : Set P.level.GE) =
      (D.upper.K.subgroup : Set D.upper.G) :=
  Set.ext P.upperEquiv_mem_level

theorem isCompact_level_KE [NeZero n] : IsCompact (P.level.KE : Set P.level.GE) := by
  rw [← P.upperEquiv.toHomeomorph.isCompact_preimage, P.preimage_level_KE]
  exact D.upper.K.isCompact

theorem isOpen_level_KE [NeZero n] : IsOpen (P.level.KE : Set P.level.GE) := by
  apply P.upperEquiv.toHomeomorph.isOpen_preimage.mp
  rw [P.preimage_level_KE]
  exact D.upper.K.openSubgroup.isOpen

theorem locallyCompactSpace_level_GE [NeZero n] : LocallyCompactSpace P.level.GE :=
  P.upperEquiv.toHomeomorph.locallyCompactSpace_iff.mp inferInstance

theorem secondCountableTopology_level_GE [NeZero n] : SecondCountableTopology P.level.GE := by
  let := D.secondCountableTopology_upper_G
  exact P.upperEquiv.symm.toHomeomorph.secondCountableTopology

end Topology

end FieldCompletedCoordinates

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
