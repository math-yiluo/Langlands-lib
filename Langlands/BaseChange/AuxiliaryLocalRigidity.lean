import Langlands.BaseChange.AuxiliaryResidueRigidity
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.Algebra.Ring.Compact

/-!
# The inducing subgroup and the rigid support set over a local field

Let `K` be a nonarchimedean local field with ring of integers `O`, uniformizer `ϖ`, and let
`ζ ∈ M_n(O)` have a reduction satisfying `ResidueRigidity.IsRigidResidue`. For `a ≥ 1` this
module defines

* `inducingIntegral ζ a`: the integral invertible matrices `g` such that `g` and `g⁻¹` are,
  modulo `ϖ^a`, polynomials in `ζ`;
* `inducingCore ζ a`: its image in `GL_n(K)`, a compact open subgroup;
* `supportSet ζ ϖ a`: the matrices `z s` with `z ∈ Kˣ` and `s ∈ M_n(O)`, `s ≡ u ζ` modulo
  `ϖ^a` for a unit `u`;

and proves that conjugation by `inducingCore` preserves the support set. For `n` nonempty,
`a ≥ 1` and the reduction of `ζ` satisfying `IsRigidResidue`, it also proves that a conjugator
between two elements of the support set lies in `Kˣ · inducingCore`. This is an analogue, for
the scalar-congruence support set used here, of Lemma 2 of Henniart–Herb, Appendix A.2 (printed
p. 187), proved in A.5 (printed p. 189). It is not claimed for the set `ζ U_{E'} K_a` printed in
A.2.
-/

noncomputable section

open Polynomial ValuativeRel Topology

namespace Langlands.BaseChange.ResidueRigidity

universe u v

section LocalField

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {n : Type v} [Fintype n] [DecidableEq n]

/-- A uniformizer and the residue map of a nonarchimedean local field satisfy `ResidueData`. -/
theorem residueData_of_irreducible {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    ResidueData (IsLocalRing.residue 𝒪[K]) ϖ where
  ne_zero := hϖ.ne_zero
  map_eq_zero_iff a := by
    rw [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  surjective := IsLocalRing.residue_surjective
  isUnit_of_map_ne_zero a h := by
    by_contra hu
    exact h ((IsLocalRing.residue_eq_zero_iff a).2 hu)

/-- The inclusion `GL_n(O) → GL_n(K)`. -/
abbrev integralMap : Matrix.GeneralLinearGroup n 𝒪[K] →* Matrix.GeneralLinearGroup n K :=
  Matrix.GeneralLinearGroup.map (𝒪[K].subtype : 𝒪[K] →+* K)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem integralMap_val (g : Matrix.GeneralLinearGroup n 𝒪[K]) :
    ((integralMap g : Matrix.GeneralLinearGroup n K) : Matrix n n K) =
      (g : Matrix n n 𝒪[K]).map Subtype.val :=
  rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem integralMap_injective :
    Function.Injective (integralMap (K := K) (n := n)) := by
  intro g h e
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply Subtype.val_injective
  exact congrArg (fun a : Matrix.GeneralLinearGroup n K => a i j) e

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem mem_range_integralMap_iff (g : Matrix.GeneralLinearGroup n K) :
    g ∈ (integralMap (K := K) (n := n)).range ↔
      (∀ i j, g i j ∈ 𝒪[K]) ∧ (∀ i j, g⁻¹ i j ∈ 𝒪[K]) := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j => (h i j).property, fun i j => ?_⟩
    rw [← map_inv]
    exact (h⁻¹ i j).property
  · rintro ⟨hg, hi⟩
    let A : Matrix n n 𝒪[K] := fun i j => ⟨g i j, hg i j⟩
    let B : Matrix n n 𝒪[K] := fun i j => ⟨g⁻¹ i j, hi i j⟩
    have hmap : ∀ X Y : Matrix n n 𝒪[K], X.map 𝒪[K].subtype = Y.map 𝒪[K].subtype → X = Y := by
      intro X Y hXY
      exact Matrix.ext fun i j => Subtype.val_injective (congrFun (congrFun hXY i) j)
    have hab : A * B = 1 := by
      apply hmap
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero 𝒪[K].subtype) (map_one 𝒪[K].subtype)]
      change ((g * g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) = 1
      rw [mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    have hba : B * A = 1 := by
      apply hmap
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero 𝒪[K].subtype) (map_one 𝒪[K].subtype)]
      change ((g⁻¹ * g : Matrix.GeneralLinearGroup n K) : Matrix n n K) = 1
      rw [inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
    exact ⟨⟨A, B, hab, hba⟩, Matrix.GeneralLinearGroup.ext (fun _ _ => rfl)⟩

theorem isOpenEmbedding_integralMap :
    IsOpenEmbedding (integralMap (K := K) (n := n)) where
  toIsEmbedding := IsEmbedding.generalLinearGroup_map IsEmbedding.subtypeVal
  isOpen_range := by
    have hO : IsOpen ((𝒪[K] : Subring K) : Set K) := Valuation.isOpen_integer (v := valuation K)
    have hset : Set.range (integralMap (K := K) (n := n)) =
        (⋂ i, ⋂ j, {g : Matrix.GeneralLinearGroup n K | g i j ∈ 𝒪[K]}) ∩
          (⋂ i, ⋂ j, {g : Matrix.GeneralLinearGroup n K | g⁻¹ i j ∈ 𝒪[K]}) := by
      ext g
      have := mem_range_integralMap_iff g
      simp only [MonoidHom.mem_range] at this
      simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, this]
    rw [hset]
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite fun i =>
        isOpen_iInter_of_finite fun j => hO.preimage (by fun_prop)
    · exact isOpen_iInter_of_finite fun i =>
        isOpen_iInter_of_finite fun j => hO.preimage (by fun_prop)

/-- The ideal `ϖ^a O`. -/
abbrev levelIdeal (ϖ : 𝒪[K]) (a : ℕ) : Ideal 𝒪[K] := Ideal.span {ϖ ^ a}

omit [Fintype n] [DecidableEq n] in
theorem levelIdeal_eq {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) :
    levelIdeal ϖ a = IsLocalRing.maximalIdeal 𝒪[K] ^ a := by
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype n] [DecidableEq n] in
theorem map_eq_zero_iff_exists_smul {ϖ : 𝒪[K]} (a : ℕ) (A : Matrix n n 𝒪[K]) :
    A.map (Ideal.Quotient.mk (levelIdeal ϖ a)) = 0 ↔ ∃ B : Matrix n n 𝒪[K], A = ϖ ^ a • B := by
  constructor
  · intro h
    have hd : ∀ i j, ∃ c, A i j = ϖ ^ a * c := fun i j => by
      have := congrFun (congrFun h i) j
      simp only [Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton'] at this
      obtain ⟨c, hc⟩ := this
      exact ⟨c, by rw [← hc, mul_comm]⟩
    choose B hB using hd
    exact ⟨Matrix.of B, by ext i j; simp [hB i j]⟩
  · rintro ⟨B, rfl⟩
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- The subalgebra of `M_n(O/I)` generated by the reduction of `ζ`. -/
def residueAdjoin (ζ : Matrix n n 𝒪[K]) (I : Ideal 𝒪[K]) :
    Subalgebra (𝒪[K] ⧸ I) (Matrix n n (𝒪[K] ⧸ I)) :=
  Algebra.adjoin (𝒪[K] ⧸ I) {ζ.map (Ideal.Quotient.mk I)}

/-- The integral matrices `g` such that `g` and `g⁻¹` are, modulo `I`, polynomials in `ζ`. -/
def inducingIntegral (ζ : Matrix n n 𝒪[K]) (I : Ideal 𝒪[K]) :
    Subgroup (Matrix.GeneralLinearGroup n 𝒪[K]) :=
  (residueAdjoin ζ I).toSubmonoid.units.comap
    (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I))

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem mem_inducingIntegral (ζ : Matrix n n 𝒪[K]) (I : Ideal 𝒪[K])
    (g : Matrix.GeneralLinearGroup n 𝒪[K]) :
    g ∈ inducingIntegral ζ I ↔
      (g : Matrix n n 𝒪[K]).map (Ideal.Quotient.mk I) ∈ residueAdjoin ζ I ∧
        ((g⁻¹ : Matrix.GeneralLinearGroup n 𝒪[K]) : Matrix n n 𝒪[K]).map
          (Ideal.Quotient.mk I) ∈ residueAdjoin ζ I := by
  rw [inducingIntegral, Subgroup.mem_comap, Submonoid.mem_units_iff, ← map_inv]
  rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem ker_le_inducingIntegral (ζ : Matrix n n 𝒪[K]) (I : Ideal 𝒪[K]) :
    (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker ≤
      inducingIntegral ζ I := by
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  rw [inducingIntegral, Subgroup.mem_comap, hg]
  exact (residueAdjoin ζ I).toSubmonoid.units.one_mem

theorem isOpen_inducingIntegral (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (a : ℕ) :
    IsOpen (inducingIntegral ζ (levelIdeal ϖ a) :
      Set (Matrix.GeneralLinearGroup n 𝒪[K])) := by
  have hI : IsOpen ((levelIdeal ϖ a : Ideal 𝒪[K]) : Set 𝒪[K]) := by
    rw [levelIdeal_eq hϖ]
    exact IsLocalRing.isOpen_maximalIdeal_pow 𝒪[K] a
  refine Subgroup.isOpen_mono (ker_le_inducingIntegral ζ _) ?_
  have hset : ((Matrix.GeneralLinearGroup.map (n := n)
      (Ideal.Quotient.mk (levelIdeal ϖ a))).ker : Set (Matrix.GeneralLinearGroup n 𝒪[K])) =
      ⋂ i, ⋂ j, {g : Matrix.GeneralLinearGroup n 𝒪[K] |
        g i j - (1 : Matrix n n 𝒪[K]) i j ∈ levelIdeal ϖ a} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h i j
      have := congrArg (fun x : Matrix.GeneralLinearGroup n (𝒪[K] ⧸ levelIdeal ϖ a) => x i j) h
      rw [← Ideal.Quotient.eq]
      simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply] using this
    · intro h
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      have := (Ideal.Quotient.eq).2 (h i j)
      simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply] using this
  rw [hset]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => hI.preimage (by fun_prop)

/-- The compact open subgroup `J₀` of `GL_n(K)`: the image of `inducingIntegral ζ (ϖ^a)`. -/
def inducingCore (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) :
    OpenSubgroup (Matrix.GeneralLinearGroup n K) where
  toSubgroup := (inducingIntegral ζ (levelIdeal ϖ a)).map integralMap
  isOpen' := isOpenEmbedding_integralMap.isOpenMap _ (isOpen_inducingIntegral ζ hϖ a)

theorem mem_inducingCore (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ)
    (g : Matrix.GeneralLinearGroup n 𝒪[K]) :
    integralMap g ∈ inducingCore ζ hϖ a ↔ g ∈ inducingIntegral ζ (levelIdeal ϖ a) :=
  Subgroup.mem_map_iff_mem integralMap_injective

theorem isCompact_inducingCore (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (a : ℕ) :
    IsCompact (inducingCore ζ hϖ a : Set (Matrix.GeneralLinearGroup n K)) := by
  have : T2Space K := by
    let := IsTopologicalAddGroup.rightUniformSpace K
    have := isUniformAddGroup_of_addCommGroup (G := K)
    infer_instance
  have : CompactSpace (Matrix n n 𝒪[K]) := inferInstanceAs (CompactSpace (n → n → 𝒪[K]))
  have hclosed := (inducingIntegral ζ (levelIdeal ϖ a)).isClosed_of_isOpen
    (isOpen_inducingIntegral ζ hϖ a)
  exact hclosed.isCompact.image (Continuous.generalLinearGroup_map continuous_subtype_val)

/-- The rigid support set: the matrices `z s` with `z ∈ Kˣ` and `s ∈ M_n(O)` congruent to
`u ζ` modulo `ϖ^a` for a unit `u`. -/
def supportSet (ζ : Matrix n n 𝒪[K]) (ϖ : 𝒪[K]) (a : ℕ) :
    Set (Matrix.GeneralLinearGroup n K) :=
  {s | ∃ (z : Kˣ) (s' : Matrix n n 𝒪[K]) (u : 𝒪[K]ˣ) (B : Matrix n n 𝒪[K]),
    (s : Matrix n n K) = (z : K) • s'.map 𝒪[K].subtype ∧ s' - (u : 𝒪[K]) • ζ = ϖ ^ a • B}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype n] [DecidableEq n] in
theorem map_subtype_injective :
    Function.Injective (fun X : Matrix n n 𝒪[K] => X.map 𝒪[K].subtype) := by
  intro X Y hXY
  exact Matrix.ext fun i j => Subtype.val_injective (congrFun (congrFun hXY i) j)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem commute_of_mem_residueAdjoin {ζ : Matrix n n 𝒪[K]} {I : Ideal 𝒪[K]}
    {P : Matrix n n (𝒪[K] ⧸ I)} (hP : P ∈ residueAdjoin ζ I) :
    Commute P (ζ.map (Ideal.Quotient.mk I)) := by
  rw [residueAdjoin, Algebra.adjoin_singleton_eq_range_aeval] at hP
  obtain ⟨p, rfl⟩ := hP
  exact commute_aeval_self _ p

/-- Conjugation by `inducingCore` preserves the support set. -/
theorem conj_mem_supportSet (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ)
    {x : Matrix.GeneralLinearGroup n K} (hx : x ∈ supportSet ζ ϖ a)
    {k : Matrix.GeneralLinearGroup n K} (hk : k ∈ inducingCore ζ hϖ a) :
    k⁻¹ * x * k ∈ supportSet ζ ϖ a := by
  obtain ⟨z, s', u, B, hxs, hsB⟩ := hx
  obtain ⟨k', hk', rfl⟩ := Subgroup.mem_map.1 hk
  rw [mem_inducingIntegral] at hk'
  set I := levelIdeal ϖ a
  set Kp : Matrix n n 𝒪[K] := (k' : Matrix n n 𝒪[K])
  set Ki : Matrix n n 𝒪[K] := ((k'⁻¹ : Matrix.GeneralLinearGroup n 𝒪[K]) : Matrix n n 𝒪[K])
  have hKiKp : Ki * Kp = 1 := by
    change ((k'⁻¹ * k' : Matrix.GeneralLinearGroup n 𝒪[K]) : Matrix n n 𝒪[K]) = 1
    rw [inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hred : (Ki * s' * Kp - (u : 𝒪[K]) • ζ).map (Ideal.Quotient.mk I) = 0 := by
    set π := (Ideal.Quotient.mk I).mapMatrix (m := n)
    have hs' : π s' = (Ideal.Quotient.mk I (u : 𝒪[K])) • π ζ := by
      have h1 : π (s' - (u : 𝒪[K]) • ζ) = 0 := (map_eq_zero_iff_exists_smul a _).2 ⟨B, hsB⟩
      rw [map_sub, sub_eq_zero] at h1
      rw [h1]
      ext i j
      simp [π]
    have hc : Commute (π Kp) (π ζ) := commute_of_mem_residueAdjoin hk'.1
    change π (Ki * s' * Kp - (u : 𝒪[K]) • ζ) = 0
    rw [map_sub, map_mul, map_mul, hs', Matrix.mul_smul, Matrix.smul_mul, mul_assoc, hc.symm.eq,
      ← mul_assoc, ← map_mul, hKiKp, map_one, one_mul]
    rw [sub_eq_zero]
    ext i j
    simp [π]
  obtain ⟨B', hB'⟩ := (map_eq_zero_iff_exists_smul a _).1 hred
  refine ⟨z, Ki * s' * Kp, u, B', ?_, hB'⟩
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hxs, ← map_inv,
    integralMap_val, integralMap_val, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.map_mul, Matrix.map_mul]
  rfl

omit [DecidableEq n] in
/-- A nonzero matrix over `K` is a nonzero scalar times an integral matrix with nonzero
reduction: divide by an entry of maximal valuation. -/
theorem exists_integral_scaling (g : Matrix n n K) (hg : g ≠ 0) :
    ∃ (c : K) (G : Matrix n n 𝒪[K]), c ≠ 0 ∧ g = c • G.map 𝒪[K].subtype ∧
      G.map (IsLocalRing.residue 𝒪[K]) ≠ 0 := by
  classical
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, g i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (Matrix.ext h)
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : n × n => valuation K (g p.1 p.2)) ⟨(i₀, j₀), Finset.mem_univ _⟩
  set c := g p.1 p.2 with hcdef
  have hc : c ≠ 0 := by
    intro h0
    apply hij
    have := hp (i₀, j₀) (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact (map_eq_zero _).1 (le_antisymm this zero_le)
  have hvc : 0 < valuation K c := by
    rw [zero_lt_iff]
    exact (_root_.map_ne_zero _).2 hc
  have hint : ∀ i j, c⁻¹ * g i j ∈ 𝒪[K] := by
    intro i j
    rw [Valuation.mem_integer_iff, map_mul, map_inv₀, inv_mul_le_iff₀ hvc, mul_one]
    exact hp (i, j) (Finset.mem_univ _)
  refine ⟨c, Matrix.of fun i j => ⟨c⁻¹ * g i j, hint i j⟩, hc, ?_, ?_⟩
  · ext i j
    simp [mul_inv_cancel_left₀ hc]
  · intro h
    have h1 := congrFun (congrFun h p.1) p.2
    have hone : (⟨c⁻¹ * g p.1 p.2, hint p.1 p.2⟩ : 𝒪[K]) = 1 :=
      Subtype.ext (by simp [← hcdef, inv_mul_cancel₀ hc])
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply] at h1
    rw [hone, map_one] at h1
    exact one_ne_zero h1

omit [Fintype n] [DecidableEq n] in
theorem map_residue_of_congr {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a)
    {ζ s : Matrix n n 𝒪[K]} {u : 𝒪[K]} {B : Matrix n n 𝒪[K]}
    (h : s - u • ζ = ϖ ^ a • B) :
    s.map (IsLocalRing.residue 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] u • ζ.map (IsLocalRing.residue 𝒪[K]) := by
  have hR := residueData_of_irreducible hϖ
  have h1 := map_smul_pow_eq_zero hR ha B
  rw [← h, Matrix.map_sub _ (map_sub _), sub_eq_zero] at h1
  rw [h1]
  ext i j
  simp

theorem isUnit_of_congr [Nonempty n] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a)
    {ζ s : Matrix n n 𝒪[K]} {e M : ℕ}
    (hζ : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[K])) e M) (u : 𝒪[K]ˣ)
    {B : Matrix n n 𝒪[K]} (h : s - (u : 𝒪[K]) • ζ = ϖ ^ a • B) : IsUnit s := by
  have hR := residueData_of_irreducible hϖ
  apply isUnit_of_isUnit_map hR
  rw [map_residue_of_congr hϖ ha h]
  have hM0 : M ≠ 0 := fun h => hζ.natCast_ne_zero (by simp [h])
  have hZu : IsUnit (ζ.map (IsLocalRing.residue 𝒪[K])) := by
    obtain ⟨M', hM'⟩ := Nat.exists_eq_succ_of_ne_zero hM0
    have h1 := hζ.pow_eq_one
    rw [hM'] at h1
    exact ⟨⟨_, _ ^ M', by rw [← pow_succ']; exact h1, by rw [← pow_succ]; exact h1⟩, rfl⟩
  have hu : IsUnit (IsLocalRing.residue 𝒪[K] (u : 𝒪[K])) := u.isUnit.map _
  rw [Algebra.smul_def]
  exact (hu.map (algebraMap 𝓀[K] (Matrix n n 𝓀[K]))).mul hZu

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem map_aeval_ringHom {S : Type*} [CommRing S] (f : 𝒪[K] →+* S) (ζ : Matrix n n 𝒪[K])
    (R : 𝒪[K][X]) : (aeval ζ R).map f = aeval (ζ.map f) (R.map f) := by
  have hc : (f.mapMatrix : Matrix n n 𝒪[K] →+* Matrix n n S).comp
      (algebraMap 𝒪[K] (Matrix n n 𝒪[K])) = (algebraMap S (Matrix n n S)).comp f := by
    apply RingHom.ext
    intro a
    ext i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  change f.mapMatrix (aeval ζ R) = _
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂, hc, Polynomial.eval₂_map]
  rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem map_mem_residueAdjoin_of_congr {ζ A : Matrix n n 𝒪[K]} {ϖ : 𝒪[K]} {a : ℕ}
    {R : 𝒪[K][X]} {B : Matrix n n 𝒪[K]} (h : A - aeval ζ R = ϖ ^ a • B) :
    A.map (Ideal.Quotient.mk (levelIdeal ϖ a)) ∈ residueAdjoin ζ (levelIdeal ϖ a) := by
  have h0 := (map_eq_zero_iff_exists_smul a _).2 ⟨B, h⟩
  rw [Matrix.map_sub _ (map_sub _), sub_eq_zero, map_aeval_ringHom] at h0
  rw [h0]
  exact Polynomial.aeval_mem_adjoin_singleton _ _

/-- **Rigidity of the support set** (compare Lemma 2 of Henniart–Herb, A.2, proved in A.5).
Let `n` be nonempty, `a ≥ 1`, and let the reduction of `ζ` satisfy `IsRigidResidue`. If `x`
and `g⁻¹ x g` both lie in `supportSet ζ ϖ a`, then `g = z k` with `z ∈ Kˣ` scalar and
`k ∈ inducingCore ζ hϖ a`. -/
theorem rigid_supportSet [Nonempty n] {ζ : Matrix n n 𝒪[K]} {e M : ℕ}
    (hζ : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[K])) e M) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a) {x : Matrix.GeneralLinearGroup n K}
    (hx : x ∈ supportSet ζ ϖ a) (g : Matrix.GeneralLinearGroup n K)
    (hg : g⁻¹ * x * g ∈ supportSet ζ ϖ a) :
    ∃ z : Kˣ, ∃ k ∈ inducingCore ζ hϖ a, g = Matrix.GeneralLinearGroup.scalar n z * k := by
  classical
  have hR := residueData_of_irreducible hϖ
  obtain ⟨z₁, s₁, u₁, B₁, hx₁, hs₁⟩ := hx
  obtain ⟨z₂, s₂, u₂, B₂, hx₂, hs₂⟩ := hg
  set sub : 𝒪[K] →+* K := 𝒪[K].subtype with hsub
  set G : Matrix n n K := (g : Matrix n n K) with hGdef
  have hxg : (x : Matrix n n K) * G = G * ((g⁻¹ * x * g : Matrix.GeneralLinearGroup n K) :
      Matrix n n K) := by
    have h : x * g = g * (g⁻¹ * x * g) := by group
    exact congrArg (fun y : Matrix.GeneralLinearGroup n K => (y : Matrix n n K)) h
  rw [hx₁, hx₂] at hxg
  have hGu : IsUnit G := g.isUnit
  have hGne : G ≠ 0 := hGu.ne_zero
  obtain ⟨c, G', hc, hG, hG0⟩ := exists_integral_scaling G hGne
  set S₁ := s₁.map sub
  set S₂ := s₂.map sub
  set GK := G'.map sub
  set t : K := (z₂ : K) * (z₁ : K)⁻¹ with htdef
  have hz₁ : (z₁ : K) ≠ 0 := z₁.ne_zero
  have heqK : S₁ * GK = t • (GK * S₂) := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_smul] at hxg
    have := congrArg (fun A => ((z₁ : K) * c)⁻¹ • A) hxg
    simp only [smul_smul] at this
    rw [inv_mul_cancel₀ (mul_ne_zero hz₁ hc), one_smul] at this
    rw [this, htdef]
    congr 1
    field_simp
  -- determinants
  have hs₁u : IsUnit s₁ := isUnit_of_congr hϖ ha hζ u₁ hs₁
  have hs₂u : IsUnit s₂ := isUnit_of_congr hϖ ha hζ u₂ hs₂
  have hdet₁ : IsUnit s₁.det := (Matrix.isUnit_iff_isUnit_det _).1 hs₁u
  have hdet₂ : IsUnit s₂.det := (Matrix.isUnit_iff_isUnit_det _).1 hs₂u
  have hdetG : GK.det ≠ 0 := by
    intro h0
    have h1 : G.det = 0 := by rw [hG, Matrix.det_smul, h0, mul_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hGu).ne_zero h1
  have hdeteq : S₁.det = t ^ Fintype.card n * S₂.det := by
    have := congrArg Matrix.det heqK
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul] at this
    have h2 : S₁.det * GK.det = (t ^ Fintype.card n * S₂.det) * GK.det := by
      rw [this]; ring
    exact mul_right_cancel₀ hdetG h2
  have hint := Valuation.integer.integers (valuation K)
  have hv₁ : valuation K S₁.det = 1 := by
    rw [show S₁.det = sub s₁.det from (RingHom.map_det sub s₁).symm]
    exact hint.isUnit_iff_valuation_eq_one.1 hdet₁
  have hv₂ : valuation K S₂.det = 1 := by
    rw [show S₂.det = sub s₂.det from (RingHom.map_det sub s₂).symm]
    exact hint.isUnit_iff_valuation_eq_one.1 hdet₂
  have hN : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  have hvt : valuation K t = 1 := by
    have hpow : valuation K t ^ Fintype.card n = 1 := by
      have := congrArg (valuation K) hdeteq
      rw [map_mul, map_pow, hv₁, hv₂, mul_one] at this
      exact this.symm
    rcases lt_trichotomy (valuation K t) 1 with h | h | h
    · exact absurd hpow (pow_lt_one₀ zero_le h hN).ne
    · exact h
    · exact absurd hpow (one_lt_pow₀ h hN).ne'
  have htO : t ∈ 𝒪[K] := (Valuation.mem_integer_iff _ _).2 hvt.le
  set tO : 𝒪[K] := ⟨t, htO⟩ with htOdef
  have htOu : IsUnit tO := hint.isUnit_iff_valuation_eq_one.2 hvt
  -- the equation over `O`
  have heqO : G' * (tO • s₂) = s₁ * G' := by
    apply map_subtype_injective
    change (G' * (tO • s₂)).map sub = (s₁ * G').map sub
    rw [Matrix.map_mul, Matrix.map_mul]
    change GK * (tO • s₂).map sub = S₁ * GK
    rw [heqK]
    have : (tO • s₂).map sub = t • S₂ := by
      ext i j
      simp [S₂, htOdef, sub]
    rw [this, Matrix.mul_smul]
  have hx' : tO • s₂ - (tO * (u₂ : 𝒪[K])) • ζ = ϖ ^ a • (tO • B₂) := by
    rw [mul_smul, ← smul_sub, hs₂, smul_comm]
  obtain ⟨hGu', ⟨R, B, hRB⟩, -⟩ := rigidity hR hζ (htOu.mul u₂.isUnit) u₁.isUnit ha hx' hs₁
    heqO hG0
  set Gu := hGu'.unit
  set Gi : Matrix n n 𝒪[K] := ((Gu⁻¹ : (Matrix n n 𝒪[K])ˣ) : Matrix n n 𝒪[K]) with hGidef
  have hGiG : Gi * G' = 1 := Gu.inv_mul
  have hGGi : G' * Gi = 1 := Gu.mul_inv
  have heqO' : Gi * s₁ = (tO • s₂) * Gi := by
    calc Gi * s₁ = Gi * (s₁ * G') * Gi := by
          rw [mul_assoc Gi (s₁ * G') Gi, mul_assoc s₁ G' Gi, hGGi, mul_one]
      _ = Gi * (G' * (tO • s₂)) * Gi := by rw [heqO]
      _ = (tO • s₂) * Gi := by rw [← mul_assoc, hGiG, one_mul]
  have hGi0 : Gi.map (IsLocalRing.residue 𝒪[K]) ≠ 0 := by
    intro h0
    have h1 := congrArg (Matrix.map · (IsLocalRing.residue 𝒪[K])) hGGi
    rw [Matrix.map_mul, h0, mul_zero,
      Matrix.map_one _ (map_zero _) (map_one _)] at h1
    exact zero_ne_one h1
  obtain ⟨-, ⟨R', B', hR'B'⟩, -⟩ := rigidity hR hζ u₁.isUnit (htOu.mul u₂.isUnit) ha hs₁ hx'
    heqO' hGi0
  let Gl : Matrix.GeneralLinearGroup n 𝒪[K] := Gu
  have hGl : Gl ∈ inducingIntegral ζ (levelIdeal ϖ a) := by
    rw [mem_inducingIntegral]
    exact ⟨map_mem_residueAdjoin_of_congr hRB, map_mem_residueAdjoin_of_congr hR'B'⟩
  refine ⟨Units.mk0 c hc, integralMap Gl, (mem_inducingCore ζ hϖ a Gl).2 hGl, ?_⟩
  apply Units.ext
  rw [Units.val_mul, integralMap_val]
  change G = _
  rw [hG]
  ext i j
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.diagonal_mul, Gl, Gu,
    GK, sub]

end LocalField

end Langlands.BaseChange.ResidueRigidity
