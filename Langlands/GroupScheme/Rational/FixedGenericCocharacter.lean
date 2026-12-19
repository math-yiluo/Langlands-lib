import Langlands.GroupScheme.Rational.FixedSubtorusReflections
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.GenericCocharacter
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # A fixed generic cocharacter of a maximal split torus -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Langlands.GroupScheme

namespace FixedSubtorusReflection

open RealTorusSpace

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {s : S.toGrp ⟶ G} [Mono s.hom.hom.left]

/-- If the real cocharacter space is the sum of the central directions and the span of the real
coroots, then every cocharacter `ν` has an integral combination of coroots with the same signs
as `ν` on the roots where `ν` does not vanish. -/
theorem exists_coroot_combination (D : RelativeRootReflectionData s) [Fintype (relativeRoots s)]
    (hcompl : Codisjoint (relativeCentralDirections s) D.realCorootSpan)
    (ν : cocharacterLattice S) :
    ∃ c : relativeRoots s → ℤ, ∀ β : relativeRoots s,
      (0 < latticePairing S β.val ν →
        0 < latticePairing S β.val (∑ α, c α • D.coroot α)) ∧
      (latticePairing S β.val ν < 0 →
        latticePairing S β.val (∑ α, c α • D.coroot α) < 0) := by
  have hmem : (1 : ℝ) ⊗ₜ[ℤ] ν ∈ relativeCentralDirections s ⊔ D.realCorootSpan := by
    rw [hcompl.eq_top]
    exact Submodule.mem_top
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  have hpair : ∀ β : relativeRoots s, (latticePairing S β.val ν : ℝ) =
      ∑ α, r α * (latticePairing S β.val (D.coroot α) : ℝ) := by
    intro β
    have h1 : eval S β.val ((1 : ℝ) ⊗ₜ[ℤ] ν) = eval S β.val x + eval S β.val y := by
      rw [← map_add, hxy]
    rw [eval_tmul, one_mul, (mem_relativeCentralDirections s x).mp hx β.val β.property,
      zero_add, ← hr, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    change eval S β.val ((1 : ℝ) ⊗ₜ[ℤ] D.coroot α) = _
    rw [eval_tmul, one_mul]
  let B : ℝ := ∑ β : relativeRoots s, ∑ α : relativeRoots s,
    |(latticePairing S β.val (D.coroot α) : ℝ)|
  let K : ℕ := ⌈B⌉₊ + 1
  have hKB : B < K := by
    have := Nat.le_ceil B
    simp only [K, Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨fun α => ⌊(K : ℝ) * r α⌋, fun β => ?_⟩
  have hsum : (latticePairing S β.val (∑ α, ⌊(K : ℝ) * r α⌋ • D.coroot α) : ℝ) =
      ∑ α, (⌊(K : ℝ) * r α⌋ : ℝ) * latticePairing S β.val (D.coroot α) := by
    rw [map_sum]
    push_cast
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_zsmul, smul_eq_mul]
    push_cast
    rfl
  have hBβ : ∑ α : relativeRoots s, |(latticePairing S β.val (D.coroot α) : ℝ)| ≤ B :=
    Finset.single_le_sum (f := fun β : relativeRoots s => ∑ α : relativeRoots s,
      |(latticePairing S β.val (D.coroot α) : ℝ)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ β)
  have hbound : |(latticePairing S β.val (∑ α, ⌊(K : ℝ) * r α⌋ • D.coroot α) : ℝ) -
      K * latticePairing S β.val ν| < K := by
    rw [hsum, hpair, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hBβ hKB)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    have hfl : |(⌊(K : ℝ) * r α⌋ : ℝ) - K * r α| ≤ 1 := by
      have h1 := Int.floor_le ((K : ℝ) * r α)
      have h2 := Int.sub_one_lt_floor ((K : ℝ) * r α)
      rw [abs_le]
      constructor <;> linarith
    have heq : (⌊(K : ℝ) * r α⌋ : ℝ) * latticePairing S β.val (D.coroot α) -
        K * (r α * latticePairing S β.val (D.coroot α)) =
        ((⌊(K : ℝ) * r α⌋ : ℝ) - K * r α) * latticePairing S β.val (D.coroot α) := by ring
    rw [heq, abs_mul]
    calc |(⌊(K : ℝ) * r α⌋ : ℝ) - K * r α| * |(latticePairing S β.val (D.coroot α) : ℝ)|
        ≤ 1 * |(latticePairing S β.val (D.coroot α) : ℝ)| :=
          mul_le_mul_of_nonneg_right hfl (abs_nonneg _)
      _ = |(latticePairing S β.val (D.coroot α) : ℝ)| := one_mul _
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  rw [abs_lt] at hbound
  constructor
  · intro hb
    have hb1 : (1 : ℝ) ≤ latticePairing S β.val ν := by exact_mod_cast hb
    have h : (0 : ℝ) < latticePairing S β.val (∑ α, ⌊(K : ℝ) * r α⌋ • D.coroot α) := by
      nlinarith [mul_le_mul_of_nonneg_left hb1 hK]
    exact_mod_cast h
  · intro hb
    have hb1 : (latticePairing S β.val ν : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hb
    have h : (latticePairing S β.val (∑ α, ⌊(K : ℝ) * r α⌋ • D.coroot α) : ℝ) < 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hb1 hK]
    exact_mod_cast h

/-- Averaging an integral combination of coroots along an automorphism `σS` of `S` that permutes
the roots and the coroots gives a `σS`-fixed cocharacter, which does not vanish on any root if
the signs of the original combination on the roots are `σS`-invariant. -/
theorem exists_fixed_of_coroot_combination (D : RelativeRootReflectionData s)
    [Fintype (relativeRoots s)] (σS : S ≅ S) (e : relativeRoots s ≃ relativeRoots s)
    (he : ∀ γ, (e γ).val = σS.hom ≫ γ.val)
    (hcoe : ∀ γ, D.coroot (e γ) ≫ σS.hom = D.coroot γ)
    (c : relativeRoots s → ℤ)
    (h0 : ∀ β : relativeRoots s, latticePairing S β.val (∑ α, c α • D.coroot α) ≠ 0)
    (hsign : ∀ β : relativeRoots s, 0 < latticePairing S β.val (∑ α, c α • D.coroot α) ↔
      0 < latticePairing S (e β).val (∑ α, c α • D.coroot α)) :
    ∃ z : cocharacterLattice S, z ≫ σS.hom = z ∧
      ∀ β : relativeRoots s, latticePairing S β.val z ≠ 0 := by
  set y := ∑ α, c α • D.coroot α with hy
  let φ : cocharacterLattice S →ₗ[ℤ] cocharacterLattice S :=
    { toFun := fun ν => ν ≫ σS.hom
      map_add' := fun a b => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun n a => by
        simp only [Preadditive.zsmul_comp, RingHom.id_apply] }
  have hφ : ∀ ν, φ ν = ν ≫ σS.hom := fun _ => rfl
  let N := orderOf e
  have hN : 0 < N := orderOf_pos e
  have heN : e^[N] = id := by
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  -- pairings with iterates
  have hpairIter : ∀ (i : ℕ) (β : relativeRoots s) (ν : cocharacterLattice S),
      latticePairing S β.val (φ^[i] ν) = latticePairing S (e^[i] β).val ν := by
    intro i
    induction i with
    | zero => intro β ν; rfl
    | succ i ih =>
      intro β ν
      rw [Function.iterate_succ_apply', hφ, ← latticePairing_comp, ← he, ih,
        Function.iterate_succ_apply]
  -- iterates of coroots
  have hcorIter : ∀ (i : ℕ) (γ : relativeRoots s), φ^[i] (D.coroot (e^[i] γ)) = D.coroot γ := by
    intro i
    induction i with
    | zero => intro γ; rfl
    | succ i ih =>
      intro γ
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hφ, hcoe, ih]
  have hyN : φ^[N] y = y := by
    have hlin : ∀ (i : ℕ) (ν : cocharacterLattice S), φ^[i] ν = (φ ^ i) ν := fun i ν =>
      (Module.End.pow_apply φ i ν).symm
    rw [hlin, hy, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_zsmul, ← hlin]
    congr 1
    have := hcorIter N α
    rw [heN] at this
    exact this
  have hsignIter : ∀ (i : ℕ) (β : relativeRoots s),
      0 < latticePairing S (e^[i] β).val y ↔ 0 < latticePairing S β.val y := by
    intro i
    induction i with
    | zero => intro β; rfl
    | succ i ih =>
      intro β
      rw [Function.iterate_succ_apply', ← hsign, ih]
  refine ⟨∑ i ∈ Finset.range N, φ^[i] y, ?_, fun β => ?_⟩
  · rw [← hφ, map_sum]
    have h1 := Finset.sum_range_succ' (fun i => φ^[i] y) N
    have h2 := Finset.sum_range_succ (fun i => φ^[i] y) N
    simp only [Function.iterate_succ_apply'] at h1
    rw [hyN] at h2
    simp only [Function.iterate_zero, id_eq] at h1
    have h3 : ∑ i ∈ Finset.range N, φ (φ^[i] y) = ∑ i ∈ Finset.range N, φ^[i] y := by
      have := h1.symm.trans h2
      exact add_right_cancel this
    exact h3
  · rw [map_sum]
    simp only [hpairIter]
    have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN.ne'
    rcases lt_or_gt_of_ne (h0 β) with hneg | hpos
    · refine ne_of_lt ?_
      calc ∑ i ∈ Finset.range N, latticePairing S (e^[i] β).val y
          < ∑ i ∈ Finset.range N, (0 : ℤ) := by
            refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
            have hnp : ¬ 0 < latticePairing S (e^[i] β).val y := by
              rw [hsignIter]; omega
            have hn0 := h0 (e^[i] β)
            omega
        _ = 0 := Finset.sum_const_zero
    · refine ne_of_gt ?_
      calc (0 : ℤ) = ∑ i ∈ Finset.range N, (0 : ℤ) := Finset.sum_const_zero.symm
        _ < ∑ i ∈ Finset.range N, latticePairing S (e^[i] β).val y := by
            refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
            rw [hsignIter]
            exact hpos

/-- For a maximal split torus `S` of a connected reductive group and an automorphism `σ` of `G`
preserving `S`, a cocharacter `ν` that vanishes on no root and whose set of positive roots is
`σ`-stable gives a `σ`-fixed cocharacter that vanishes on no root. -/
theorem exists_fixed_generic_cocharacter (hG : IsConnectedReductive G)
    (hs : IsMaximalSplitTorus s) (σ : G ≅ G) (σS : S ≅ S)
    (hσ : s ≫ σ.hom = CommGroupScheme.groupHom σS.hom ≫ s) (ν : cocharacterLattice S)
    (hν0 : ∀ β ∈ relativeRoots s, latticePairing S β ν ≠ 0)
    (hνσ : ∀ β ∈ relativeRoots s,
      0 < latticePairing S β ν ↔ 0 < latticePairing S (σS.hom ≫ β) ν) :
    ∃ z : cocharacterLattice S, z ≫ σS.hom = z ∧
      ∀ β ∈ relativeRoots s, latticePairing S β z ≠ 0 := by
  obtain ⟨D, -⟩ := relativeRootReflectionExistence k G hG S s hs
  have hcor := relativeRealCoroot k G hG S s hs D
  have huniq : ∀ D' : RelativeRootReflectionData s, D'.coroot = D.coroot := hcor.2.2.1
  have : Finite (relativeRoots s) := hcor.2.2.2.2.2.2.1
  let : Fintype (relativeRoots s) := Fintype.ofFinite _
  have hcompl : Codisjoint (relativeCentralDirections s) D.realCorootSpan := by
    rw [hcor.2.2.2.2.1]
    exact hcor.2.2.2.2.2.1.codisjoint
  let e : relativeRoots s ≃ relativeRoots s :=
    { toFun := fun γ => ⟨σS.hom ≫ γ.val, hom_comp_mem_relativeRoots σ σS hσ γ.property⟩
      invFun := fun γ => ⟨σS.inv ≫ γ.val, inv_comp_mem_relativeRoots σ σS hσ γ.property⟩
      left_inv := fun γ => Subtype.ext (Iso.inv_hom_id_assoc _ _)
      right_inv := fun γ => Subtype.ext (Iso.hom_inv_id_assoc _ _) }
  have hcoe : ∀ γ, D.coroot (e γ) ≫ σS.hom = D.coroot γ :=
    fun γ => coroot_transport σ σS hσ D huniq γ
  obtain ⟨c, hc⟩ := exists_coroot_combination D hcompl ν
  have h0 : ∀ β : relativeRoots s, latticePairing S β.val (∑ α, c α • D.coroot α) ≠ 0 := by
    intro β
    rcases lt_or_gt_of_ne (hν0 β.val β.property) with hneg | hpos
    · exact ne_of_lt ((hc β).2 hneg)
    · exact ne_of_gt ((hc β).1 hpos)
  have hsgn : ∀ β : relativeRoots s,
      0 < latticePairing S β.val (∑ α, c α • D.coroot α) ↔ 0 < latticePairing S β.val ν := by
    intro β
    constructor
    · intro h
      rcases lt_or_gt_of_ne (hν0 β.val β.property) with hneg | hpos
      · exact absurd ((hc β).2 hneg) (not_lt.mpr h.le)
      · exact hpos
    · exact (hc β).1
  obtain ⟨z, hz, hz0⟩ := exists_fixed_of_coroot_combination D σS e (fun _ => rfl) hcoe c h0
    (fun β => by rw [hsgn, hsgn]; exact hνσ β.val β.property)
  exact ⟨z, hz, fun β hβ => hz0 ⟨β, hβ⟩⟩

section Chamber

variable (s) in
/-- The integral symmetric form `(x, y) ↦ ∑_β ⟨β, x⟩ ⟨β, y⟩` on cocharacters, summed over the
relative roots `β`. -/
def rootForm [Fintype (relativeRoots s)] (x y : cocharacterLattice S) : ℤ :=
  ∑ β : relativeRoots s, latticePairing S β.val x * latticePairing S β.val y

/-- The reflection representative of a root `α` acts on cocharacters by
`y ↦ y - ⟨α, y⟩ α^∨`. -/
theorem comp_normalizingAut_single (D : RelativeRootReflectionData s)
    (hS : IsSplitTorus S.toGrp) (α : relativeRoots s) (y : cocharacterLattice S) :
    y ≫ (normalizingAut s (({α} : Finset (relativeRoots s)).toList.map D.representative).prod).hom =
      y - latticePairing S α.val y • D.coroot α := by
  have horth : ∀ γ ∈ ({α} : Finset (relativeRoots s)), ∀ γ' ∈ ({α} : Finset (relativeRoots s)),
      γ ≠ γ' → latticePairing S γ.val (D.coroot γ') = 0 := by
    intro γ hγ γ' hγ' hne
    rw [Finset.mem_singleton] at hγ hγ'
    exact absurd (hγ.trans hγ'.symm) hne
  rw [normalizingAut_hom_eq_inv D hS {α} horth, comp_normalizingAut_inv D hS {α} horth,
    Finset.sum_singleton]

variable [Fintype (relativeRoots s)]

omit [Mono s.hom.hom.left] in
/-- The root form is invariant under automorphisms of `S` that come from automorphisms of `G`
normalizing `s`, since these permute the roots. -/
theorem rootForm_comp (σ : G ≅ G) (σS : S ≅ S)
    (hσ : s ≫ σ.hom = CommGroupScheme.groupHom σS.hom ≫ s) (x y : cocharacterLattice S) :
    rootForm s (x ≫ σS.hom) (y ≫ σS.hom) = rootForm s x y := by
  let e : relativeRoots s ≃ relativeRoots s :=
    { toFun := fun γ => ⟨σS.hom ≫ γ.val, hom_comp_mem_relativeRoots σ σS hσ γ.property⟩
      invFun := fun γ => ⟨σS.inv ≫ γ.val, inv_comp_mem_relativeRoots σ σS hσ γ.property⟩
      left_inv := fun γ => Subtype.ext (Iso.inv_hom_id_assoc _ _)
      right_inv := fun γ => Subtype.ext (Iso.hom_inv_id_assoc _ _) }
  unfold rootForm
  simp only [← latticePairing_comp]
  exact Fintype.sum_equiv e _ _ (fun γ => rfl)

omit [Mono s.hom.hom.left] in
theorem rootForm_comm (x y : cocharacterLattice S) : rootForm s x y = rootForm s y x := by
  unfold rootForm
  exact Finset.sum_congr rfl fun β _ => mul_comm _ _

omit [Mono s.hom.hom.left] in
theorem rootForm_sub_smul_left (x c y : cocharacterLattice S) (a : ℤ) :
    rootForm s (x - a • c) y = rootForm s x y - a * rootForm s c y := by
  unfold rootForm
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_sub, map_zsmul, smul_eq_mul]
  ring

omit [Mono s.hom.hom.left] in
theorem rootForm_sub_smul_right (x c y : cocharacterLattice S) (a : ℤ) :
    rootForm s y (x - a • c) = rootForm s y x - a * rootForm s y c := by
  unfold rootForm
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_sub, map_zsmul, smul_eq_mul]
  ring

omit [Mono s.hom.hom.left] in
theorem two_mul_rootForm_le (x y : cocharacterLattice S) :
    2 * rootForm s x y ≤ rootForm s x x + rootForm s y y := by
  unfold rootForm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun β _ => ?_
  nlinarith [sq_nonneg (latticePairing S β.val x - latticePairing S β.val y)]

omit [Mono s.hom.hom.left] in
theorem rootForm_self_nonneg (x : cocharacterLattice S) : 0 ≤ rootForm s x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem four_le_rootForm_coroot (D : RelativeRootReflectionData s) (α : relativeRoots s) :
    4 ≤ rootForm s (D.coroot α) (D.coroot α) := by
  unfold rootForm
  have h := Finset.single_le_sum
    (f := fun β : relativeRoots s =>
      latticePairing S β.val (D.coroot α) * latticePairing S β.val (D.coroot α))
    (fun β _ => mul_self_nonneg _) (Finset.mem_univ α)
  simp only [D.pair_self] at h
  linarith

open scoped CategoryTheory.MonObj in
/-- **Chambers are conjugate under rational normalizing points.** For two cocharacters `ν`, `ν'`
of a split torus `S` that vanish on no relative root, some rational point of `G` normalizing `S`
moves `ν'` to a cocharacter with the same positive roots as `ν`. The point is found by
maximizing `rootForm s (ν' ≫ τ) ν` over the automorphisms `τ` of `S` induced by normalizing
points: at a maximum, no root reflection increases it, which forces the signs to agree. -/
theorem exists_normalizing_sign_eq (D : RelativeRootReflectionData s)
    (hS : IsSplitTorus S.toGrp) (ν ν' : cocharacterLattice S)
    (hν : ∀ β ∈ relativeRoots s, latticePairing S β ν ≠ 0)
    (hν' : ∀ β ∈ relativeRoots s, latticePairing S β ν' ≠ 0) :
    ∃ (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) (τ : S ≅ S),
      IsNormalizingPoint s n τ ∧ ∀ β ∈ relativeRoots s,
        (0 < latticePairing S β ν ↔ 0 < latticePairing S β (ν' ≫ τ.hom)) := by
  let P : ℤ → Prop := fun z => ∃ (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X)
    (τ : S ≅ S), IsNormalizingPoint s n τ ∧ z = rootForm s (ν' ≫ τ.hom) ν
  have hbdd : ∃ b : ℤ, ∀ z, P z → z ≤ b := by
    refine ⟨rootForm s ν' ν' + rootForm s ν ν, ?_⟩
    rintro z ⟨n, τ, hτ, rfl⟩
    have h1 := two_mul_rootForm_le (s := s) (ν' ≫ τ.hom) ν
    have h2 := rootForm_comp (G.innerIso n) τ hτ ν' ν'
    have h3 := rootForm_self_nonneg (s := s) ν'
    have h4 := rootForm_self_nonneg (s := s) ν
    rw [h2] at h1
    omega
  have hne : ∃ z, P z := ⟨_, 1, Iso.refl S, IsNormalizingPoint.one, rfl⟩
  obtain ⟨z, ⟨n, τ, hτ, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  refine ⟨n, τ, hτ, fun β hβ => ?_⟩
  set x := ν' ≫ τ.hom with hxdef
  have hx : latticePairing S β x ≠ 0 := by
    rw [hxdef, ← latticePairing_comp]
    exact hν' _ (hom_comp_mem_relativeRoots (G.innerIso n) τ hτ hβ)
  let α : relativeRoots s := ⟨β, hβ⟩
  let nα := (({α} : Finset (relativeRoots s)).toList.map D.representative).prod
  have hρ := comp_normalizingAut_single D hS α
  have hstep := hmax _ ⟨nα.val * n, τ ≪≫ normalizingAut s nα,
    (isNormalizingPoint_normalizingAut s nα).mul hτ, rfl⟩
  have hcomp : ν' ≫ (τ ≪≫ normalizingAut s nα).hom = x ≫ (normalizingAut s nα).hom := by
    rw [Iso.trans_hom, ← Category.assoc]
  rw [hcomp, hρ, rootForm_sub_smul_left] at hstep
  have hinv := rootForm_comp (G.innerIso nα.val) (normalizingAut s nα)
    (isNormalizingPoint_normalizingAut s nα) (D.coroot α) ν
  rw [hρ, hρ, D.pair_self, rootForm_sub_smul_left, rootForm_sub_smul_right] at hinv
  have hQ := four_le_rootForm_coroot D α
  set a := latticePairing S β ν
  set b := latticePairing S α.val x
  set R := rootForm s (D.coroot α) ν
  set Q := rootForm s (D.coroot α) (D.coroot α)
  have hbR : 0 ≤ b * R := by linarith
  have h2R : 2 * R = a * Q := by linarith
  have hab : 0 < a * b := by
    rcases lt_or_gt_of_ne (mul_ne_zero (hν β hβ) hx) with h | h
    · exfalso
      have h1 : a * b * Q < 0 := mul_neg_of_neg_of_pos h (by omega)
      have h2 : b * (2 * R) = a * b * Q := by rw [h2R]; ring
      linarith
    · exact h
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨fun _ => hb, fun _ => ha⟩
  · exact ⟨fun h => absurd h (not_lt.mpr ha.le), fun h => absurd h (not_lt.mpr hb.le)⟩

end Chamber

section Twist

open scoped CategoryTheory.MonObj

/-- **A twist of `δ` normalizing a maximal split torus and fixing a generic cocharacter.** For
an automorphism `δ` of a connected reductive group `G` and a maximal split torus `s : S → G`,
there is a rational point `g` of `G` such that `δ` followed by conjugation by `g` normalizes
`s`, acting on `S` by an automorphism `σS` that fixes a cocharacter vanishing on no relative
root. -/
theorem exists_twist_fixed_generic (hG : IsConnectedReductive G) (hs : IsMaximalSplitTorus s)
    (δ : G ≅ G) :
    ∃ (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) (σS : S ≅ S),
      s ≫ δ.hom ≫ (G.innerIso g).hom = CommGroupScheme.groupHom σS.hom ≫ s ∧
      ∃ z : cocharacterLattice S, z ≫ σS.hom = z ∧
        ∀ β ∈ relativeRoots s, latticePairing S β z ≠ 0 := by
  let : Smooth G.X.hom := hG.smooth
  have hS : IsSplitTorus S.toGrp := hs.isSplitSubtorus.1
  obtain ⟨g, e, he⟩ :=
    (maximalSplitTorusConjugacy k G hG).1 S S (s ≫ δ.hom) s (hs.comp_iso δ) hs
  let σS₀ : S ≅ S := CommGroupScheme.isoOfGroupIso e
  have hσ₀ : s ≫ (δ ≪≫ G.innerIso g).hom = CommGroupScheme.groupHom σS₀.hom ≫ s := by
    rw [Iso.trans_hom, ← Category.assoc]
    exact he
  obtain ⟨D, -⟩ := relativeRootReflectionExistence k G hG S s hs
  have hcor := relativeRealCoroot k G hG S s hs D
  have : Finite (relativeRoots s) := hcor.2.2.2.2.2.2.1
  let : Fintype (relativeRoots s) := Fintype.ofFinite _
  obtain ⟨ν, hν⟩ := hS.exists_genericCocharacter s
  have hν' : ∀ β ∈ relativeRoots s, latticePairing S β (ν ≫ σS₀.hom) ≠ 0 := by
    intro β hβ
    rw [← latticePairing_comp]
    exact hν _ (hom_comp_mem_relativeRoots _ σS₀ hσ₀ hβ)
  obtain ⟨n, τ, hτ, hsign⟩ := exists_normalizing_sign_eq D hS ν (ν ≫ σS₀.hom) hν hν'
  have hτ' : s ≫ (G.innerIso n).hom = CommGroupScheme.groupHom τ.hom ≫ s := hτ
  have hσ : s ≫ (δ ≪≫ G.innerIso (n * g)).hom =
      CommGroupScheme.groupHom (σS₀ ≪≫ τ).hom ≫ s := by
    calc s ≫ (δ ≪≫ G.innerIso (n * g)).hom
        = (s ≫ (δ ≪≫ G.innerIso g).hom) ≫ (G.innerIso n).hom := by
          rw [Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom]
          simp only [Category.assoc]
      _ = CommGroupScheme.groupHom σS₀.hom ≫ s ≫ (G.innerIso n).hom := by
          rw [hσ₀, Category.assoc]
      _ = CommGroupScheme.groupHom σS₀.hom ≫ CommGroupScheme.groupHom τ.hom ≫ s := by
          rw [hτ']
      _ = CommGroupScheme.groupHom (σS₀ ≪≫ τ).hom ≫ s := rfl
  obtain ⟨z, hz, hz0⟩ := exists_fixed_generic_cocharacter hG hs _ (σS₀ ≪≫ τ) hσ ν hν
    (fun β hβ => by
      rw [latticePairing_comp, Iso.trans_hom, ← Category.assoc]
      exact hsign β hβ)
  refine ⟨n * g, σS₀ ≪≫ τ, ?_, z, hz, hz0⟩
  rw [← hσ, Iso.trans_hom]

end Twist

end FixedSubtorusReflection

end Langlands.GroupScheme
