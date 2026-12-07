import Langlands.Covering.BorelPatternUnfolding
import Langlands.Covering.KazhdanPatterson.BorelWhittakerComparison

/-! # Twisted unfolding of one Weyl term on the upper unitriangular domain -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.GeneralLinear Langlands.Global Langlands.Covering.GenuineAutomorphic
open NumberField
open EisensteinConstantTerm (integral_unfold isFundamentalDomain_iUnion_smul)
open scoped ENNReal Pointwise

universe u

section Twist

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The complex number `ψ̄(∑ᵢ x_{i,i+1}) = ψ(-∑ᵢ x_{i,i+1})` of an adelic upper unitriangular
matrix `x`. -/
def simpleRootTwist (ψ : AddChar (Adeles K) Circle) (x : upperUnipotent r (Adeles K)) : ℂ :=
  ((ψ (-simpleRootEntrySum x.val.val) : Circle) : ℂ)

theorem simpleRootTwist_mul (ψ : AddChar (Adeles K) Circle) (x y : upperUnipotent r (Adeles K)) :
    simpleRootTwist ψ (x * y) = simpleRootTwist ψ x * simpleRootTwist ψ y := by
  unfold simpleRootTwist
  rw [simpleRootEntrySum_mul, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem simpleRootTwist_rational {ψ : AddChar (Adeles K) Circle}
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (x : upperUnipotent r K) :
    simpleRootTwist ψ (rationalUpperUnipotent x) = 1 := by
  have h := borelSimpleRootCharacter_rational hψK x
  rw [borelSimpleRootCharacter_apply] at h
  rw [simpleRootTwist, AddChar.map_neg_eq_inv, h, inv_one, Circle.coe_one]

@[simp] theorem enorm_simpleRootTwist (ψ : AddChar (Adeles K) Circle)
    (x : upperUnipotent r (Adeles K)) : ‖simpleRootTwist ψ x‖ₑ = 1 :=
  Circle.enorm_coe _

theorem continuous_simpleRootTwist {ψ : AddChar (Adeles K) Circle} (hψ : Continuous ψ) :
    Continuous (simpleRootTwist (r := r) ψ) :=
  continuous_subtype_val.comp (hψ.comp (continuous_simpleRootEntrySum.comp
    (Units.continuous_val.comp continuous_subtype_val)).neg)

end Twist

section Vanishing

/-- The integral over a fundamental domain of a subgroup `Γ` of a function invariant under `Γ`
on the left and multiplied by a scalar `z ≠ 1` under one right translation vanishes. -/
theorem setIntegral_fundamentalDomain_eq_zero {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {Γ : Subgroup G} [Countable Γ] {D : Set G} {ν : Measure G} [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant]
    (hD : IsFundamentalDomain Γ D ν) (c : G → ℂ) (hΓ : ∀ (γ : Γ) (x : G), c (γ * x) = c x)
    {h₀ : G} {z : ℂ} (hz : z ≠ 1) (hmul : ∀ x, c (x * h₀) = c x * z) :
    ∫ x in D, c x ∂ν = 0 := by
  let T := MeasurableEquiv.mulRight h₀
  have hT : MeasurePreserving T ν ν := measurePreserving_mul_right ν h₀
  have hD' : IsFundamentalDomain Γ (T ⁻¹' D) ν :=
    hD.preimage_of_equiv hT.quasiMeasurePreserving (e := id) Function.bijective_id
      fun γ x => by
        change (γ : G) * x * h₀ = (γ : G) * (x * h₀)
        rw [mul_assoc]
  have h1 : ∫ x in D, c x ∂ν = ∫ x in T ⁻¹' D, c x ∂ν :=
    hD.setIntegral_eq hD' fun γ x => hΓ γ x
  have h2 : ∫ x in T ⁻¹' D, c (T x) ∂ν = ∫ x in D, c x ∂ν :=
    hT.setIntegral_preimage_emb T.measurableEmbedding c D
  have h3 : ∫ x in T ⁻¹' D, c (T x) ∂ν = (∫ x in T ⁻¹' D, c x ∂ν) * z := by
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hmul x)
  have h4 : (∫ x in T ⁻¹' D, c x ∂ν) * (z - 1) = 0 := by
    rw [mul_sub, ← h3, h2, h1, mul_one, sub_self]
  rw [h1]
  exact (mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr hz)

end Vanishing

section Combinatorics

/-- A permutation of `Fin r` other than the reversal preserves the order of some pair of
consecutive indices. -/
theorem exists_simpleRoot_weylPlusPattern {r : ℕ} {v : Equiv.Perm (Fin r)}
    (hv : v ≠ Fin.revPerm) : ∃ i j : Fin r, (j : ℕ) = i + 1 ∧ weylPlusPattern v i j := by
  by_contra hne
  push Not at hne
  apply hv
  cases r with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    have hanti : StrictAnti v := Fin.strictAnti_iff_succ_lt.2 fun i => by
      have hlt : Fin.castSucc i < i.succ := Fin.castSucc_lt_succ
      have h := hne (Fin.castSucc i) i.succ (by simp)
      have hne' : v i.succ ≠ v (Fin.castSucc i) := v.injective.ne (ne_of_gt hlt)
      exact lt_of_le_of_ne (not_lt.mp fun h' => h ⟨hlt, h'⟩) hne'
    have hid := (hanti.comp Fin.rev_strictAnti).eq_id
    ext i
    have h := congrFun hid (Fin.rev i)
    simp only [Function.comp_apply, Fin.rev_rev, id] at h
    rw [h, Fin.revPerm_apply]

end Combinatorics

section Unfolding

variable (K : Type u) [Field K] [NumberField K] {r : ℕ} (v : Equiv.Perm (Fin r))

local notation "N" => FullUpper (Adeles K) r
local notation "H" => WeylPlus (Adeles K) v
local notation "V" => WeylMinus (Adeles K) v
local notation "Γ" => rationalPatternSubgroup K (fullUpperPattern (r := r)) fullUpperTransitive
local notation "Λ" => MonoidHom.range (weylPlusRational v K)
local notation "D" => patternAdeleDomain K (fullUpperPattern (r := r)) fullUpperTransitive
local notation "DH" => patternAdeleDomain K (weylPlusPattern v) (weylPlusTransitive v)

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    MeasurableSpace (unitriangularPattern (R := Adeles K) P hP) := borel _
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    BorelSpace (unitriangularPattern (R := Adeles K) P hP) := ⟨rfl⟩
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)
    [DecidableRel P] : SecondCountableTopology (unitriangularPattern (R := Adeles K) P hP) :=
  (unitriangularPatternHomeomorph (R := Adeles K) P hP).secondCountableTopology

private theorem borelWeylDomain_strict (x : N) :
    ∃! q : Λ, q.val * x ∈ borelWeylDomain K v := by
  let e := borelWeylFactorizationHomeomorph (R := Adeles K) v
  let z := e.symm x
  let d := rationalPatternHom K (weylPlusPattern v) (weylPlusTransitive v)
  have hx : e z = x := e.apply_symm_apply x
  have hcomp (q : WeylPlus K v) : weylPlusRational v K q * x = e (d q * z.1, z.2) := by
    rw [← hx, show e z = weylPlusInclusion v z.1 * weylMinusInclusion v z.2 from rfl]
    change weylPlusInclusion v (d q) * (weylPlusInclusion v z.1 * weylMinusInclusion v z.2) =
      weylPlusInclusion v (d q * z.1) * weylMinusInclusion v z.2
    rw [map_mul, mul_assoc]
  have hmem (q : WeylPlus K v) :
      weylPlusRational v K q * x ∈ borelWeylDomain K v ↔ d q * z.1 ∈ DH := by
    change (e.symm (weylPlusRational v K q * x)).1 ∈ DH ∧ _ ↔ _
    rw [hcomp, e.symm_apply_apply]
    simp
  obtain ⟨q, hq, hu⟩ := existsUnique_rationalPattern_mul_mem K _ _ z.1
  refine ⟨⟨weylPlusRational v K q, ⟨q, rfl⟩⟩, (hmem q).2 hq, ?_⟩
  rintro ⟨_, q', rfl⟩ hq'
  exact Subtype.ext (congrArg (weylPlusRational v K) (hu _ ((hmem q').1 hq')))

private theorem measurable_borelWeylDomain : MeasurableSet (borelWeylDomain K v) :=
  (borelWeylFactorizationHomeomorph (R := Adeles K) v).symm.measurable
    ((measurableSet_patternAdeleDomain K (weylPlusPattern v) (weylPlusTransitive v)).prod
      MeasurableSet.univ)

private theorem fullPatternDomain_strict (x : N) : ∃! q : Γ, q.val * x ∈ D := by
  obtain ⟨q, hq, hu⟩ :=
    existsUnique_rationalPattern_mul_mem K fullUpperPattern fullUpperTransitive x
  refine ⟨⟨_, ⟨q, rfl⟩⟩, hq, ?_⟩
  rintro ⟨_, q', rfl⟩ hq'
  exact Subtype.ext
    (congrArg (rationalPatternHom K fullUpperPattern fullUpperTransitive) (hu _ hq'))

/-- The absolutely integrable periodization over the rational minus factors of a function `f`
that transforms under the adelic plus subgroup by a factor `c` trivial on its rational points
unfolds to the integral of `c` over the plus domain times the adelic minus integral of `f`. -/
theorem borelWeylUnfolding_twisted (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (f : N → ℂ) (hf : Measurable f) (c : H → ℂ)
    (hinv : ∀ (h : H) (x : N), f (weylPlusInclusion v h * x) = c h * f x)
    (hc : ∀ q : WeylPlus K v,
      c (rationalPatternHom K (weylPlusPattern v) (weylPlusTransitive v) q) = 1)
    (hfin : (∫⁻ x in D, ∑' q : WeylMinus K v, ‖f (weylMinusRational v K q * x)‖ₑ
      ∂patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ) ≠ ∞) :
    (∫ x in D, ∑' q : WeylMinus K v, f (weylMinusRational v K q * x)
        ∂patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ) =
      (∫ h in DH, c h ∂patternAdeleMeasure K (weylPlusPattern v) (weylPlusTransitive v) μ) *
        ∫ y : V, f (weylMinusInclusion v y)
          ∂patternAdeleMeasure K (weylMinusPattern v) (weylMinusTransitive v) μ := by
  have := hμ.1
  have : Countable K := numberField_countable K
  have : Countable (WeylPlus K v) :=
    (unitriangularPatternEquiv (R := K) (weylPlusPattern v) (weylPlusTransitive v)).injective.countable
  have : Countable (WeylMinus K v) :=
    (unitriangularPatternEquiv (R := K) (weylMinusPattern v)
      (weylMinusTransitive v)).injective.countable
  have : Countable Λ := (Set.countable_range (weylPlusRational v K)).to_subtype
  let ν := patternAdeleMeasure K (fullUpperPattern (r := r)) fullUpperTransitive μ
  let νH := patternAdeleMeasure K (weylPlusPattern v) (weylPlusTransitive v) μ
  let νV := patternAdeleMeasure K (weylMinusPattern v) (weylMinusTransitive v) μ
  let ρ := weylMinusRational v K
  let A := ⋃ q : WeylMinus K v, ρ q • D
  let B := borelWeylDomain K v
  have : ν.IsMulLeftInvariant := patternAdeleMeasure_isMulLeftInvariant K _ _ μ
  have hD := measurableSet_patternAdeleDomain K (fullUpperPattern (r := r)) fullUpperTransitive
  have hA : IsFundamentalDomain Λ A ν :=
    isFundamentalDomain_iUnion_smul (weylPlusRational_range_le v K) hD
      (fullPatternDomain_strict K) ρ (weylMinusRational_mem v K)
      (existsUnique_weylMinusRational_rep v K) ν
  have hB : IsFundamentalDomain Λ B ν :=
    IsFundamentalDomain.mk' (measurable_borelWeylDomain K v).nullMeasurableSet
      (borelWeylDomain_strict K v)
  have hInv (l : Λ) (x : N) : f (l.val * x) = f x := by
    obtain ⟨a, ha⟩ := l.property
    rw [← ha]
    change f (weylPlusInclusion v
      (rationalPatternHom K (weylPlusPattern v) (weylPlusTransitive v) a) * x) = f x
    rw [hinv, hc, one_mul]
  obtain ⟨_, _, hEq⟩ := integral_unfold ν hD (fullPatternDomain_strict K) ρ
    (weylMinusRational_mem v K) (existsUnique_weylMinusRational_rep v K) hf hInv hfin
  rw [RankinSelbergGlobal.Unfolding.integral_out_eq Λ hf hInv ν A] at hEq
  have hAB : (∫ x in A, f x ∂ν) = ∫ x in B, f x ∂ν := hA.setIntegral_eq hB hInv
  let e := borelWeylFactorizationHomeomorph (R := Adeles K) v
  have hpre : e ⁻¹' B = DH ×ˢ Set.univ := by
    ext x
    change e.symm (e x) ∈ DH ×ˢ Set.univ ↔ _
    rw [e.symm_apply_apply]
  have : SigmaFinite νH :=
    (unitriangularPatternHomeomorph (R := Adeles K) (weylPlusPattern v)
      (weylPlusTransitive v)).symm.toMeasurableEquiv.sigmaFinite_map
  have : SigmaFinite νV :=
    (unitriangularPatternHomeomorph (R := Adeles K) (weylMinusPattern v)
      (weylMinusTransitive v)).symm.toMeasurableEquiv.sigmaFinite_map
  have hmp0 := (measurePreserving_borelWeylFactorization v K μ).restrict_preimage_emb
    e.toMeasurableEquiv.measurableEmbedding B
  change MeasurePreserving e ((νH.prod νV).restrict (e ⁻¹' B)) (ν.restrict B) at hmp0
  have hmp : MeasurePreserving e ((νH.restrict DH).prod νV) (ν.restrict B) := by
    rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ] at hmp0
    exact hmp0
  let F : V → ℂ := fun y => f (weylMinusInclusion v y)
  have hF : f ∘ e = fun x : H × V => c x.1 * F x.2 := by
    funext x
    change f (borelWeylFactorizationHomeomorph v x) = c x.1 * F x.2
    rw [borelWeylFactorizationHomeomorph_apply]
    exact hinv x.1 (weylMinusInclusion v x.2)
  calc
    _ = ∫ x in A, f x ∂ν := hEq.symm
    _ = ∫ x in B, f x ∂ν := hAB
    _ = ∫ x, c x.1 * F x.2 ∂((νH.restrict DH).prod νV) := by
      rw [← hF]
      exact (hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding _).symm
    _ = _ := integral_prod_mul _ _

variable {K}

/-- The entries on the first superdiagonal of an adelic plus-pattern matrix sum to zero when the
pattern contains no pair of consecutive indices. -/
theorem simpleRootTwist_weylPlus_of_forall
    (hv : ∀ i j : Fin r, (j : ℕ) = i + 1 → ¬ weylPlusPattern v i j)
    (ψ : AddChar (Adeles K) Circle) (h : H) : simpleRootTwist ψ h.val = 1 := by
  have hs : simpleRootEntrySum h.val.val.val = 0 := by
    rw [simpleRootEntrySum_eq_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · have hlt : i < (⟨i.val + 1, hi⟩ : Fin r) := by
        rw [Fin.lt_def]
        exact Nat.lt_succ_self _
      exact h.property ⟨(i, ⟨i.val + 1, hi⟩), hlt⟩ (hv _ _ rfl)
    · rfl
  rw [simpleRootTwist, hs, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one]

/-- The entry sum on the first superdiagonal of the plus-pattern matrix with a single entry `t`
at a pair of consecutive indices is `t`. -/
theorem simpleRootEntrySum_weylPlus_single [DecidableEq (UnitriangularPatternEntry
      (weylPlusPattern v))] (ij : UnitriangularPatternEntry (weylPlusPattern v))
    (hij : (ij.val.val.2 : ℕ) = ij.val.val.1 + 1) (t : Adeles K) :
    simpleRootEntrySum ((unitriangularPatternEquiv (R := Adeles K) (weylPlusPattern v)
      (weylPlusTransitive v)).symm (Pi.single ij t)).val.val.val = t := by
  set M := ((unitriangularPatternEquiv (R := Adeles K) (weylPlusPattern v)
      (weylPlusTransitive v)).symm (Pi.single ij t)).val.val.val
  have hM (i j : Fin r) (hlt : i < j) :
      M i j = if (i, j) = ij.val.val then t else 0 := by
    have he := unitriangularPatternEquiv_symm_entry (R := Adeles K) (weylPlusPattern v)
      (weylPlusTransitive v) (Pi.single ij t) ⟨(i, j), hlt⟩
    rw [unitriangularEntryEquiv_apply] at he
    change M i j = _ at he
    rw [he, unitriangularPatternExtension]
    split_ifs with hp heq heq
    · have : (⟨⟨(i, j), hlt⟩, hp⟩ : UnitriangularPatternEntry (weylPlusPattern v)) = ij :=
        Subtype.ext (Subtype.ext heq)
      rw [this, Pi.single_eq_same]
    · refine Pi.single_eq_of_ne (fun h => heq ?_) _
      exact congrArg (fun e : UnitriangularPatternEntry (weylPlusPattern v) => e.val.val) h
    · exfalso
      apply hp
      change weylPlusPattern v (i, j).1 (i, j).2
      rw [heq]
      exact ij.property
    · rfl
  have hi1 : ij.val.val.1.val + 1 < r := hij ▸ ij.val.val.2.isLt
  rw [simpleRootEntrySum_eq_sum, Finset.sum_eq_single ij.val.val.1]
  · rw [dite_eq_left hi1, hM _ _ (by rw [Fin.lt_def]; exact Nat.lt_succ_self _), ite_eq_left]
    ext
    · rfl
    · exact hij.symm
  · intro i _ hi
    split_ifs with h
    · rw [hM _ _ (by rw [Fin.lt_def]; exact Nat.lt_succ_self _), ite_eq_right]
      intro he
      exact hi (congrArg Prod.fst he)
    · rfl
  · simp

/-- If the plus pattern contains a pair of consecutive indices and `ψ` is nontrivial, the
integral of `ψ̄(∑ᵢ h_{i,i+1})` over the plus domain vanishes. -/
theorem setIntegral_simpleRootTwist_weylPlus_eq_zero (μ : Measure (Adeles K))
    (hμ : IsCovolumeOneAdeleHaar μ) {ψ : AddChar (Adeles K) Circle}
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1)
    (hv : ∃ i j : Fin r, (j : ℕ) = i + 1 ∧ weylPlusPattern v i j) :
    ∫ h in DH, simpleRootTwist ψ h.val
      ∂patternAdeleMeasure K (weylPlusPattern v) (weylPlusTransitive v) μ = 0 := by
  classical
  have := hμ.1
  have : (patternAdeleMeasure K (weylPlusPattern v) (weylPlusTransitive v) μ).IsMulRightInvariant :=
    patternAdeleMeasure_isMulRightInvariant K _ _ μ
  have : (patternAdeleMeasure K (weylPlusPattern v) (weylPlusTransitive v) μ).IsMulLeftInvariant :=
    patternAdeleMeasure_isMulLeftInvariant K _ _ μ
  have := countable_rationalPatternSubgroup K (weylPlusPattern v) (weylPlusTransitive v)
  obtain ⟨i, j, hji, hp⟩ := hv
  obtain ⟨a, ha⟩ := hψ1
  let ij : UnitriangularPatternEntry (weylPlusPattern v) := ⟨⟨(i, j), hp.1⟩, hp⟩
  let h₀ : H := (unitriangularPatternEquiv (R := Adeles K) (weylPlusPattern v)
    (weylPlusTransitive v)).symm (Pi.single ij (-a))
  have hs : simpleRootEntrySum h₀.val.val.val = -a :=
    simpleRootEntrySum_weylPlus_single v ij hji (-a)
  refine setIntegral_fundamentalDomain_eq_zero
    (isFundamentalDomain_patternAdeleDomain K (weylPlusPattern v) (weylPlusTransitive v) _)
    (fun h : H => simpleRootTwist ψ h.val) (fun γ x => ?_) (h₀ := h₀)
    (z := simpleRootTwist ψ h₀.val) ?_ (fun x => simpleRootTwist_mul ψ x.val h₀.val)
  · obtain ⟨q, hq⟩ := γ.property
    change simpleRootTwist ψ ((γ : H).val * x.val) = simpleRootTwist ψ x.val
    rw [simpleRootTwist_mul, ← hq]
    change simpleRootTwist ψ (rationalUpperUnipotent q.val) * _ = _
    rw [simpleRootTwist_rational hψK, one_mul]
  · rw [simpleRootTwist, hs, neg_neg]
    intro h1
    exact ha (Circle.coe_eq_one.mp h1)

/-- If the plus pattern contains no pair of consecutive indices, the integral of
`ψ̄(∑ᵢ h_{i,i+1})` over the plus domain is one. -/
theorem setIntegral_simpleRootTwist_weylPlus_eq_one (μ : Measure (Adeles K))
    (hμ : IsCovolumeOneAdeleHaar μ) (ψ : AddChar (Adeles K) Circle)
    (hv : ∀ i j : Fin r, (j : ℕ) = i + 1 → ¬ weylPlusPattern v i j) :
    ∫ h in DH, simpleRootTwist ψ h.val
      ∂patternAdeleMeasure K (weylPlusPattern v) (weylPlusTransitive v) μ = 1 := by
  rw [setIntegral_congr_fun (measurableSet_patternAdeleDomain K _ _)
    (fun h _ => simpleRootTwist_weylPlus_of_forall v hv ψ h), setIntegral_const,
    Measure.real, patternAdeleMeasure_domain K _ _ μ hμ]
  simp

end Unfolding

end Langlands.KazhdanPatterson
