import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement
import Langlands.Covering.GenuineBorelAverageComparison

/-! # Twisted block averages and the upper unitriangular quotient integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NumberField

universe u v

section Entries

variable {r : ℕ} {R : Type*} [CommRing R]

/-- `simpleRootEntrySum` as one sum over the rows. -/
theorem simpleRootEntrySum_eq_sum (X : Matrix (Fin r) (Fin r) R) :
    simpleRootEntrySum X = ∑ i : Fin r, if h : i.val + 1 < r then X i ⟨i.val + 1, h⟩ else 0 := by
  unfold simpleRootEntrySum
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp
    · intro j _ hj
      rw [ite_eq_right]
      intro hj'
      exact hj (Fin.ext hj')
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right]
    intro hj
    exact h (hj ▸ j.isLt)

theorem simpleRootEntrySum_map {S : Type*} [CommRing S] (f : R →+* S)
    (X : Matrix (Fin r) (Fin r) R) :
    simpleRootEntrySum (X.map f) = f (simpleRootEntrySum X) := by
  simp only [simpleRootEntrySum, map_sum, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem simpleRootEntrySum_one : simpleRootEntrySum (1 : Matrix (Fin r) (Fin r) R) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with h
  · exact Matrix.one_apply_ne fun hij => by subst hij; omega
  · rfl

/-- Two matrices with the same entries on the first superdiagonal have the same
`simpleRootEntrySum`. -/
theorem simpleRootEntrySum_congr {X Y : Matrix (Fin r) (Fin r) R}
    (h : ∀ i j : Fin r, (j : ℕ) = i + 1 → X i j = Y i j) :
    simpleRootEntrySum X = simpleRootEntrySum Y := by
  unfold simpleRootEntrySum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · exact h i j hij
  · rfl

/-- The entries on the first superdiagonal add under multiplication of upper unitriangular
matrices. -/
theorem simpleRootEntrySum_mul (g h : upperUnipotent r R) :
    simpleRootEntrySum (g * h).val.val =
      simpleRootEntrySum g.val.val + simpleRootEntrySum h.val.val := by
  simp only [simpleRootEntrySum_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · have hlt : i < (⟨i.val + 1, hi⟩ : Fin r) := by
      rw [Fin.lt_def]
      exact Nat.lt_succ_self _
    have hm := unitriangularEntryEquiv_mul g h ⟨(i, ⟨i.val + 1, hi⟩), hlt⟩
    simp only [unitriangularEntryEquiv_apply] at hm
    rw [hm, Finset.sum_eq_zero, add_zero]
    rintro ⟨k, hk1, hk2⟩ _
    exfalso
    have h1 : i.val < k.val := hk1
    have h2 : k.val < i.val + 1 := hk2
    omega
  · simp

theorem blockSimpleRootEntry_zero {a b : ℕ} :
    blockSimpleRootEntry (0 : Matrix (Fin a) (Fin b) R) = 0 := by
  unfold blockSimpleRootEntry
  split_ifs <;> rfl

theorem blockSimpleRootEntry_add {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) R) :
    blockSimpleRootEntry (X + Y) = blockSimpleRootEntry X + blockSimpleRootEntry Y := by
  unfold blockSimpleRootEntry
  split_ifs <;> simp

theorem blockSimpleRootEntry_map {S : Type*} [CommRing S] (f : R →+* S) {a b : ℕ}
    (X : Matrix (Fin a) (Fin b) R) :
    blockSimpleRootEntry (X.map f) = f (blockSimpleRootEntry X) := by
  unfold blockSimpleRootEntry
  split_ifs <;> simp

theorem continuous_blockSimpleRootEntry [TopologicalSpace R] {a b : ℕ} :
    Continuous (blockSimpleRootEntry : Matrix (Fin a) (Fin b) R → R) := by
  unfold blockSimpleRootEntry
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const

theorem continuous_simpleRootEntrySum [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (simpleRootEntrySum : Matrix (Fin r) (Fin r) R → R) := by
  unfold simpleRootEntrySum
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact (continuous_apply j).comp (continuous_apply i)
  · exact continuous_const

/-- The block radical of shape `(a, b)` meets the first superdiagonal only in its entry
`(a - 1, 0)`. -/
theorem simpleRootEntrySum_blockUnipotent {a b : ℕ} (h : a + b = r)
    (X : Matrix (Fin a) (Fin b) R) :
    simpleRootEntrySum (blockUnipotent h X : Matrix (Fin r) (Fin r) R) =
      blockSimpleRootEntry X := by
  classical
  have hM : simpleRootEntrySum (blockUnipotent h X : Matrix (Fin r) (Fin r) R) =
      ∑ x : Fin a ⊕ Fin b, ∑ y : Fin a ⊕ Fin b,
        if ((blockCut h y : Fin r) : ℕ) = (blockCut h x : ℕ) + 1 then
          Matrix.fromBlocks 1 X 0 1 x y else 0 := by
    unfold simpleRootEntrySum
    refine (Fintype.sum_equiv (blockCut h) _ _ fun x => ?_).symm
    refine (Fintype.sum_equiv (blockCut h) _ _ fun y => ?_)
    rw [blockUnipotent_apply_blockCut]
  rw [hM]
  simp only [Fintype.sum_sum_type, blockCut_inl_val, blockCut_inr_val,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, ite_self, Finset.sum_const_zero]
  simp only [Finset.sum_add_distrib, zero_add]
  have h11 : (∑ i : Fin a, ∑ j : Fin a,
      if (j : ℕ) = i + 1 then (1 : Matrix (Fin a) (Fin a) R) i j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · exact Matrix.one_apply_ne fun he => by subst he; omega
    · rfl
  have h22 : (∑ i : Fin b, ∑ j : Fin b,
      if a + (j : ℕ) = a + i + 1 then (1 : Matrix (Fin b) (Fin b) R) i j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · exact Matrix.one_apply_ne fun he => by subst he; omega
    · rfl
  rw [h11, h22, zero_add, add_zero]
  unfold blockSimpleRootEntry
  split_ifs with hab
  · rw [Finset.sum_eq_single (⟨a - 1, by omega⟩ : Fin a)]
    · rw [Finset.sum_eq_single (⟨0, hab.2⟩ : Fin b)]
      · rw [ite_eq_left]
        simp only
        omega
      · intro j _ hj
        rw [ite_eq_right]
        intro he
        apply hj
        ext
        simp only at he ⊢
        omega
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right]
      intro he
      apply hi
      ext
      simp only
      omega
    · simp
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exfalso
    have := i.isLt
    have := j.isLt
    exact hab ⟨by omega, by omega⟩

end Entries

section Character

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The character `x ↦ ψ(∑ᵢ x_{i,i+1})` of the adelic upper unitriangular group. -/
def borelSimpleRootCharacter (ψ : AddChar (Adeles K) Circle) :
    upperUnipotent r (Adeles K) →* Circle where
  toFun x := ψ (simpleRootEntrySum x.val.val)
  map_one' := by
    change ψ (simpleRootEntrySum (1 : Matrix (Fin r) (Fin r) (Adeles K))) = 1
    rw [simpleRootEntrySum_one, AddChar.map_zero_eq_one]
  map_mul' x y := by
    change ψ (simpleRootEntrySum (x * y).val.val) = _
    rw [simpleRootEntrySum_mul, AddChar.map_add_eq_mul]

theorem borelSimpleRootCharacter_apply (ψ : AddChar (Adeles K) Circle)
    (x : upperUnipotent r (Adeles K)) :
    borelSimpleRootCharacter ψ x = ψ (simpleRootEntrySum x.val.val) := rfl

theorem continuous_borelSimpleRootCharacter {ψ : AddChar (Adeles K) Circle}
    (hψ : Continuous ψ) : Continuous (borelSimpleRootCharacter (r := r) ψ) :=
  hψ.comp (continuous_simpleRootEntrySum.comp
    (Units.continuous_val.comp continuous_subtype_val))

theorem borelSimpleRootCharacter_rational {ψ : AddChar (Adeles K) Circle}
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (x : upperUnipotent r K) :
    borelSimpleRootCharacter ψ (rationalUpperUnipotent x) = 1 := by
  rw [borelSimpleRootCharacter_apply]
  have he : (rationalUpperUnipotent x).val.val = x.val.val.map (algebraMap K (Adeles K)) := by
    ext i j
    rfl
  rw [he, simpleRootEntrySum_map, hψK]

/-- The character `X ↦ ψ(X_{a-1,0})` of the block radical of shape `(a, b)`. -/
def blockSimpleRootCharacter (ψ : AddChar (Adeles K) Circle) (a b : ℕ) :
    AdelicBlockUnipotent K a b →* Circle where
  toFun X := ψ (blockSimpleRootEntry (Multiplicative.toAdd X))
  map_one' := by
    rw [toAdd_one, blockSimpleRootEntry_zero, AddChar.map_zero_eq_one]
  map_mul' X Y := by
    rw [toAdd_mul, blockSimpleRootEntry_add, AddChar.map_add_eq_mul]

end Character

section Cover

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- The lift family of the product cover `E × S¹ → GL_r(𝔸_K)`: the block lifts of `U` paired
with the characters `X ↦ ψ(X_{a-1,0})`, and the rational lift `γ ↦ (s γ, 1)`. -/
def whittakerTwistFamily (U : UnipotentLiftFamily p s) (ψ : AddChar (Adeles K) Circle)
    (hψ : Continuous ψ) (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) :
    UnipotentLiftFamily (p.comp (MonoidHom.fst E Circle)) (s.prod 1) where
  comp_rational := MonoidHom.ext fun γ => U.map_rational γ
  lift h := (U.lift h).prod (blockSimpleRootCharacter ψ _ _)
  isUnipotentLift h X := U.isUnipotentLift h X
  continuous_lift h := (U.continuous_lift h).prodMk
    (hψ.comp (continuous_blockSimpleRootEntry.comp continuous_toAdd))
  lift_rational h C := by
    refine Prod.ext (U.lift_rational h C) ?_
    change ψ (blockSimpleRootEntry (C.map (diagonal K))) = 1
    rw [blockSimpleRootEntry_map]
    exact hψK _

/-- The function `(e, z) ↦ Φ(e) z⁻¹` on the product cover. -/
def whittakerTwist (Φ : E → ℂ) (e : E × Circle) : ℂ := Φ e.1 * ((e.2⁻¹ : Circle) : ℂ)

variable [CompactSpace (AdeleQuotient K)]

omit [TopologicalSpace E] in
/-- One block average on the product cover is the twisted block average on `E`. -/
theorem blockUnipotentAverage_whittakerTwist (ψ : AddChar (Adeles K) Circle) {a b : ℕ}
    (u : AdelicBlockUnipotent K a b →* E) (Φ : E → ℂ) :
    blockUnipotentAverage (u.prod (blockSimpleRootCharacter ψ a b)) (whittakerTwist Φ) =
      whittakerTwist (blockWhittakerAverage u ψ Φ) := by
  funext e
  unfold blockUnipotentAverage blockWhittakerAverage constantTermIntegrand whittakerTwist
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only [Prod.fst_mul, Prod.snd_mul, MonoidHom.prod_apply, mul_inv, Circle.coe_mul,
    Circle.coe_inv, AddChar.map_neg_eq_inv, blockSimpleRootCharacter]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  ring

theorem borelWhittakerCoefficient_eq_borelConstantTerm (U : UnipotentLiftFamily p s)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (φ : E → ℂ) (g : E) :
    borelWhittakerCoefficient U ψ φ g =
      borelConstantTerm (whittakerTwistFamily U ψ hψ hψK) (whittakerTwist φ) (g, 1) := by
  have hfold (L : List (Fin r)) (Φ : E → ℂ) :
      L.foldl (fun Ψ k => blockUnipotentAverage
          ((whittakerTwistFamily U ψ hψ hψK).lift (Nat.sub_add_cancel k.isLt.le)) Ψ)
          (whittakerTwist Φ) =
        whittakerTwist (L.foldl (fun Ψ k =>
          blockWhittakerAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) ψ Ψ) Φ) := by
    induction L generalizing Φ with
    | nil => rfl
    | cons k L ih =>
      simp only [List.foldl_cons]
      rw [show blockUnipotentAverage ((whittakerTwistFamily U ψ hψ hψK).lift
          (Nat.sub_add_cancel k.isLt.le)) (whittakerTwist Φ) =
          whittakerTwist (blockWhittakerAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) ψ Φ) from
        blockUnipotentAverage_whittakerTwist ψ _ Φ]
      exact ih _
  unfold borelConstantTerm borelWhittakerCoefficient
  rw [hfold]
  simp [whittakerTwist]

variable [ContinuousMul E]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : MeasurableSpace (FullUpper (Adeles K) r) := borel _
private local instance : BorelSpace (FullUpper (Adeles K) r) := ⟨rfl⟩

/-- For a compatible continuous lift `l` of `N(𝔸_K)`, the iterated twisted block averages of a
continuous function left invariant under the lifted rational upper unitriangular group are its
integral against `ψ̄(∑ᵢ x_{i,i+1})` over the rational fundamental domain of the full upper
unitriangular entry box. -/
theorem borelWhittakerCoefficient_eq_patternIntegral (U : UnipotentLiftFamily p s)
    (l : upperUnipotent r (Adeles K) →* E) (ψ : AddChar (Adeles K) Circle)
    (hψ : Continuous ψ) (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    (φ : E → ℂ) (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ) (hc : Continuous l)
    (hφ : Continuous φ) (hl : IsCompatibleBorelLift U l)
    (hlrat : ∀ x : upperUnipotent r K, l (rationalUpperUnipotent x) = s x.val)
    (hφrat : ∀ (x : upperUnipotent r K) (g : E), φ (l (rationalUpperUnipotent x) * g) = φ g)
    (g : E) :
    borelWhittakerCoefficient U ψ φ g =
      ∫ x in patternAdeleDomain K fullUpperPattern fullUpperTransitive,
        φ (l x.val * g) * ((ψ (-simpleRootEntrySum x.val.val.val) : Circle) : ℂ)
        ∂(patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ) := by
  let U' := whittakerTwistFamily U ψ hψ hψK
  let l' : upperUnipotent r (Adeles K) →* E × Circle := l.prod (borelSimpleRootCharacter ψ)
  have hc' : Continuous l' := hc.prodMk (continuous_borelSimpleRootCharacter hψ)
  have hφ' : Continuous (whittakerTwist φ) :=
    (hφ.comp continuous_fst).mul
      (continuous_subtype_val.comp ((continuous_inv (G := Circle)).comp continuous_snd))
  have hl' : IsCompatibleBorelLift U' l' := fun h X => by
    refine Prod.ext (hl h X) ?_
    change ψ (simpleRootEntrySum (blockUnipotent h (Multiplicative.toAdd X) :
      Matrix (Fin r) (Fin r) (Adeles K))) = ψ (blockSimpleRootEntry (Multiplicative.toAdd X))
    rw [simpleRootEntrySum_blockUnipotent]
  have hlrat' : ∀ x : upperUnipotent r K, l' (rationalUpperUnipotent x) = (s.prod 1) x.val :=
    fun x => Prod.ext (hlrat x) (borelSimpleRootCharacter_rational hψK x)
  have hφrat' : ∀ (x : upperUnipotent r K) (e : E × Circle),
      whittakerTwist φ (l' (rationalUpperUnipotent x) * e) = whittakerTwist φ e := by
    intro x e
    simp only [whittakerTwist, l', Prod.fst_mul, Prod.snd_mul, MonoidHom.prod_apply,
      borelSimpleRootCharacter_rational hψK x, one_mul, hφrat]
  rw [borelWhittakerCoefficient_eq_borelConstantTerm U ψ hψ hψK,
    borelConstantTerm_eq_patternIntegral U' l' (whittakerTwist φ) μ hμ hc' hφ' hl' hlrat'
      hφrat', borelPatternIntegral]
  refine setIntegral_congr_fun
    (measurableSet_patternAdeleDomain K fullUpperPattern fullUpperTransitive) fun x _ => ?_
  simp only [whittakerTwist, l', Prod.fst_mul, Prod.snd_mul, MonoidHom.prod_apply, mul_one,
    borelSimpleRootCharacter_apply, AddChar.map_neg_eq_inv]

end Cover

end Langlands.KazhdanPatterson
