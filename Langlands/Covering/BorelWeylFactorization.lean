import Langlands.Covering.UnitriangularPatternDomain
import Langlands.Group.GL.UnitriangularPatternProduct

/-! # The Weyl product on upper unitriangular pattern groups -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField

universe u

variable {r : ℕ}

/-- The pattern with every strictly upper entry allowed. -/
abbrev fullUpperPattern (i j : Fin r) : Prop := i < j

/-- Upper positions whose order is preserved by `v`. -/
abbrev weylPlusPattern (v : Equiv.Perm (Fin r)) (i j : Fin r) : Prop := i < j ∧ v i < v j

/-- Upper positions whose order is reversed by `v`. -/
abbrev weylMinusPattern (v : Equiv.Perm (Fin r)) (i j : Fin r) : Prop := i < j ∧ v j < v i

abbrev fullUpperTransitive : ∀ ⦃i k j : Fin r⦄, fullUpperPattern i k → fullUpperPattern k j →
    fullUpperPattern i j := fun _ _ _ a b => a.trans b

abbrev weylPlusTransitive (v : Equiv.Perm (Fin r)) :
    ∀ ⦃i k j : Fin r⦄, weylPlusPattern v i k → weylPlusPattern v k j → weylPlusPattern v i j :=
  fun _ _ _ a b => ⟨a.1.trans b.1, a.2.trans b.2⟩

abbrev weylMinusTransitive (v : Equiv.Perm (Fin r)) :
    ∀ ⦃i k j : Fin r⦄, weylMinusPattern v i k → weylMinusPattern v k j → weylMinusPattern v i j :=
  fun _ _ _ a b => ⟨a.1.trans b.1, b.2.trans a.2⟩

abbrev FullUpper (R : Type u) [CommRing R] (r : ℕ) :=
  unitriangularPattern (R := R) (fullUpperPattern (r := r)) fullUpperTransitive

abbrev WeylPlus (R : Type u) [CommRing R] (v : Equiv.Perm (Fin r)) :=
  unitriangularPattern (R := R) (weylPlusPattern v) (weylPlusTransitive v)

abbrev WeylMinus (R : Type u) [CommRing R] (v : Equiv.Perm (Fin r)) :=
  unitriangularPattern (R := R) (weylMinusPattern v) (weylMinusTransitive v)

variable {R : Type u} [CommRing R] (v : Equiv.Perm (Fin r))

/-- Forgetting full pattern support identifies the full pattern group with the usual upper
unitriangular group. -/
def fullUpperEquiv : FullUpper R r ≃* upperUnipotent r R where
  toFun := Subtype.val
  invFun x := ⟨x, fun ij h => False.elim (h ij.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The plus-pattern group is the usual intersection of two upper unitriangular groups. -/
def weylPlusEquiv : WeylPlus R v ≃ permutationUnipotentPlus r R v where
  toFun x := ⟨x.val.val, (mem_permutationUnipotentPlus_iff_entries r R v _).2 ⟨x.val.property,
    fun i j hji => by
      rcases lt_or_ge i j with hij | hij
      · exact x.property ⟨(i, j), hij⟩ (fun hp => (not_lt_of_gt hji) hp.2)
      · exact x.val.property.1 (lt_of_le_of_ne hij (fun h => hji.ne (congrArg v h)))⟩⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, fun ij hn => by
    have hne := v.injective.ne ij.2.ne
    exact ((mem_permutationUnipotentPlus_iff_entries r R v _).1 x.property).2
      _ _ (lt_of_le_of_ne (not_lt.mp (fun h => hn ⟨ij.2, h⟩)) hne.symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The minus-pattern group is the intersection with the permuted lower unitriangular group. -/
def weylMinusEquiv : WeylMinus R v ≃ permutationUnipotentMinus r R v where
  toFun x := ⟨x.val.val, (mem_permutationUnipotentMinus_iff_entries r R v _).2 ⟨x.val.property,
    fun i j hij => by
      rcases lt_or_ge i j with hij' | hij'
      · exact x.property ⟨(i, j), hij'⟩ (fun hp => (not_lt_of_gt hij) hp.2)
      · exact x.val.property.1 (lt_of_le_of_ne hij' (fun h => hij.ne (congrArg v h.symm)))⟩⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, fun ij hn => by
    have hne := v.injective.ne ij.2.ne
    exact ((mem_permutationUnipotentMinus_iff_entries r R v _).1 x.property).2
      _ _ (lt_of_le_of_ne (not_lt.mp (fun h => hn ⟨ij.2, h⟩)) hne)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inclusion of the Weyl plus pattern in the full group. -/
def weylPlusInclusion : WeylPlus R v →* FullUpper R r :=
  unitriangularPatternInclusion (fun _ _ h => h.1)

/-- The inclusion of the Weyl minus pattern in the full group. -/
def weylMinusInclusion : WeylMinus R v →* FullUpper R r :=
  unitriangularPatternInclusion (fun _ _ h => h.1)

/-- Every upper unitriangular matrix factors uniquely as a plus times a minus matrix. -/
def borelWeylFactorization : (WeylPlus R v × WeylMinus R v) ≃ FullUpper R r :=
  ((weylPlusEquiv v).prodCongr (weylMinusEquiv v)).trans <|
    (Equiv.ofBijective (UpperUnipotentFactorization.mulMap r R v)
      ⟨UpperUnipotentFactorization.mulMap_injective r R v,
        fun x => ⟨_, UpperUnipotentFactorization.mulMap_factorMap r R v x⟩⟩).trans
      (fullUpperEquiv (R := R)).symm.toEquiv

@[simp] theorem borelWeylFactorization_apply (x : WeylPlus R v × WeylMinus R v) :
    borelWeylFactorization v x = weylPlusInclusion v x.1 * weylMinusInclusion v x.2 := rfl

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- The Weyl factorization is a homeomorphism for the subgroup topologies. -/
def borelWeylFactorizationHomeomorph : (WeylPlus R v × WeylMinus R v) ≃ₜ FullUpper R r := by
  let eP : WeylPlus R v ≃ₜ permutationUnipotentPlus r R v :=
    { toEquiv := weylPlusEquiv v
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  let eV : WeylMinus R v ≃ₜ permutationUnipotentMinus r R v :=
    { toEquiv := weylMinusEquiv v
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  let eN : FullUpper R r ≃ₜ upperUnipotent r R :=
    { toEquiv := fullUpperEquiv.toEquiv
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  exact (eP.prodCongr eV).trans ((UpperUnipotentFactorization.homeomorph r R v).trans eN.symm)

@[simp] theorem borelWeylFactorizationHomeomorph_apply (x : WeylPlus R v × WeylMinus R v) :
    borelWeylFactorizationHomeomorph v x = weylPlusInclusion v x.1 * weylMinusInclusion v x.2 := rfl

end Topology

/-- Inversions of `v` are the allowed strict entries of the minus pattern. -/
def weylMinusEntryEquiv : permutationInversions r v ≃ UnitriangularPatternEntry (weylMinusPattern v) where
  toFun ij := ⟨⟨ij.val, (mem_permutationInversions_iff r v ij.val).1 ij.property |>.1⟩,
    (mem_permutationInversions_iff r v ij.val).1 ij.property⟩
  invFun ij := ⟨ij.val.val, (mem_permutationInversions_iff r v ij.val.val).2
    ij.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Adeles

variable (K : Type u) [Field K] [NumberField K]

local notation "N" => FullUpper (Adeles K) r
local notation "H" => WeylPlus (Adeles K) v
local notation "V" => WeylMinus (Adeles K) v
local notation "Γ" => rationalPatternSubgroup K (fullUpperPattern (r := r)) fullUpperTransitive

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    MeasurableSpace (unitriangularPattern (R := Adeles K) P hP) := borel _
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    BorelSpace (unitriangularPattern (R := Adeles K) P hP) := ⟨rfl⟩
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)
    [DecidableRel P] : SecondCountableTopology (unitriangularPattern (R := Adeles K) P hP) :=
  (unitriangularPatternHomeomorph (R := Adeles K) P hP).secondCountableTopology

/-- In the group coordinates, the plus-minus product transports the two entry measures
to the full unitriangular entry measure. -/
theorem measurePreserving_borelWeylFactorization (μ : Measure (Adeles K)) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] :
    MeasurePreserving (borelWeylFactorizationHomeomorph (R := Adeles K) v)
      ((patternAdeleMeasure K (weylPlusPattern v) (weylPlusTransitive v) μ).prod
        (patternAdeleMeasure K (weylMinusPattern v) (weylMinusTransitive v) μ))
      (patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ) := by
  let eP := unitriangularPatternHomeomorph (R := Adeles K) (weylPlusPattern v) (weylPlusTransitive v)
  let eV := unitriangularPatternHomeomorph (R := Adeles K) (weylMinusPattern v) (weylMinusTransitive v)
  let eN := unitriangularPatternHomeomorph (R := Adeles K) (fullUpperPattern (r := r)) fullUpperTransitive
  let φ := borelWeylFactorizationHomeomorph (R := Adeles K) v
  let νP := Measure.pi (fun _ : UnitriangularPatternEntry (weylPlusPattern v) => μ)
  let νV := Measure.pi (fun _ : UnitriangularPatternEntry (weylMinusPattern v) => μ)
  let νN := Measure.pi (fun _ : UnitriangularPatternEntry (fullUpperPattern (r := r)) => μ)
  have hp : MeasurePreserving eP.symm νP
      (patternAdeleMeasure K (weylPlusPattern v) (weylPlusTransitive v) μ) :=
    ⟨eP.symm.measurable, rfl⟩
  have hv : MeasurePreserving eV.symm νV
      (patternAdeleMeasure K (weylMinusPattern v) (weylMinusTransitive v) μ) :=
    ⟨eV.symm.measurable, rfl⟩
  have hprod := hp.prod hv
  have hU (i j : Fin r) : fullUpperPattern i j ↔ weylPlusPattern v i j ∨ weylMinusPattern v i j :=
    ⟨fun h => (lt_or_gt_of_ne (v.injective.ne h.ne)).imp (fun hi => ⟨h, hi⟩) (fun hj => ⟨h, hj⟩),
      fun h => h.elim And.left And.left⟩
  have hdisj (i j : Fin r) (h₁ : weylPlusPattern v i j) (h₂ : weylMinusPattern v i j) : False :=
    lt_asymm h₁.2 h₂.2
  have h := measurePreserving_unitriangularPatternProduct (weylPlusPattern v)
    (weylMinusPattern v) fullUpperPattern (weylPlusTransitive v) (weylMinusTransitive v)
    fullUpperTransitive hU hdisj μ
  have h' : MeasurePreserving (fun x => eN (φ (Prod.map eP.symm eV.symm x)))
      (νP.prod νV) νN := h
  refine ⟨φ.measurable, ?_⟩
  rw [← hprod.map_eq, Measure.map_map φ.measurable hprod.measurable]
  change Measure.map (φ ∘ Prod.map eP.symm eV.symm) (νP.prod νV) = Measure.map eN.symm νN
  rw [← h'.map_eq, Measure.map_map eN.symm.measurable h'.measurable]
  congr 1
  funext x
  exact (eN.symm_apply_apply _).symm

/-- The embedding of rational elements of the plus pattern into the full adelic group. -/
def weylPlusRational : WeylPlus K v →* N :=
  (weylPlusInclusion v).comp (rationalPatternHom K (weylPlusPattern v) (weylPlusTransitive v))

/-- The embedding of rational elements of the minus pattern into the full adelic group. -/
def weylMinusRational : WeylMinus K v →* N :=
  (weylMinusInclusion v).comp (rationalPatternHom K (weylMinusPattern v) (weylMinusTransitive v))

/-- The embedded rational plus subgroup is contained in the full rational group. -/
theorem weylPlusRational_range_le : (weylPlusRational v K).range ≤ Γ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨weylPlusInclusion v x, rfl⟩

theorem weylMinusRational_mem (x : WeylMinus K v) : weylMinusRational v K x ∈ Γ :=
  ⟨weylMinusInclusion v x, rfl⟩

/-- Writing `H` for the embedded rational plus subgroup and `Γ` for the embedded full
rational group, each class in `H \ Γ` has exactly one rational minus representative.
The representative `q` of `γ` satisfies `Hq = Hγ`. -/
theorem existsUnique_weylMinusRational_rep (γ : N) (hγ : γ ∈ Γ) :
    ∃! q : WeylMinus K v, γ * (weylMinusRational v K q)⁻¹ ∈ (weylPlusRational v K).range := by
  obtain ⟨x, rfl⟩ := hγ
  let φ := borelWeylFactorization (R := K) v
  obtain ⟨⟨p, q⟩, hpq⟩ := φ.surjective x
  let d := rationalPatternHom K (fullUpperPattern (r := r)) fullUpperTransitive
  have he (a : WeylPlus K v) (b : WeylMinus K v) :
      d (φ (a, b)) = weylPlusRational v K a * weylMinusRational v K b := by
    change d (weylPlusInclusion v a * weylMinusInclusion v b) = _
    rw [map_mul]
    rfl
  change ∃! q, d x * (weylMinusRational v K q)⁻¹ ∈ (weylPlusRational v K).range
  refine ⟨q, ⟨p, ?_⟩, ?_⟩
  · rw [← hpq, he, mul_inv_cancel_right]
  · rintro b ⟨a, ha⟩
    have h : d (φ (a, b)) = d (φ (p, q)) := by
      rw [hpq, he, ha, inv_mul_cancel_right]
    have hi := rationalPatternHom_injective K (fullUpperPattern (r := r)) fullUpperTransitive
    exact congrArg Prod.snd (φ.injective (hi h))

end Adeles

end Langlands.Covering.GenuineAutomorphic
