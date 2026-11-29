import Langlands.Global.AdelicLocalInclusion
import Langlands.Global.AdelicGroupPointTopology

/-! # A finite family of local factors and its adelic complement -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Global.AdelicGroupPoints

universe u v

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  {I : Type v} (j : I ↪ Place F)

attribute [local instance] Classical.propDecidable

private def supportedSubgroups (i : Place F) : Subgroup (PlaceGroupPoints F G i) :=
  if i ∈ Set.range j then ⊤ else ⊥

omit [IsAffine G.X.left] in
private theorem supportedSubgroups_integral [Finite I] :
    IsUniformlyIntegral F G (supportedSubgroups F G j) := by
  intro a
  have hj : ∀ᶠ v : FinitePlace F in cofinite, Sum.inr v ∉ Set.range j :=
    Sum.inr_injective.tendsto_cofinite.eventually (Set.finite_range j).compl_mem_cofinite
  filter_upwards [hj, eventually_atPlace_evaluation_mem F G 1 a] with v hv ha
  intro g hg
  simp only [supportedSubgroups, ite_eq_right hv, Subgroup.mem_bot] at hg
  simpa [hg] using ha

private def supportedValue (x : ∀ a, PlaceGroupPoints F G (j a)) (i : Place F) :
    PlaceGroupPoints F G i :=
  if hi : i ∈ Set.range j then hi.choose_spec ▸ x hi.choose else 1

omit [IsAffine G.X.left] in
private theorem supportedValue_transport (x : ∀ a, PlaceGroupPoints F G (j a))
    {a b : I} (h : j a = j b) : h ▸ x a = x b := by
  obtain rfl := j.injective h
  rfl

omit [IsAffine G.X.left] in
@[simp] private theorem supportedValue_selected
    (x : ∀ a, PlaceGroupPoints F G (j a)) (a : I) :
    supportedValue F G j x (j a) = x a := by
  have ha : j a ∈ Set.range j := ⟨a, rfl⟩
  rw [supportedValue, dite_eq_left ha]
  exact supportedValue_transport F G j x ha.choose_spec

private def supportedFamily (x : ∀ a, PlaceGroupPoints F G (j a)) :
    ∀ i, supportedSubgroups F G j i := fun i =>
  ⟨supportedValue F G j x i, by
    by_cases hi : i ∈ Set.range j <;> simp [supportedSubgroups, supportedValue, hi]⟩

omit [IsAffine G.X.left] in
private theorem continuous_supportedFamily : Continuous (supportedFamily F G j) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  by_cases hi : i ∈ Set.range j
  · obtain ⟨a, rfl⟩ := hi
    simpa only [supportedValue_selected] using
      (continuous_apply a : Continuous (fun x : ∀ b, PlaceGroupPoints F G (j b) => x a))
  · simpa only [supportedValue, dite_eq_right hi] using
      (continuous_const : Continuous
        (fun _ : ∀ b, PlaceGroupPoints F G (j b) => (1 : PlaceGroupPoints F G i)))

section Insertion

variable [Finite I]

private def insertFiniteFactorsFun (x : ∀ a, PlaceGroupPoints F G (j a)) :
    AdelicGroupPoints F G :=
  (supportedSubgroups_integral F G j).compactProductLift.lift (supportedFamily F G j x)

private theorem atPlace_insertFiniteFactorsFun (x : ∀ a, PlaceGroupPoints F G (j a))
    (i : Place F) :
    atPlace F G i (insertFiniteFactorsFun F G j x) = supportedValue F G j x i :=
  (supportedSubgroups_integral F G j).compactProductLift.eval_lift _ _

/-- Insert the specified local factors and use identity at every other place. -/
def insertFiniteFactors : (∀ a, PlaceGroupPoints F G (j a)) →ₜ* AdelicGroupPoints F G where
  toFun := insertFiniteFactorsFun F G j
  continuous_toFun := (supportedSubgroups_integral F G j).compactProductLift.continuous_lift.comp
    (continuous_supportedFamily F G j)
  map_one' := by
    apply ext_atPlace F G
    intro i
    rw [atPlace_insertFiniteFactorsFun, map_one]
    by_cases hi : i ∈ Set.range j
    · obtain ⟨a, rfl⟩ := hi
      rw [supportedValue_selected, Pi.one_apply]
    · simp [supportedValue, hi]
  map_mul' x y := by
    apply ext_atPlace F G
    intro i
    rw [map_mul, atPlace_insertFiniteFactorsFun, atPlace_insertFiniteFactorsFun,
      atPlace_insertFiniteFactorsFun]
    by_cases hi : i ∈ Set.range j
    · obtain ⟨a, rfl⟩ := hi
      simp
    · simp [supportedValue, hi]

@[simp] theorem atPlace_insertFiniteFactors (x : ∀ a, PlaceGroupPoints F G (j a)) (a : I) :
    atPlace F G (j a) (insertFiniteFactors F G j x) = x a :=
  (atPlace_insertFiniteFactorsFun F G j x (j a)).trans (supportedValue_selected F G j x a)

theorem atPlace_insertFiniteFactors_of_notMem (x : ∀ a, PlaceGroupPoints F G (j a))
    {i : Place F} (hi : i ∉ Set.range j) :
    atPlace F G i (insertFiniteFactors F G j x) = 1 :=
  (atPlace_insertFiniteFactorsFun F G j x i).trans (dite_eq_right hi)

end Insertion

/-- The simultaneous continuous projection to the selected places. -/
def projectFiniteFactors : AdelicGroupPoints F G →ₜ* (∀ a, PlaceGroupPoints F G (j a)) where
  toFun g a := atPlace F G (j a) g
  continuous_toFun := continuous_pi fun a => (atPlace F G (j a)).continuous
  map_one' := funext fun a => map_one (atPlace F G (j a))
  map_mul' x y := funext fun a => map_mul (atPlace F G (j a)) x y

/-- The subgroup equal to identity at all selected places. -/
def finiteFactorComplement : Subgroup (AdelicGroupPoints F G) :=
  (projectFiniteFactors F G j).toMonoidHom.ker

omit [IsAffine G.X.left] in
@[simp] theorem mem_finiteFactorComplement (g : AdelicGroupPoints F G) :
    g ∈ finiteFactorComplement F G j ↔ ∀ a, atPlace F G (j a) g = 1 := by
  change projectFiniteFactors F G j g = 1 ↔ _
  exact ⟨fun h a => congrFun h a, funext⟩

theorem isClosed_finiteFactorComplement :
    IsClosed (finiteFactorComplement F G j : Set (AdelicGroupPoints F G)) :=
  isClosed_singleton.preimage (projectFiniteFactors F G j).continuous

instance [LocallyOfFiniteType G.X.hom] : LocallyCompactSpace (finiteFactorComplement F G j) :=
  (isClosed_finiteFactorComplement F G j).locallyCompactSpace

section Complement

variable [Finite I]

private def dropFiniteFactorsFun (g : AdelicGroupPoints F G) : finiteFactorComplement F G j :=
  ⟨g * (insertFiniteFactors F G j (projectFiniteFactors F G j g))⁻¹, by
    rw [mem_finiteFactorComplement]
    intro a
    rw [map_mul, map_inv, atPlace_insertFiniteFactors]
    exact mul_inv_cancel _⟩

private theorem atPlace_dropFiniteFactorsFun_selected (g : AdelicGroupPoints F G) (a : I) :
    atPlace F G (j a) (dropFiniteFactorsFun F G j g) = 1 :=
  (mem_finiteFactorComplement F G j _).mp (dropFiniteFactorsFun F G j g).property a

private theorem atPlace_dropFiniteFactorsFun_away (g : AdelicGroupPoints F G)
    {i : Place F} (hi : i ∉ Set.range j) :
    atPlace F G i (dropFiniteFactorsFun F G j g) = atPlace F G i g := by
  simp only [dropFiniteFactorsFun, map_mul, map_inv,
    atPlace_insertFiniteFactors_of_notMem F G j _ hi, inv_one, mul_one]

/-- Put identity at the selected places and retain the components elsewhere. -/
def dropFiniteFactors : AdelicGroupPoints F G →ₜ* finiteFactorComplement F G j where
  toFun := dropFiniteFactorsFun F G j
  continuous_toFun := (continuous_id.mul ((insertFiniteFactors F G j).continuous.comp
    (projectFiniteFactors F G j).continuous).inv).subtype_mk _
  map_one' := by
    apply Subtype.ext
    simp [dropFiniteFactorsFun]
  map_mul' x y := by
    apply Subtype.ext
    apply ext_atPlace F G
    intro i
    change atPlace F G i (dropFiniteFactorsFun F G j (x * y)) =
      atPlace F G i ((dropFiniteFactorsFun F G j x : AdelicGroupPoints F G) *
        (dropFiniteFactorsFun F G j y : AdelicGroupPoints F G))
    rw [map_mul]
    by_cases hi : i ∈ Set.range j
    · obtain ⟨a, rfl⟩ := hi
      simp only [atPlace_dropFiniteFactorsFun_selected, mul_one]
    · simp only [atPlace_dropFiniteFactorsFun_away F G j _ hi, map_mul]

theorem atPlace_dropFiniteFactors_of_notMem (g : AdelicGroupPoints F G)
    {i : Place F} (hi : i ∉ Set.range j) :
    atPlace F G i (dropFiniteFactors F G j g) = atPlace F G i g :=
  atPlace_dropFiniteFactorsFun_away F G j g hi

@[simp] theorem dropFiniteFactors_ofPlace (a : I) (g : PlaceGroupPoints F G (j a)) :
    dropFiniteFactors F G j (ofPlace F G (j a) g) = 1 := by
  apply Subtype.ext
  apply ext_atPlace F G
  intro i
  rw [Subgroup.coe_one, map_one]
  by_cases hi : i ∈ Set.range j
  · obtain ⟨b, rfl⟩ := hi
    exact atPlace_dropFiniteFactorsFun_selected F G j _ b
  · rw [atPlace_dropFiniteFactors_of_notMem F G j _ hi]
    exact atPlace_ofPlace_of_ne F G _ _ (fun h => hi ⟨a, h.symm⟩) g

theorem dropFiniteFactors_mul_insertFiniteFactors (g : AdelicGroupPoints F G) :
    (dropFiniteFactors F G j g : AdelicGroupPoints F G) *
      insertFiniteFactors F G j (projectFiniteFactors F G j g) = g := by
  change g * (insertFiniteFactors F G j (projectFiniteFactors F G j g))⁻¹ * _ = g
  simp [mul_assoc]

end Complement

end Langlands.Global.AdelicGroupPoints
