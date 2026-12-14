import Langlands.Shimura.Unitary.HarrisClozelRealBaseTwist
import Langlands.Global.AdelicIwasawaAssembly

/-! # Product levels over the totally real subfield -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 500000

open NumberField Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct CategoryTheory.MonObj NumberField
open CategoryTheory AlgebraicGeometry Filter
open scoped Classical
namespace Langlands.Shimura.HarrisClozel
open scoped PlaceFactor

private theorem eventually_all_choices {I : Type} {X : I → Type} [∀ i, Nonempty (X i)]
    {p : ∀ i, X i → Prop} (h : ∀ f : ∀ i, X i, ∀ᶠ i in cofinite, p i (f i)) :
    ∀ᶠ i in cofinite, ∀ x, p i x := by
  have hchoose (i : I) : ∃ x, p i x → ∀ y, p i y := by
    by_cases hi : ∀ y, p i y
    · exact ⟨Classical.arbitrary _, fun _ => hi⟩
    obtain ⟨x, hx⟩ := not_forall.mp hi
    exact ⟨x, fun H => (hx H).elim⟩
  choose f hf using hchoose
  exact (h f).mono hf

section Levels
variable {K : Type} [Field K] [NumberField K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffine G.X.left] (V : ∀ v : Global.FinitePlace K, OpenSubgroup (PlaceGroupPoints K G (.inr v)))

omit [IsAffine G.X.left] in
/-- A family whose every selection is realized by an adelic point is uniformly integral. -/
theorem uniformlyIntegral_of_level_selections
    (h : ∀ f : ∀ v, V v, ∃ y : AdelicGroupPoints K G,
      ∀ v, atPlace K G (.inr v) y = (f v).val) :
    IsUniformlyIntegral K G (extendFinite K G fun v => (V v).toSubgroup) := by
  intro a
  suffices hh : ∀ᶠ v in cofinite, ∀ x : V v,
      G.affinePointEvaluation (placeCompletion K (.inr v)) x.val a ∈ v.adicCompletionIntegers K from
    hh.mono fun _ hv x hx => hv ⟨x, hx⟩
  apply eventually_all_choices
  intro f
  obtain ⟨y, hy⟩ := h f
  filter_upwards [eventually_atPlace_evaluation_mem K G y a] with v hv
  rw [← hy]
  exact hv

private theorem exists_level_selection
    (hV : IsUniformlyIntegral K G (extendFinite K G fun v => (V v).toSubgroup))
    (f : ∀ v, V v) : ∃ y : AdelicGroupPoints K G, ∀ v, atPlace K G (.inr v) y = (f v).val := by
  let k : ∀ i, extendFinite K G (fun v => (V v).toSubgroup) i := fun i => match i with
    | .inl _ => 1
    | .inr v => f v
  exact ⟨hV.compactProductLift.lift k, fun v => hV.compactProductLift.eval_lift k (.inr v)⟩

/-- An adelic automorphism acting placewise preserves the levels at almost all
finite places, uniformly in the local point. -/
theorem eventually_mem_iff_of_level_automorphism
    (hV : IsUniformlyIntegral K G (extendFinite K G fun v => (V v).toSubgroup))
    (hev : ∀ y : AdelicGroupPoints K G, ∀ᶠ v in cofinite, atPlace K G (.inr v) y ∈ V v)
    (T : AdelicGroupPoints K G ≃* AdelicGroupPoints K G)
    (t : ∀ v : Global.FinitePlace K,
      PlaceGroupPoints K G (.inr v) ≃ₜ* PlaceGroupPoints K G (.inr v))
    (ht : ∀ v y, atPlace K G (.inr v) (T y) = t v (atPlace K G (.inr v) y)) :
    ∀ᶠ v in cofinite, ∀ x, t v x ∈ V v ↔ x ∈ V v := by
  suffices hh : ∀ᶠ v in cofinite, ∀ x : V v, t v x ∈ V v ∧ (t v).symm x ∈ V v by
    filter_upwards [hh] with v hv x
    refine ⟨fun h => ?_, fun h => (hv ⟨x, h⟩).1⟩
    have hx : (t v).symm (t v x) ∈ V v := (hv ⟨t v x, h⟩).2
    rwa [ContinuousMulEquiv.symm_apply_apply] at hx
  apply eventually_all_choices
  intro f
  obtain ⟨y, hy⟩ := exists_level_selection V hV f
  filter_upwards [hev (T y), hev (T.symm y)] with v h₁ h₂
  rw [ht, hy] at h₁
  have he := ht v (T.symm y)
  rw [MulEquiv.apply_symm_apply, hy] at he
  exact ⟨h₁, by rw [he, ContinuousMulEquiv.symm_apply_apply]; exact h₂⟩

end Levels
variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)

local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)
local notation "factors" => divisionRealBaseFactors (F := F) (A := A)

variable (U : ∀ w : Global.FinitePlace F,
  OpenSubgroup (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)))

/-- The pullback of the product of CM levels at the places above `v`. -/
def divisionRealBaseLevel (v : Global.FinitePlace E) :
    OpenSubgroup (PlaceGroupPoints E Ge (.inr v)) :=
  OpenSubgroup.comap (factors v).toMonoidHom (factors v).continuous
    { toSubgroup := Subgroup.pi Set.univ fun w : FinitePlacesAbove F v => (U w.1).toSubgroup
      isOpen' := isOpen_set_pi Set.finite_univ fun w _ => (U w.1).isOpen }

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
theorem mem_divisionRealBaseLevel (v : Global.FinitePlace E) (x : PlaceGroupPoints E Ge (.inr v)) :
    x ∈ divisionRealBaseLevel U v ↔ ∀ w : FinitePlacesAbove F v, factors v x w ∈ U w.1 := by
  change (∀ w ∈ Set.univ, factors v x w ∈ U w.1) ↔ _
  simp

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
theorem isCompact_divisionRealBaseLevel (hU : ∀ w, IsCompact (U w : Set (PlaceGroupPoints F Gd (.inr w))))
    (v : Global.FinitePlace E) : IsCompact (divisionRealBaseLevel U v : Set (PlaceGroupPoints E Ge (.inr v))) :=
  (factors v).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun w : FinitePlacesAbove F v => hU w.1)

theorem atPlace_mem_divisionRealBaseLevel (v : Global.FinitePlace E) (x : AdelicGroupPoints F Gd) :
    atPlace E Ge (.inr v) (regroup x) ∈ divisionRealBaseLevel U v ↔
      ∀ w : FinitePlacesAbove F v, atPlace F Gd (.inr w.1) x ∈ U w.1 := by
  rw [mem_divisionRealBaseLevel]
  exact forall_congr' fun w => by rw [divisionRealBaseFactors_atPlace]

/-- The product levels retain uniform integrality over the smaller field. -/
theorem isUniformlyIntegral_divisionRealBaseLevel
    (hU : IsUniformlyIntegral F Gd (extendFinite F Gd fun w => (U w).toSubgroup)) :
    IsUniformlyIntegral E Ge (extendFinite E Ge fun v => (divisionRealBaseLevel U v).toSubgroup) := by
  apply uniformlyIntegral_of_level_selections (divisionRealBaseLevel U)
  intro f
  let above (p : Global.FinitePlace F) : FinitePlacesAbove F (p.under (𝓞 E)) :=
    ⟨p, liesOver_under p⟩
  let g (p : Global.FinitePlace F) : U p :=
    ⟨factors (p.under (𝓞 E)) (f _).val (above p),
      (mem_divisionRealBaseLevel U _ _).mp (f _).property (above p)⟩
  obtain ⟨x, hx⟩ := exists_level_selection U hU g
  refine ⟨regroup x, fun v => ?_⟩
  apply (factors v).injective
  funext w
  rw [divisionRealBaseFactors_atPlace, hx]
  obtain ⟨p, hp⟩ := w
  have h : p.under (𝓞 E) = v := finitePlacesAbove_under v ⟨p, hp⟩
  subst v
  rfl

/-- Every adele belongs to the product levels at almost all finite places. -/
theorem eventually_mem_divisionRealBaseLevel
    (hev : ∀ x : AdelicGroupPoints F Gd, ∀ᶠ w in cofinite, atPlace F Gd (.inr w) x ∈ U w)
    (y : AdelicGroupPoints E Ge) :
    ∀ᶠ v in cofinite, atPlace E Ge (.inr v) y ∈ divisionRealBaseLevel U v := by
  obtain ⟨x, rfl⟩ := (regroup).surjective y
  apply eventually_cofinite.mpr
  refine ((eventually_cofinite.mp (hev x)).image (fun w => w.under (𝓞 E))).subset ?_
  intro v hv
  by_contra hn
  apply hv
  rw [atPlace_mem_divisionRealBaseLevel]
  intro w
  by_contra hw
  exact hn ⟨w.1, hw, finitePlacesAbove_under v w⟩

variable [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

/-- The transported twist preserves the product levels outside a finite set. -/
theorem eventually_divisionRealBaseLocalTwist_mem_iff
    (hU : IsUniformlyIntegral F Gd (extendFinite F Gd fun w => (U w).toSubgroup))
    (hev : ∀ x : AdelicGroupPoints F Gd, ∀ᶠ w in cofinite, atPlace F Gd (.inr w) x ∈ U w) :
    ∀ᶠ v : Global.FinitePlace E in cofinite, ∀ x,
      divisionRealBaseLocalTwist D (.inr v) x ∈ divisionRealBaseLevel U v ↔
        x ∈ divisionRealBaseLevel U v :=
  eventually_mem_iff_of_level_automorphism (divisionRealBaseLevel U)
    (isUniformlyIntegral_divisionRealBaseLevel U hU)
    (eventually_mem_divisionRealBaseLevel U hev) (divisionRealBaseTwist D).toMulEquiv
    (fun v => divisionRealBaseLocalTwist D (.inr v)) (fun v => atPlace_divisionRealBaseTwist D (.inr v))

end Langlands.Shimura.HarrisClozel
