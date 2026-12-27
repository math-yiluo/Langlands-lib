import Langlands.Stabilization.Geometric.DescentRestriction

/-! # The local Levi families in the geometric splitting formulas -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped Classical

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]
  {M G : GroupScheme (Spec (CommRingCat.of F))} {V : Finset (Place F)}
  {L : V → Type*} {m : M ⟶ G}

/-- The local relative height spaces for the fixed inclusion. -/
abbrev familyHeight (m : M ⟶ G) (v : Place F) :=
  ↥(relativeHeight ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map m))

/-- The local Levi subspaces modulo the local ambient directions. The
diagonal followed by projection is the identity on the global relative space.
The two extreme labels are distinct since the global Levi is proper. -/
structure LeviFamily (m : M ⟶ G) (L : V → Type*) where
  base : ∀ v, L v
  full : ∀ v, L v
  ne : ∀ v, full v ≠ base v
  space : ∀ v : V, L v → Submodule ℝ (familyHeight m v)
  ambient : ∀ v, space v (full v) = ⊥
  maximal : ∀ v l, space v l = ⊤ → l = base v
  diag : ∀ v : V, relativeHeight m →ₗ[ℝ] familyHeight m v
  left : ∀ v z, projectRelative (algebraBaseMap F (AtPlace F v.val)) m (diag v z) = z

namespace LeviFamily

variable (D : LeviFamily m L)

/-- The spanning part of the direct sum condition, after passage to the
local relative quotients. -/
def Covers (l : ∀ v, L v) : Prop :=
  ∀ x : ∀ v : V, familyHeight m v, ∃ z, ∀ v, x v - D.diag v z ∈ D.space v (l v)

/-- The support requirement on the volume ratios. -/
def Supported (c : (∀ v, L v) → ℂ) : Prop := ∀ l, c l ≠ 0 → D.Covers l

/-- Pass from spanning before quotienting by the local ambient directions
to the condition on relative spaces. -/
theorem covers_of_span (l : ∀ v, L v) {Y : V → Type*}
    [∀ v, AddCommGroup (Y v)] [∀ v, Module ℝ (Y v)]
    (q : ∀ v : V, Y v →ₗ[ℝ] familyHeight m v) (hq : ∀ v, Function.Surjective (q v))
    (δ : ∀ v, relativeHeight m →ₗ[ℝ] Y v) (hδ : ∀ v z, q v (δ v z) = D.diag v z)
    (U : ∀ v, Submodule ℝ (Y v)) (hU : ∀ v, (U v).map (q v) ≤ D.space v (l v))
    (span : ∀ y : ∀ v, Y v, ∃ z, ∀ v, y v - δ v z ∈ U v) :
    D.Covers l := by
  intro x
  choose y hy using fun v => hq v (x v)
  obtain ⟨z, hz⟩ := span y
  exact ⟨z, fun v => hU v ⟨_, hz v, by rw [map_sub, hy, hδ]⟩⟩

theorem supported_mul {c : (∀ v, L v) → ℂ} (hc : D.Supported c)
    (k : (∀ v, L v) → ℂ) : D.Supported (fun l => c l * k l) :=
  fun l h => hc l (left_ne_zero_of_mul h)

/-- One ambient group and complementary base Levis. -/
def single (v : V) : ∀ w, L w := Function.update D.base v (D.full v)

@[simp] theorem single_self (v : V) : D.single v v = D.full v := Function.update_self ..

theorem single_other {w v : V} (h : w ≠ v) : D.single v w = D.base w :=
  Function.update_of_ne h ..

theorem single_injective : Function.Injective D.single := by
  intro v w h
  by_contra hn
  exact D.ne v ((D.single_self v).symm.trans ((congrFun h v).trans (D.single_other hn)))

/-- An ambient entry forces the diagonal parameter, even when the places
have different relative ranks. -/
theorem forced {l : ∀ v, L v} {v : V} (h : l v = D.full v)
    {x : ∀ w : V, familyHeight m w} {z : relativeHeight m}
    (hz : ∀ w, x w - D.diag w z ∈ D.space w (l w)) :
    x v = D.diag v z ∧ projectRelative (algebraBaseMap F (AtPlace F v.val)) m (x v) = z := by
  have he := hz v
  rw [h, D.ambient, Submodule.mem_bot] at he
  have h' : x v = D.diag v z := sub_eq_zero.mp he
  exact ⟨h', by rw [h', D.left]⟩

theorem full_bijective {l : ∀ v, L v} (hc : D.Covers l) {v : V} (h : l v = D.full v) :
    Function.Bijective (projectRelative (algebraBaseMap F (AtPlace F v.val)) m) := by
  refine ⟨Function.LeftInverse.injective (g := D.diag v) ?_, fun z => ⟨_, D.left v z⟩⟩
  intro x
  obtain ⟨z, hz⟩ := hc (Pi.single v x)
  obtain ⟨he, hp⟩ := D.forced h hz
  rw [Pi.single_eq_same] at he hp
  rw [hp, he]

theorem eq_single {l : ∀ v, L v} (hc : D.Covers l) {v : V} (h : l v = D.full v) :
    l = D.single v := by
  funext w
  by_cases e : w = v
  · subst w
    exact h.trans (D.single_self v).symm
  rw [D.single_other e]
  apply D.maximal
  apply top_unique
  intro x _
  obtain ⟨z, hz⟩ := hc (Pi.single w x)
  have hp := (D.forced h hz).2
  rw [Pi.single_eq_of_ne (Ne.symm e), map_zero] at hp
  have hw := hz w
  rw [Pi.single_eq_same, ← hp, map_zero] at hw
  exact (show x - (0 : familyHeight m w) = x from sub_zero x) ▸ hw

variable {c : (∀ v, L v) → ℂ}

theorem single_zero (hc : D.Supported c) (v : V) (hv : v.val.isRight)
    (hn : v.val ∉ geometricPlaces V m) : c (D.single v) = 0 := by
  by_contra h
  exact hn ((mem_geometricPlaces V m v).mpr
    ⟨v.property, hv, D.full_bijective (hc _ h) (D.single_self v)⟩)

variable [∀ v, Fintype (L v)]

/-- A sum over the local Levis with the specified splitting coefficients. -/
def expansion (d : (∀ v, L v) → ℂ) (I : ∀ v, L v → ℂ) : ℂ :=
  ∑ l, d l * ∏ v, I v (l v)

/-- Extract all the terms containing an ambient factor. -/
theorem extract (hc : D.Supported c) (p : (∀ v, L v) → ℂ)
    (hz : ∀ l, (∀ v, l v ≠ D.full v) → p l = 0) :
    (∑ l, c l * p l) = ∑ v, c (D.single v) * p (D.single v) := by
  rw [← Finset.sum_image (f := fun l => c l * p l) D.single_injective.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro l _ hl
  by_cases h : c l = 0
  · rw [h, zero_mul]
  rw [hz l (fun v hv => hl (Finset.mem_image.mpr
    ⟨v, Finset.mem_univ _, (D.eq_single (hc l h) hv).symm⟩)), mul_zero]

omit [∀ v, Fintype (L v)] in
theorem single_product (I : ∀ v, L v → ℂ) (v : V) :
    (∏ w, I w (D.single v w)) =
      I v (D.full v) * ∏ w ∈ Finset.univ.erase v, I w (D.base w) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), D.single_self]
  congr 1
  exact Finset.prod_congr rfl fun w hw => by rw [D.single_other (Finset.mem_erase.mp hw).1]

/-- The determinant or stable coefficient stays attached to its local
weighted term, allowing independent local and global measures. -/
def factors (d : (∀ v, L v) → ℂ) (W O : V → ℂ) : PlaceFactors V :=
  ⟨fun v => d (D.single v) * W v, O⟩

omit [∀ v, Fintype (L v)] in
theorem omitted (hc : D.Supported c) {W O : V → ℂ}
    (arch : ∀ v : V, ¬v.val.isRight → W v = 0 ∨ ∃ u, u ≠ v ∧ O u = 0)
    (v : V) (hv : v ∉ distinguished V m) : (D.factors c W O).term v = 0 := by
  by_cases hf : v.val.isRight
  · apply PlaceFactors.term_zero_of_weighted
    exact mul_eq_zero_of_left (D.single_zero hc v hf (mt (mem_distinguished m v).mpr hv)) _
  rcases arch v hf with hw | ⟨u, hne, hu⟩
  · exact PlaceFactors.term_zero_of_weighted _ (mul_eq_zero_of_right _ hw)
  · exact PlaceFactors.term_zero_of_other _ hne hu

private theorem term_apply {ι : Type*} [Fintype ι] [d : DecidableEq ι]
    (t : PlaceFactors ι) (i : ι) :
    t.term i = t.weighted i * ∏ j ∈ Finset.univ.erase i, t.ordinary j := by
  have he : d = Classical.typeDecidableEq ι := Subsingleton.elim ..
  subst d
  rfl

theorem difference (hc : D.Supported c) (I J : ∀ v, L v → ℂ)
    (proper : ∀ v l, l ≠ D.full v → J v l = I v l) :
    expansion c J - expansion c I =
      ∑ v, (D.factors c (fun v => J v (D.full v) - I v (D.full v))
        (fun v => I v (D.base v))).term v := by
  unfold expansion
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [D.extract hc _ (fun l hl => sub_eq_zero.mpr
    (Finset.prod_congr rfl fun v _ => proper v _ (hl v)))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have he : (fun w => J w (D.base w)) = fun w => I w (D.base w) :=
    funext fun w => proper w _ (D.ne w).symm
  rw [D.single_product, D.single_product]
  simp only [term_apply, factors, congrFun he, sub_mul, mul_sub, mul_assoc]

theorem stable (hc : D.Supported c) (S : ∀ v, L v → ℂ) (u : V)
    (proper : ∀ l, l ≠ D.full u → S u l = 0) :
    expansion c S = ∑ v, (D.factors c (fun v => S v (D.full v))
      (fun v => S v (D.base v))).term v := by
  unfold expansion
  rw [D.extract hc _ (fun l hl => Finset.prod_eq_zero (Finset.mem_univ u) (proper _ (hl u)))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [D.single_product, ← mul_assoc, term_apply]
  rfl

end LeviFamily
end Langlands.Stabilization.Geometric
