import Langlands.Cohomology.ModuleComplex.NatCochainClassComparison
import Langlands.Cohomology.ModuleComplex.TotalCochainCoordinates

/-! # Comparing degree-two total cohomology by columns -/

noncomputable section

universe u

open CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

namespace Langlands.Cohomology.ModuleComplex

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R]

private abbrev Bicomplex := HomologicalComplex₂ (ModuleCat.{u} R) up up

variable (K L : Bicomplex (R := R))

private abbrev term (p q : ℕ) := (K.X p).X q

private abbrev vertical (p q : ℕ) : term K p q →ₗ[R] term K p (q + 1) :=
  ((K.X p).d q (q + 1)).hom

private abbrev horizontal (p q : ℕ) : term K p q →ₗ[R] term K (p + 1) q :=
  ((K.d p (p + 1)).f q).hom

private lemma vertical_horizontal (p q : ℕ) (x : term K p q) :
    vertical K (p + 1) q (horizontal K p q x) = horizontal K p (q + 1) (vertical K p q x) :=
  ConcreteCategory.congr_hom (HomologicalComplex₂.d_comm K p (p + 1) q (q + 1)) x

private lemma horizontal_horizontal (p q : ℕ) (x : term K p q) :
    horizontal K (p + 1) q (horizontal K p q x) = 0 :=
  ConcreteCategory.congr_hom (HomologicalComplex₂.d_f_comp_d_f K p (p + 1) (p + 2) q) x

private lemma vertical_vertical (p q : ℕ) (x : term K p q) :
    vertical K p (q + 1) (vertical K p q x) = 0 :=
  ConcreteCategory.congr_hom ((K.X p).d_comp_d q (q + 1) (q + 2)) x

variable {K L} (a : K ⟶ L)

private abbrev component (p q : ℕ) : term K p q →ₗ[R] term L p q :=
  ((a.f p).f q).hom

private lemma component_horizontal (p q : ℕ) (x : term K p q) :
    component a (p + 1) q (horizontal K p q x) = horizontal L p q (component a p q x) :=
  (ConcreteCategory.congr_hom (HomologicalComplex₂.comm_f a p (p + 1) q) x).symm

private lemma component_vertical (p q : ℕ) (x : term K p q) :
    component a p (q + 1) (vertical K p q x) = vertical L p q (component a p q x) :=
  (ConcreteCategory.congr_hom ((a.f p).comm q (q + 1)) x).symm

private lemma lift_column_class (p q : ℕ) (hc : QuasiIsoAt (a.f p) (q + 1))
    (y : term L p (q + 1)) (hy : vertical L p (q + 1) y = 0) :
    ∃ x : term K p (q + 1), vertical K p (q + 1) x = 0 ∧
      ∃ w : term L p q, vertical L p q w = component a p (q + 1) x - y :=
  ((natCochain_quasiIsoAt_iff_cycle_tests (a.f p) (q + 1)).mp hc).2 y hy

private lemma reflect_column_boundary (p q : ℕ) (hc : QuasiIsoAt (a.f p) (q + 1))
    (x : term K p (q + 1)) (hx : vertical K p (q + 1) x = 0) (w : term L p q)
    (hw : vertical L p q w = component a p (q + 1) x) :
    ∃ v : term K p q, vertical K p q v = x :=
  ((natCochain_quasiIsoAt_iff_cycle_tests (a.f p) (q + 1)).mp hc).1 x hx ⟨w, hw⟩

private lemma lift_column_cycle_zero (p : ℕ) (hc : QuasiIsoAt (a.f p) 0)
    (y : term L p 0) (hy : vertical L p 0 y = 0) :
    ∃ x : term K p 0, vertical K p 0 x = 0 ∧ component a p 0 x = y := by
  obtain ⟨x, hx, w, hw⟩ := ((natCochain_quasiIsoAt_iff_cycle_tests (a.f p) 0).mp hc).2 y hy
  have hz : (L.X p).d 0 0 = 0 := (L.X p).shape _ _ (by decide)
  change ((L.X p).d 0 0).hom w = _ at hw
  rw [hz, ModuleCat.hom_zero, LinearMap.zero_apply] at hw
  exact ⟨x, hx, sub_eq_zero.mp hw.symm⟩

private lemma reflect_column_zero (p : ℕ) (hc : QuasiIsoAt (a.f p) 0)
    (x : term K p 0) (hx : vertical K p 0 x = 0) (ha : component a p 0 x = 0) : x = 0 := by
  have hzero : ((L.X p).d 0 0).hom 0 = component a p 0 x := by rw [map_zero, ha]
  obtain ⟨w, hw⟩ := ((natCochain_quasiIsoAt_iff_cycle_tests (a.f p) 0).mp hc).1 x hx ⟨0, hzero⟩
  have hz : (K.X p).d 0 0 = 0 := (K.X p).shape _ _ (by decide)
  change ((K.X p).d 0 0).hom w = x at hw
  rw [hz, ModuleCat.hom_zero, LinearMap.zero_apply] at hw
  exact hw.symm

variable (K)

private abbrev oneTerms := term K 0 1 × term K 1 0
private abbrev twoTerms := term K 0 2 × term K 1 1 × term K 2 0
private abbrev threeTerms := term K 0 3 × term K 1 2 × term K 2 1 × term K 3 0

/-- The degree-one total differential in column coordinates. -/
def columnTotalD1 : oneTerms K →ₗ[R] twoTerms K :=
  let x₀ := LinearMap.fst R (term K 0 1) (term K 1 0)
  let x₁ := LinearMap.snd R (term K 0 1) (term K 1 0)
  ((vertical K 0 1).comp x₀).prod
    ((((horizontal K 0 1).comp x₀) - ((vertical K 1 0).comp x₁)).prod
      ((horizontal K 1 0).comp x₁))

/-- The degree-two total differential in column coordinates. -/
def columnTotalD2 : twoTerms K →ₗ[R] threeTerms K :=
  let x₀ := LinearMap.fst R (term K 0 2) (term K 1 1 × term K 2 0)
  let rest := LinearMap.snd R (term K 0 2) (term K 1 1 × term K 2 0)
  let x₁ := (LinearMap.fst R (term K 1 1) (term K 2 0)).comp rest
  let x₂ := (LinearMap.snd R (term K 1 1) (term K 2 0)).comp rest
  ((vertical K 0 2).comp x₀).prod
    ((((horizontal K 0 2).comp x₀) - ((vertical K 1 1).comp x₁)).prod
      ((((horizontal K 1 1).comp x₁) + ((vertical K 2 0).comp x₂)).prod
        ((horizontal K 2 0).comp x₂)))

@[simp]
lemma columnTotalD1_apply (x : oneTerms K) :
    columnTotalD1 K x = (vertical K 0 1 x.1, horizontal K 0 1 x.1 - vertical K 1 0 x.2,
      horizontal K 1 0 x.2) := rfl

@[simp]
lemma columnTotalD2_apply (x : twoTerms K) :
    columnTotalD2 K x = (vertical K 0 2 x.1, horizontal K 0 2 x.1 - vertical K 1 1 x.2.1,
      horizontal K 1 1 x.2.1 + vertical K 2 0 x.2.2, horizontal K 2 0 x.2.2) := rfl

variable {K}

/-- The degree-two map induced by a bicomplex morphism on the column coordinates. -/
def mapColumnTotalTwo : twoTerms K →ₗ[R] twoTerms L :=
  (component a 0 2).prodMap ((component a 1 1).prodMap (component a 2 0))

@[simp]
lemma mapColumnTotalTwo_apply (x : twoTerms K) :
    mapColumnTotalTwo a x = (component a 0 2 x.1, component a 1 1 x.2.1, component a 2 0 x.2.2) := rfl

/-- Lift a two-cycle modulo boundaries by correcting its components in
increasing column order. -/
theorem liftColumnTotalTwoClass
    (hc : ∀ p q, q ≤ 2 → QuasiIsoAt (a.f p) q)
    (y : twoTerms L) (hy : columnTotalD2 L y = 0) :
    ∃ x : twoTerms K, columnTotalD2 K x = 0 ∧
      ∃ w : oneTerms L, mapColumnTotalTwo a x = y + columnTotalD1 L w := by
  obtain ⟨y₀, y₁, y₂⟩ := y
  have hy₀ : vertical L 0 2 y₀ = 0 := congrArg Prod.fst hy
  have hy₁ : horizontal L 0 2 y₀ = vertical L 1 1 y₁ :=
    sub_eq_zero.mp (congrArg (fun z => z.2.1) hy)
  have hy₂ : horizontal L 1 1 y₁ = -vertical L 2 0 y₂ :=
    eq_neg_of_add_eq_zero_left (congrArg (fun z => z.2.2.1) hy)
  have hy₃ : horizontal L 2 0 y₂ = 0 := congrArg (fun z => z.2.2.2) hy
  obtain ⟨x₀, hx₀, w₀, hw₀⟩ := lift_column_class a 0 1 (hc 0 2 (by decide)) y₀ hy₀
  have ha₀ : component a 0 2 x₀ = y₀ + vertical L 0 1 w₀ := by
    rw [hw₀, add_sub_cancel]
  let y₁' := y₁ + horizontal L 0 1 w₀
  have h₀ : component a 1 2 (horizontal K 0 2 x₀) = vertical L 1 1 y₁' := by
    rw [component_horizontal, ha₀, map_add, hy₁]
    simp only [y₁', map_add, vertical_horizontal]
  obtain ⟨b₁, hb₁⟩ := reflect_column_boundary a 1 1 (hc 1 2 (by decide))
    (horizontal K 0 2 x₀) (by rw [vertical_horizontal, hx₀, map_zero]) y₁' h₀.symm
  have hy₁' : vertical L 1 1 (y₁' - component a 1 1 b₁) = 0 := by
    rw [map_sub, ← component_vertical, hb₁, h₀, sub_self]
  obtain ⟨c₁, hc₁, w₁, hw₁⟩ := lift_column_class a 1 0 (hc 1 1 (by decide)) _ hy₁'
  let x₁ := b₁ + c₁
  let y₂' := y₂ - horizontal L 1 0 w₁
  have hx₁ : vertical K 1 1 x₁ = horizontal K 0 2 x₀ := by simp [x₁, hb₁, hc₁]
  have ha₁ : component a 1 1 x₁ = y₁' + vertical L 1 0 w₁ := by
    simp only [x₁, map_add, hw₁]
    abel
  have h₁ : component a 2 1 (-horizontal K 1 1 x₁) = vertical L 2 0 y₂' := by
    rw [map_neg, component_horizontal, ha₁]
    simp only [y₁', y₂', map_add, horizontal_horizontal, add_zero, hy₂, map_sub, vertical_horizontal]
    abel
  obtain ⟨b₂, hb₂⟩ := reflect_column_boundary a 2 0 (hc 2 1 (by decide))
    (-horizontal K 1 1 x₁) (by rw [map_neg, vertical_horizontal, hx₁, horizontal_horizontal, neg_zero])
    y₂' h₁.symm
  have hy₂' : vertical L 2 0 (y₂' - component a 2 0 b₂) = 0 := by
    rw [map_sub, ← component_vertical, hb₂, h₁, sub_self]
  obtain ⟨c₂, hc₂, ha₂'⟩ := lift_column_cycle_zero a 2 (hc 2 0 (by decide)) _ hy₂'
  let x₂ := b₂ + c₂
  have hx₂ : vertical K 2 0 x₂ = -horizontal K 1 1 x₁ := by simp [x₂, hb₂, hc₂]
  have ha₂ : component a 2 0 x₂ = y₂' := by simp only [x₂, map_add, ha₂', add_sub_cancel]
  have hx₃ : horizontal K 2 0 x₂ = 0 := reflect_column_zero a 3 (hc 3 0 (by decide)) _
    (by rw [vertical_horizontal, hx₂, map_neg, horizontal_horizontal, neg_zero])
    (by rw [component_horizontal, ha₂]; simp only [y₂', map_sub, hy₃, horizontal_horizontal, sub_self])
  refine ⟨(x₀, x₁, x₂), ?_, ⟨(w₀, -w₁), ?_⟩⟩
  · simp [hx₀, hx₁, hx₂, hx₃]
  · simp [ha₀, ha₁, ha₂, y₁', y₂', sub_eq_add_neg, add_assoc]

/-- A total two-cycle whose image is a boundary has a total boundary
primitive. The primitive is lifted successively in the two columns
of total degree one. -/
theorem reflectColumnTotalTwoBoundary
    (hc : ∀ p q, q ≤ 2 → QuasiIsoAt (a.f p) q)
    (x : twoTerms K) (hx : columnTotalD2 K x = 0) (w : oneTerms L)
    (hw : columnTotalD1 L w = mapColumnTotalTwo a x) :
    ∃ u : oneTerms K, columnTotalD1 K u = x := by
  obtain ⟨x₀, x₁, x₂⟩ := x
  obtain ⟨w₀, w₁⟩ := w
  have hx₀ : vertical K 0 2 x₀ = 0 := congrArg Prod.fst hx
  have hx₁ : horizontal K 0 2 x₀ = vertical K 1 1 x₁ :=
    sub_eq_zero.mp (congrArg (fun z => z.2.1) hx)
  have hx₂ : vertical K 2 0 x₂ = -horizontal K 1 1 x₁ :=
    eq_neg_of_add_eq_zero_right (congrArg (fun z => z.2.2.1) hx)
  have hw₀ : vertical L 0 1 w₀ = component a 0 2 x₀ := congrArg Prod.fst hw
  have hw₁ : horizontal L 0 1 w₀ - vertical L 1 0 w₁ = component a 1 1 x₁ :=
    congrArg (fun z => z.2.1) hw
  have hw₂ : horizontal L 1 0 w₁ = component a 2 0 x₂ := congrArg (fun z => z.2.2) hw
  obtain ⟨u₀, hu₀⟩ := reflect_column_boundary a 0 1 (hc 0 2 (by decide)) x₀ hx₀ w₀ hw₀
  let y₀ := w₀ - component a 0 1 u₀
  have hy₀ : vertical L 0 1 y₀ = 0 := by
    simp only [y₀, map_sub, ← component_vertical, hu₀, hw₀, sub_self]
  obtain ⟨v₀, hv₀, b₀, hb₀⟩ := lift_column_class a 0 0 (hc 0 1 (by decide)) y₀ hy₀
  let z₀ := u₀ + v₀
  have hz₀ : vertical K 0 1 z₀ = x₀ := by simp [z₀, hu₀, hv₀]
  have ha₀ : component a 0 1 z₀ = w₀ + vertical L 0 0 b₀ := by
    simp only [z₀, y₀, map_add, hb₀]
    abel
  let x₁' := x₁ - horizontal K 0 1 z₀
  have hx₁' : vertical K 1 1 x₁' = 0 := by
    simp only [x₁', map_sub, vertical_horizontal, hz₀, hx₁, sub_self]
  have ha₁ : component a 1 1 x₁' = -vertical L 1 0 (w₁ + horizontal L 0 0 b₀) := by
    simp only [x₁', map_sub, component_horizontal, ha₀, ← hw₁, map_add, vertical_horizontal]
    abel
  obtain ⟨u₁, hu₁⟩ := reflect_column_boundary a 1 0 (hc 1 1 (by decide))
    (-x₁') (by rw [map_neg, hx₁', neg_zero]) (w₁ + horizontal L 0 0 b₀)
    (by rw [map_neg, ha₁, neg_neg])
  let y₁ := w₁ + horizontal L 0 0 b₀ - component a 1 0 u₁
  have hy₁ : vertical L 1 0 y₁ = 0 := by
    simp only [y₁, map_sub, ← component_vertical, hu₁, map_neg, ha₁, neg_neg, sub_self]
  obtain ⟨v₁, hv₁, ha₁'⟩ := lift_column_cycle_zero a 1 (hc 1 0 (by decide)) y₁ hy₁
  let z₁ := u₁ + v₁
  have hz₁ : vertical K 1 0 z₁ = -x₁' := by simp [z₁, hu₁, hv₁]
  have ha₂ : component a 1 0 z₁ = w₁ + horizontal L 0 0 b₀ := by
    simp only [z₁, map_add, ha₁', y₁, add_sub_cancel]
  let x₂' := x₂ - horizontal K 1 0 z₁
  have hx₂' : vertical K 2 0 x₂' = 0 := by
    simp only [x₂', map_sub, vertical_horizontal, hz₁, map_neg, hx₂, x₁', horizontal_horizontal,
      sub_zero, sub_self]
  have ha₂' : component a 2 0 x₂' = 0 := by
    simp only [x₂', map_sub, component_horizontal, ha₂, ← hw₂, map_add, horizontal_horizontal,
      add_zero, sub_self]
  have hfin : x₂' = 0 := reflect_column_zero a 2 (hc 2 0 (by decide)) _ hx₂' ha₂'
  refine ⟨(z₀, z₁), Prod.ext hz₀ (Prod.ext ?_ (sub_eq_zero.mp hfin).symm)⟩
  change horizontal K 0 1 z₀ - vertical K 1 0 z₁ = x₁
  rw [hz₁, sub_neg_eq_add]
  exact add_sub_cancel _ _

section Coordinates

variable (K)

private abbrev columnFamily (n : ℕ) (pq : TotalCochainIndex n) : Type u :=
  term K pq.1.1 pq.1.2

private abbrev idx {n : ℕ} (p q : ℕ) (h : p + q = n) : TotalCochainIndex n := ⟨(p, q), h⟩

private abbrev atDegree {n : ℕ} (pq : TotalCochainIndex n) :
    (∀ i : TotalCochainIndex n, columnFamily K n i) →ₗ[R] columnFamily K n pq :=
  LinearMap.proj pq

private def familyOneEquiv :
    (∀ pq : TotalCochainIndex 1, columnFamily K 1 pq) ≃ₗ[R] oneTerms K := by
  let π₀ := atDegree K (idx 0 1 rfl : TotalCochainIndex 1)
  let π₁ := atDegree K (idx 1 0 rfl : TotalCochainIndex 1)
  refine LinearEquiv.ofBijective (π₀.prod π₁) ⟨?_, ?_⟩
  · intro x y h
    funext pq
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    change p + q = 1 at hpq
    rcases (show (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro z
    refine ⟨Pi.single (M := columnFamily K 1) (idx 0 1 rfl) z.1 +
      Pi.single (M := columnFamily K 1) (idx 1 0 rfl) z.2, ?_⟩
    apply Prod.ext
    · change (Pi.single (M := columnFamily K 1) (idx 0 1 rfl) z.1) (idx 0 1 rfl) +
        (Pi.single (M := columnFamily K 1) (idx 1 0 rfl) z.2) (idx 0 1 rfl) = z.1
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (idx 0 1 rfl : TotalCochainIndex 1)
        ≠ idx 1 0 rfl), add_zero]
    · change (Pi.single (M := columnFamily K 1) (idx 0 1 rfl) z.1) (idx 1 0 rfl) +
        (Pi.single (M := columnFamily K 1) (idx 1 0 rfl) z.2) (idx 1 0 rfl) = z.2
      simp only [Pi.single_eq_of_ne (by decide : (idx 1 0 rfl : TotalCochainIndex 1) ≠ idx 0 1 rfl),
        Pi.single_eq_same, zero_add]

private def familyTwoEquiv :
    (∀ pq : TotalCochainIndex 2, columnFamily K 2 pq) ≃ₗ[R] twoTerms K := by
  let π₀ := atDegree K (idx 0 2 rfl : TotalCochainIndex 2)
  let π₁ := atDegree K (idx 1 1 rfl : TotalCochainIndex 2)
  let π₂ := atDegree K (idx 2 0 rfl : TotalCochainIndex 2)
  refine LinearEquiv.ofBijective (π₀.prod (π₁.prod π₂)) ⟨?_, ?_⟩
  · intro x y h
    funext pq
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    change p + q = 2 at hpq
    rcases (show (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg Prod.fst h
    · exact congrArg (fun z => z.2.1) h
    · exact congrArg (fun z => z.2.2) h
  · intro z
    let w := Pi.single (M := columnFamily K 2) (idx 0 2 rfl) z.1 +
      Pi.single (M := columnFamily K 2) (idx 1 1 rfl) z.2.1 +
      Pi.single (M := columnFamily K 2) (idx 2 0 rfl) z.2.2
    refine ⟨w, ?_⟩
    change (w (idx 0 2 rfl), w (idx 1 1 rfl), w (idx 2 0 rfl)) = z
    have h01 : (idx 0 2 rfl : TotalCochainIndex 2) ≠ idx 1 1 rfl := by decide
    have h02 : (idx 0 2 rfl : TotalCochainIndex 2) ≠ idx 2 0 rfl := by decide
    have h12 : (idx 1 1 rfl : TotalCochainIndex 2) ≠ idx 2 0 rfl := by decide
    simp [w, Pi.single_eq_of_ne, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]

private def familyThreeEquiv :
    (∀ pq : TotalCochainIndex 3, columnFamily K 3 pq) ≃ₗ[R] threeTerms K := by
  let π₀ := atDegree K (idx 0 3 rfl : TotalCochainIndex 3)
  let π₁ := atDegree K (idx 1 2 rfl : TotalCochainIndex 3)
  let π₂ := atDegree K (idx 2 1 rfl : TotalCochainIndex 3)
  let π₃ := atDegree K (idx 3 0 rfl : TotalCochainIndex 3)
  refine LinearEquiv.ofBijective (π₀.prod (π₁.prod (π₂.prod π₃))) ⟨?_, ?_⟩
  · intro x y h
    funext pq
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    change p + q = 3 at hpq
    rcases (show (p = 0 ∧ q = 3) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨ (p = 3 ∧ q = 0) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg Prod.fst h
    · exact congrArg (fun z => z.2.1) h
    · exact congrArg (fun z => z.2.2.1) h
    · exact congrArg (fun z => z.2.2.2) h
  · intro z
    let w := Pi.single (M := columnFamily K 3) (idx 0 3 rfl) z.1 +
      Pi.single (M := columnFamily K 3) (idx 1 2 rfl) z.2.1 +
      Pi.single (M := columnFamily K 3) (idx 2 1 rfl) z.2.2.1 +
      Pi.single (M := columnFamily K 3) (idx 3 0 rfl) z.2.2.2
    refine ⟨w, ?_⟩
    change (w (idx 0 3 rfl), w (idx 1 2 rfl), w (idx 2 1 rfl), w (idx 3 0 rfl)) = z
    have h01 : (idx 0 3 rfl : TotalCochainIndex 3) ≠ idx 1 2 rfl := by decide
    have h02 : (idx 0 3 rfl : TotalCochainIndex 3) ≠ idx 2 1 rfl := by decide
    have h03 : (idx 0 3 rfl : TotalCochainIndex 3) ≠ idx 3 0 rfl := by decide
    have h12 : (idx 1 2 rfl : TotalCochainIndex 3) ≠ idx 2 1 rfl := by decide
    have h13 : (idx 1 2 rfl : TotalCochainIndex 3) ≠ idx 3 0 rfl := by decide
    have h23 : (idx 2 1 rfl : TotalCochainIndex 3) ≠ idx 3 0 rfl := by decide
    simp [w, Pi.single_eq_of_ne, h01, h02, h03, h12, h13, h23,
      Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]

/-- The degree-one term of the total complex, in the column coordinates. -/
def columnTotalOneEquiv : (K.total up).X 1 ≃ₗ[R] oneTerms K :=
  (totalCochainCoordinates K 1).trans (familyOneEquiv K)

/-- The degree-two term of the total complex, in the column coordinates. -/
def columnTotalTwoEquiv : (K.total up).X 2 ≃ₗ[R] twoTerms K :=
  (totalCochainCoordinates K 2).trans (familyTwoEquiv K)

/-- The degree-three term of the total complex, in the column coordinates. -/
def columnTotalThreeEquiv : (K.total up).X 3 ≃ₗ[R] threeTerms K :=
  (totalCochainCoordinates K 3).trans (familyThreeEquiv K)

private lemma totalD_apply_ι (n p q : ℕ) (h : p + q = n) (x : (K.X p).X q) :
    (K.total up).d n (n + 1) (K.ιTotal up p q n h x) =
      K.ιTotal up (p + 1) q (n + 1) (by change p + 1 + q = n + 1; omega) ((K.d p (p + 1)).f q x) +
      (-1 : ℤ) ^ p •
        K.ιTotal up p (q + 1) (n + 1) (by change p + (q + 1) = n + 1; omega) ((K.X p).d q (q + 1) x) :=
  ConcreteCategory.congr_hom (ιTotal_d_cochain K n (idx p q h)) x

private lemma coordinates_apply_ι (n p q : ℕ) (h : p + q = n) (x : (K.X p).X q) :
    totalCochainCoordinates K n (K.ιTotal up p q n h x) =
      Pi.single (M := columnFamily K n) (idx p q h) x :=
  totalCochainCoordinates_ι K n (idx p q h) x

private lemma familyOneEquiv_single (b : TotalCochainIndex 1) (x : columnFamily K 1 b) :
    familyOneEquiv K (Pi.single (M := columnFamily K 1) b x) =
      ((Pi.single (M := columnFamily K 1) b x) (idx 0 1 rfl),
        (Pi.single (M := columnFamily K 1) b x) (idx 1 0 rfl)) := rfl

private lemma familyTwoEquiv_single (b : TotalCochainIndex 2) (x : columnFamily K 2 b) :
    familyTwoEquiv K (Pi.single (M := columnFamily K 2) b x) =
      ((Pi.single (M := columnFamily K 2) b x) (idx 0 2 rfl),
        (Pi.single (M := columnFamily K 2) b x) (idx 1 1 rfl),
        (Pi.single (M := columnFamily K 2) b x) (idx 2 0 rfl)) := rfl

private lemma familyThreeEquiv_single (b : TotalCochainIndex 3) (x : columnFamily K 3 b) :
    familyThreeEquiv K (Pi.single (M := columnFamily K 3) b x) =
      ((Pi.single (M := columnFamily K 3) b x) (idx 0 3 rfl),
        (Pi.single (M := columnFamily K 3) b x) (idx 1 2 rfl),
        (Pi.single (M := columnFamily K 3) b x) (idx 2 1 rfl),
        (Pi.single (M := columnFamily K 3) b x) (idx 3 0 rfl)) := rfl

private lemma single_idx_eq_zero {n p q p' q' : ℕ} (h : p + q = n) (h' : p' + q' = n)
    (x : columnFamily K n (idx p q h)) (hne : p' ≠ p) :
    Pi.single (M := columnFamily K n) (idx p q h) x (idx p' q' h') = 0 :=
  Pi.single_eq_of_ne (fun e : idx p' q' h' = idx p q h =>
    hne (congrArg (fun b : TotalCochainIndex n => b.1.1) e)) x

private lemma columnTotalD1_comm :
    (columnTotalOneEquiv K).toModuleIso.hom ≫ ModuleCat.ofHom (columnTotalD1 K) =
      (K.total up).d 1 2 ≫ (columnTotalTwoEquiv K).toModuleIso.hom := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = 1 at hpq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change columnTotalD1 K (columnTotalOneEquiv K (K.ιTotal up p q 1 hpq x)) =
    columnTotalTwoEquiv K ((K.total up).d 1 2 (K.ιTotal up p q 1 hpq x))
  rcases (show (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp [totalD_apply_ι, columnTotalOneEquiv, columnTotalTwoEquiv, coordinates_apply_ι]
    erw [familyOneEquiv_single, familyTwoEquiv_single, familyTwoEquiv_single]
    simp (disch := decide) [single_idx_eq_zero]

private lemma columnTotalD2_comm :
    (columnTotalTwoEquiv K).toModuleIso.hom ≫ ModuleCat.ofHom (columnTotalD2 K) =
      (K.total up).d 2 3 ≫ (columnTotalThreeEquiv K).toModuleIso.hom := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = 2 at hpq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change columnTotalD2 K (columnTotalTwoEquiv K (K.ιTotal up p q 2 hpq x)) =
    columnTotalThreeEquiv K ((K.total up).d 2 3 (K.ιTotal up p q 2 hpq x))
  rcases (show (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp [totalD_apply_ι, columnTotalTwoEquiv, columnTotalThreeEquiv, coordinates_apply_ι]
    erw [familyTwoEquiv_single, familyThreeEquiv_single, familyThreeEquiv_single]
    simp (disch := decide) [single_idx_eq_zero]

private lemma columnTotalTwo_map_comm :
    (columnTotalTwoEquiv K).toModuleIso.hom ≫ ModuleCat.ofHom (mapColumnTotalTwo a) =
      (HomologicalComplex₂.total.map a up).f 2 ≫ (columnTotalTwoEquiv L).toModuleIso.hom := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = 2 at hpq
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change mapColumnTotalTwo a (columnTotalTwoEquiv K (K.ιTotal up p q 2 hpq x)) =
    columnTotalTwoEquiv L (L.ιTotal up p q 2 hpq (component a p q x))
  rcases (show (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp [columnTotalTwoEquiv, coordinates_apply_ι]
    erw [familyTwoEquiv_single, familyTwoEquiv_single]
    simp (disch := decide) [single_idx_eq_zero]

end Coordinates

/-- An isomorphism in column cohomology through degree two induces an
isomorphism in total degree two. -/
theorem quasiIsoAt_two_totalMap_of_columns
    (hc : ∀ p q, q ≤ 2 → QuasiIsoAt (a.f p) q) :
    QuasiIsoAt (HomologicalComplex₂.total.map a up) 2 := by
  let A := HomologicalComplex₂.total.map a up
  let e₁ := columnTotalOneEquiv K
  let e₂ := columnTotalTwoEquiv K
  let e₃ := columnTotalThreeEquiv K
  let f₁ := columnTotalOneEquiv L
  let f₂ := columnTotalTwoEquiv L
  let f₃ := columnTotalThreeEquiv L
  have d₁K (x : (K.total up).X 1) :
      columnTotalD1 K (e₁ x) = e₂ ((K.total up).d 1 2 x) :=
    ConcreteCategory.congr_hom (columnTotalD1_comm K) x
  have d₂K (x : (K.total up).X 2) :
      columnTotalD2 K (e₂ x) = e₃ ((K.total up).d 2 3 x) :=
    ConcreteCategory.congr_hom (columnTotalD2_comm K) x
  have d₁L (x : (L.total up).X 1) :
      columnTotalD1 L (f₁ x) = f₂ ((L.total up).d 1 2 x) :=
    ConcreteCategory.congr_hom (columnTotalD1_comm L) x
  have d₂L (x : (L.total up).X 2) :
      columnTotalD2 L (f₂ x) = f₃ ((L.total up).d 2 3 x) :=
    ConcreteCategory.congr_hom (columnTotalD2_comm L) x
  have eA (x : (K.total up).X 2) :
      mapColumnTotalTwo a (e₂ x) = f₂ (A.f 2 x) :=
    ConcreteCategory.congr_hom (columnTotalTwo_map_comm K a) x
  apply (natCochain_quasiIsoAt_iff_cycle_tests A 2).mpr
  constructor
  · rintro x hx ⟨w, hw⟩
    have hx' : columnTotalD2 K (e₂ x) = 0 := by rw [d₂K, hx, map_zero]
    have hw' : columnTotalD1 L (f₁ w) = mapColumnTotalTwo a (e₂ x) := by
      rw [d₁L, eA]
      exact congrArg f₂ hw
    obtain ⟨u, hu⟩ := reflectColumnTotalTwoBoundary a hc _ hx' _ hw'
    refine ⟨e₁.symm u, e₂.injective ?_⟩
    change e₂ ((K.total up).d 1 2 (e₁.symm u)) = e₂ x
    rw [← d₁K, LinearEquiv.apply_symm_apply, hu]
  · intro y hy
    have hy' : columnTotalD2 L (f₂ y) = 0 := by rw [d₂L, hy, map_zero]
    obtain ⟨x, hx, w, hw⟩ := liftColumnTotalTwoClass a hc _ hy'
    let z := e₂.symm x
    have hz : e₂ z = x := e₂.apply_symm_apply _
    refine ⟨z, e₃.injective ?_, ⟨f₁.symm w, f₂.injective ?_⟩⟩
    · rw [← d₂K, hz, hx, map_zero]
    · change f₂ ((L.total up).d 1 2 (f₁.symm w)) = f₂ (A.f 2 z - y)
      rw [← d₁L, LinearEquiv.apply_symm_apply, map_sub, ← eA, hz, hw, add_sub_cancel_left]

end Langlands.Cohomology.ModuleComplex
