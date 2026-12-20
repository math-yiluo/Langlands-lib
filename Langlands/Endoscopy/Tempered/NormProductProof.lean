import Langlands.Endoscopy.Tempered.NormProductStatement

/-! # Norm fibres and rational conjugacy classes in direct products -/

namespace Langlands.Endoscopy.Tempered.DirectProduct

open SimultaneousTransfer TraceFormula
open scoped CategoryTheory.MonObj

universe u v w z

variable {I : Type v}

section Groups

variable {A : I → Type*} [∀ i, Group (A i)] (θ : ∀ i, A i →* A i)

/-- Commutativity of the full twisted centralizer can be tested one factor at a time. -/
theorem abelianStabilizer_piTwist (p : ∀ i, A i) :
    AbelianStabilizer (piTwist θ) p ↔ ∀ i, AbelianStabilizer (θ i) (p i) := by
  classical
  constructor
  · intro h i x hx y hy
    have single (a : A i) (ha : a ∈ twistedCentralizer (θ i) (p i)) :
        Pi.mulSingle i a ∈ twistedCentralizer (piTwist θ) p := by
      apply (mem_twistedCentralizer_piTwist θ p _).mpr
      intro j
      by_cases hj : j = i
      · subst j
        rwa [Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne hj]
        exact Subgroup.one_mem _
    simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using
      congrFun (h _ (single x hx) _ (single y hy)) i
  · intro h x hx y hy
    exact funext fun i => h i _ ((mem_twistedCentralizer_piTwist θ p x).mp hx i)
      _ ((mem_twistedCentralizer_piTwist θ p y).mp hy i)

/-- Twisted conjugators in the full product are tuples of twisted conjugators. -/
theorem isTwistedConjugate_piTwist (p q : ∀ i, A i) :
    IsTwistedConjugate ⊤ (piTwist θ) p q ↔ ∀ i, IsTwistedConjugate ⊤ (θ i) (p i) (q i) := by
  constructor
  · rintro ⟨x, -, hx⟩ i
    exact ⟨x i, Subgroup.mem_top _, congrFun hx i⟩
  · intro h
    choose x _ hx using h
    exact ⟨x, Subgroup.mem_top _, funext hx⟩

/-- Tuples of rational representatives form a system for a coordinatewise relation. -/
theorem isClassSystem_piTwist {Y : I → Type*} {R : ∀ i, Y i → Type*}
    (N : ∀ i, Y i → A i → Prop) (r : ∀ i y, R i y → A i)
    (P : (∀ i, Y i) → (∀ i, A i) → Prop)
    (hp : ∀ y p, P y p ↔ ∀ i, N i (y i) (p i))
    (hr : ∀ i, IsClassSystem (θ i) (N i) (r i)) :
    IsClassSystem (R := fun y => ∀ i, R i (y i)) (piTwist θ) P
      (fun y a i => r i (y i) (a i)) := by
  intro y
  constructor
  · intro p
    rw [hp]
    constructor
    · intro h
      choose a ha using fun i => ((hr i (y i)).1 (p i)).mp (h i)
      exact ⟨a, (isTwistedConjugate_piTwist θ _ p).mpr ha⟩
    · rintro ⟨a, ha⟩ i
      exact ((hr i (y i)).1 (p i)).mpr ⟨a i, (isTwistedConjugate_piTwist θ _ p).mp ha i⟩
  · intro a b h
    exact funext fun i => (hr i (y i)).2 _ _ ((isTwistedConjugate_piTwist θ _ _).mp h i)

end Groups

private theorem no_point_iff_isEmpty {A Y : Type*} [Group A] {R : Y → Type*}
    {θ : A →* A} {N : Y → A → Prop} {r : ∀ y, R y → A}
    (hr : IsClassSystem θ N r) (y : Y) : (¬ ∃ p, N y p) ↔ IsEmpty (R y) := by
  constructor
  · intro h
    exact ⟨fun a => h ⟨r y a, ((hr y).1 _).mpr ⟨a, 1, Subgroup.mem_top _, by simp⟩⟩⟩
  · rintro h ⟨p, hp⟩
    obtain ⟨a, -⟩ := ((hr y).1 p).mp hp
    exact h.elim a

variable {F : Type u} [Field F] (D : I → Geometry F)

/-- The two product equations use the same tuple of torus points. -/
theorem productChart_iff (y : ∀ i, (D i).geomH) (p : ∀ i, (D i).geom) :
    productChart D y p ↔ ∀ i, (D i).norm.chart.Related (y i) (p i) := by
  constructor
  · rintro ⟨t, x, z, hx, hz⟩ i
    exact ⟨t i, x i, z i, congrFun hx i, congrFun hz i⟩
  · intro h
    choose t x z hx hz using h
    exact ⟨t, x, z, funext hx, funext hz⟩

theorem productStrong_iff (y : ∀ i, (D i).target) :
    productStrong D y ↔ ∀ i, (D i).Strong (y i) := by
  constructor
  · rintro ⟨p, hp, hc⟩ i
    exact ⟨p i, (productChart_iff D _ p).mp hp i, (abelianStabilizer_piTwist _ p).mp hc i⟩
  · intro h
    choose p hp hc using h
    exact ⟨p, (productChart_iff D _ p).mpr hp, (abelianStabilizer_piTwist _ p).mpr hc⟩

theorem productMatches_iff (y : ∀ i, (D i).target) (δ : ∀ i, (D i).source) :
    productMatches D y δ ↔ ∀ i, (D i).Matches (y i) (δ i) :=
  productChart_iff D (fun i => (D i).projected (y i)) (fun i => (D i).extend (δ i))

theorem productStable_iff (y₀ y : ∀ i, (D i).target) :
    productStable D y₀ y ↔ ∀ i, (D i).Stable (y₀ i) (y i) := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact ⟨x i, congrFun hx i⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext hx⟩

theorem productTwistedStable_iff (δ δ' : ∀ i, (D i).source) :
    productTwistedStable D δ δ' ↔ ∀ i, geometricConjugate (D i).θ (δ i) (δ' i) := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact ⟨x i, congrFun hx i⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext hx⟩

/-- Changing the geometric source conjugator preserves the torus and target witnesses. -/
theorem Geometry.matches_iff_geometricConjugate {d : Geometry F} (hu : d.UniqueClass)
    {y : d.target} {δ : d.source} (hδ : d.Matches y δ) (δ' : d.source) :
    d.Matches y δ' ↔ geometricConjugate d.θ δ δ' := by
  constructor
  · exact fun hδ' => hu _ _ _ hδ hδ'
  · rintro ⟨a, ha⟩
    obtain ⟨t, x, z, hx, hz⟩ := hδ
    refine ⟨t, x * a, z, ?_, hz⟩
    rw [TwistedSpace.conj_mul, hx]
    exact ha

/-- A nonempty matching fibre consists of all rational points in one geometric orbit. -/
theorem productMatches_iff_twistedStable (hu : ∀ i, (D i).UniqueClass)
    (y : ∀ i, (D i).target) (δ : ∀ i, (D i).source) (hδ : productMatches D y δ)
    (δ' : ∀ i, (D i).source) : productMatches D y δ' ↔ productTwistedStable D δ δ' := by
  rw [productMatches_iff, productTwistedStable_iff]
  exact forall_congr' fun i => Geometry.matches_iff_geometricConjugate (hu i)
    ((productMatches_iff D y δ).mp hδ i) (δ' i)

/-- The two product lists represent rational classes. A missing match is detected by
an empty source index type in some coordinate. -/
theorem productLists {R : ∀ i, (D i).index → Type w} {S : ∀ i, (D i).index → Type z}
    (r : ∀ i y, R i y → (D i).source) (s : ∀ i y, S i y → (D i).target)
    (h : ClassLists D r s) : ProductLists D r s := by
  have hr := isClassSystem_piTwist (fun i => (D i).aut.toMonoidHom)
    (fun i (y : (D i).index) => (D i).Matches y.val) r
    (fun y => productMatches D (values D y)) (fun y => productMatches_iff D (values D y)) h.1
  have hs := isClassSystem_piTwist (fun i => MonoidHom.id (D i).target)
    (fun i (y : (D i).index) => (D i).Stable y.val) s
    (fun y => productStable D (values D y)) (fun y => productStable_iff D (values D y)) h.2
  exact ⟨hr, hs, fun y => (no_point_iff_isEmpty hr y).trans isEmpty_pi⟩

/-- Geometric matching, strong regularity and rational classes for a product of charts. -/
theorem normProduct : NormProductStatement.{u,v,w,z} := by
  intro F _ _ I _ D hu
  refine ⟨productChart_iff D, abelianStabilizer_piTwist _, productStrong_iff D,
    productMatches_iff D, productStable_iff D, productTwistedStable_iff D,
    productMatches_iff_twistedStable D hu, ?_⟩
  intro R S _ _ r s
  exact productLists D r s

end Langlands.Endoscopy.Tempered.DirectProduct
