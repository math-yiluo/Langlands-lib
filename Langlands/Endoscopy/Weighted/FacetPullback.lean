import Langlands.Endoscopy.Weighted.FacetFixed
import Langlands.Endoscopy.Weighted.FacetReduction

/-! # Projection of fixed grades and nearby weight fibres -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

theorem OnGrid.mono {e n : ℕ} {a : ℚ} (h : OnGrid e a) (hen : e ∣ n) : OnGrid n a := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨b, rfl⟩ := hen
  exact ⟨m * b, by rw [Nat.cast_mul, ← mul_assoc, hm, Int.cast_mul, Int.cast_natCast]⟩

theorem Transport.Grid.mono {e n : ℕ} {t : Transport R k} (h : t.Grid e) (hen : e ∣ n) :
    t.Grid n := ⟨fun τ a => (h.1 τ a).mono hen, h.2⟩

/-- On the larger lattice the strict bound at a decreased cut recovers
the old bound. Zero coefficients are allowed at every cut. -/
theorem CutClosure.val_iff {e : ℕ} {a b : ℚ} (h : CutClosure e a b) {z : WithTop ℚ}
    (hz : ∀ q : ℚ, z = q → OnGrid e q) :
    (a : WithTop ℚ) ≤ z ↔ (b : WithTop ℚ) ≤ z ∧ (b < a → (b : WithTop ℚ) < z) := by
  induction z using WithTop.recTopCoe with
  | top => simp
  | coe q =>
    simp only [WithTop.coe_le_coe, WithTop.coe_lt_coe]
    constructor
    · exact fun ha => ⟨(h q (hz q rfl)).2 ha, fun hba => hba.trans_le ha⟩
    · rintro ⟨hb, hlt⟩
      by_contra! ha
      exact (hlt (hb.trans_lt ha)).not_ge ((h q (hz q rfl)).1 ha.le)

theorem CutClosure.strict_of_ne {e : ℕ} {a b : ℚ} (h : CutClosure e a b) (hne : b ≠ a)
    {z : WithTop ℚ} (hz : ∀ q : ℚ, z = q → OnGrid e q) (ha : (a : WithTop ℚ) ≤ z) :
    (a : WithTop ℚ) < z := by
  apply ha.lt_of_ne
  intro he
  obtain ⟨h₁, h₂⟩ := h a (hz a he.symm)
  exact hne (le_antisymm (h₂ le_rfl) (h₁ le_rfl))

namespace Transport

variable (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ) (w : ToralPoint D ℚ) (s : ℚ)

/-- On the grade at the closure point `(w,s)`, require vanishing at
every cut which decreased on passing from `(v,d)` to `(w,s)`. -/
def allowed : Set (t.grade w s) :=
  {z | (s < d → z.val.1 = 0) ∧
    ∀ a : R, rootDepth w s a < rootDepth v d a → z.val.2 a = 0}

/-- Projection from a closure point to the starting grade by retaining
exactly the coordinates at unchanged cuts. -/
def project (hv : t.Position v) (hw : t.Position w) (z : t.grade w s) : t.grade v d :=
  ⟨(if s = d then z.val.1 else 0,
      fun a => if rootDepth w s a = rootDepth v d a then z.val.2 a else 0), by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := z.property
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      split
      · next he => exact h₀ (he.symm ▸ h)
      · rfl
    · intro a h
      change (if rootDepth w s a = rootDepth v d a then z.val.2 a else 0) = 0
      split
      · next he => exact h₁ a (he.symm ▸ h)
      · rfl
    · intro τ χ
      by_cases he : s = d
      · simpa [he] using h₂ τ χ
      · simp [he]
    · intro τ a
      simp only [hw.rootDepth_index s τ a, hv.rootDepth_index d τ a, add_left_inj]
      by_cases he : rootDepth w s a = rootDepth v d a
      · rw [ite_eq_left he, ite_eq_left he, ← he]
        exact h₃ τ a
      · simp [he]⟩

/-- A residue vector supported at cocharacter weight two. -/
def weightTwo (μ : D.X →ₗ[ℤ] ℤ) (X : t.grade v d) : Prop :=
  X.val.1 = 0 ∧ ∀ a : R, μ (D.datum.root a) ≠ 2 → X.val.2 a = 0

/-- Residue vectors supported at cocharacter weights strictly above two. -/
def higher (μ : D.X →ₗ[ℤ] ℤ) : Set (t.grade v d) :=
  {z | z.val.1 = 0 ∧ ∀ a : R, μ (D.datum.root a) ≤ 2 → z.val.2 a = 0}

theorem zero_mem_higher (μ : D.X →ₗ[ℤ] ℤ) : 0 ∈ t.higher v d μ :=
  ⟨rfl, fun _ _ => rfl⟩

variable {t v d w s}

theorem project_eq_iff (hv : t.Position v) (hw : t.Position w)
    (z X : t.grade w s) :
    t.project v d w s hv hw z = t.project v d w s hv hw X ↔
      (s = d → z.val.1 = X.val.1) ∧
      ∀ a : R, rootDepth w s a = rootDepth v d a → z.val.2 a = X.val.2 a := by
  rw [Subtype.ext_iff, Prod.ext_iff, funext_iff]
  simp only [project]
  apply and_congr
  · by_cases he : s = d <;> simp [he]
  · exact forall_congr' fun a => by
      by_cases he : rootDepth w s a = rootDepth v d a <;> simp [he]

theorem mem_weight_coset_iff {μ : D.X →ₗ[ℤ] ℤ} {X : t.grade v d}
    (hX : t.weightTwo v d μ X) (z : t.grade v d) :
    z ∈ (fun u => X + u) '' t.higher v d μ ↔
      z.val.1 = 0 ∧ (∀ a : R, μ (D.datum.root a) < 2 → z.val.2 a = 0) ∧
        ∀ a : R, μ (D.datum.root a) = 2 → z.val.2 a = X.val.2 a := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    change (X.val.1 + u.val.1 = 0 ∧
      (∀ a : R, μ (D.datum.root a) < 2 → X.val.2 a + u.val.2 a = 0) ∧
      ∀ a : R, μ (D.datum.root a) = 2 → X.val.2 a + u.val.2 a = X.val.2 a)
    exact ⟨by rw [hX.1, hu.1, add_zero],
      fun a ha => by rw [hX.2 a ha.ne, hu.2 a ha.le, add_zero],
      fun a ha => by rw [hu.2 a ha.le, add_zero]⟩
  · rintro ⟨h, hlt, he⟩
    refine ⟨z - X, ⟨?_, ?_⟩, add_sub_cancel _ _⟩
    · exact sub_eq_zero.mpr (h.trans hX.1.symm)
    · intro a ha
      change z.val.2 a - X.val.2 a = 0
      apply sub_eq_zero.mpr
      rcases ha.eq_or_lt with heq | hlt'
      · exact he a heq
      · rw [hlt a hlt', hX.2 a hlt'.ne]

/-- In a positive step the unchanged coordinates have weight two. The
allowed part of their fibre is a translate of the higher weights. -/
theorem step_fibre {μ : D.X →ₗ[ℤ] ℤ} {δ : ℚ} (hδ : 0 < δ) (hv : t.Position v)
    (hw : t.Position (step v μ δ)) {X : t.grade v d} (hX : t.weightTwo v d μ X)
    (z : t.grade v d) :
    z ∈ (fun u => X + u) '' t.higher v d μ ↔
      z ∈ t.allowed (step v μ δ) (d + 2 * δ) v d ∧
      t.project (step v μ δ) (d + 2 * δ) v d hw hv z =
        t.project (step v μ δ) (d + 2 * δ) v d hw hv X := by
  have hdepth : d < d + 2 * δ := by linarith
  have hlt (a : R) : rootDepth v d a < rootDepth (step v μ δ) (d + 2 * δ) a ↔
      μ (D.datum.root a) < 2 := by
    rw [rootDepth_step, lt_add_iff_pos_right, mul_pos_iff_of_pos_left hδ, sub_pos]
    norm_cast
  have heq (a : R) : rootDepth v d a = rootDepth (step v μ δ) (d + 2 * δ) a ↔
      μ (D.datum.root a) = 2 := by
    rw [rootDepth_step, left_eq_add, mul_eq_zero, or_iff_right hδ.ne',
      sub_eq_zero, eq_comm]
    norm_cast
  rw [mem_weight_coset_iff hX, project_eq_iff]
  simp only [allowed, Set.mem_ofPred_eq, hlt, heq, hdepth, hdepth.ne, false_implies,
    true_implies, true_and, and_assoc]

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P}

namespace Chart.Coordinates

/-- The finite valuations attained by rational vectors belong to a
single grid, common to all character and root coordinates. -/
def Gridded (f : C.Coordinates) (e : ℕ) : Prop :=
  (∀ X χ (s : ℚ), P.graded.val ((f.coords X).1 χ) = s → OnGrid e s) ∧
  ∀ X a (s : ℚ), P.graded.val ((f.coords X).2 a) = s → OnGrid e s

theorem Gridded.mono {f : C.Coordinates} {e n : ℕ} (h : f.Gridded e) (hen : e ∣ n) :
    f.Gridded n :=
  ⟨fun X χ s hs => (h.1 X χ s hs).mono hen, fun X a s hs => (h.2 X a s hs).mono hen⟩

/-- Combine separate splitting denominators, keeping a single grid for
the shifts and both Lie algebras. -/
theorem common_grid {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
    {P' : TameGrading B'} {C' : Chart R P'} (t : Transport R k)
    (f : C.Coordinates) (g : C'.Coordinates)
    (hH : ∃ H : Subgroup (D.X ≃ₗ[ℤ] D.X), (H : Set _) = Set.range t.weight ∧ Finite H)
    (hf : ∃ e : ℕ, 0 < e ∧ ¬ ringChar k ∣ e ∧ (∀ τ a, OnGrid e (t.shift τ a)) ∧ f.Gridded e)
    (hg : ∃ e : ℕ, 0 < e ∧ ¬ ringChar k ∣ e ∧ (∀ τ a, OnGrid e (t.shift τ a)) ∧ g.Gridded e) :
    ∃ e : ℕ, 0 < e ∧ ¬ ringChar k ∣ e ∧ t.Grid e ∧ f.Gridded e ∧ g.Gridded e := by
  obtain ⟨a, ha, hpa, ht, hfa⟩ := hf
  obtain ⟨b, hb, hpb, -, hgb⟩ := hg
  have hdiv := dvd_mul_right a b
  exact ⟨a * b, Nat.mul_pos ha hb, fun h => ((CharP.prime_ringChar k).dvd_mul.mp h).elim hpa hpb,
    (show t.Grid a from ⟨ht, hH⟩).mono hdiv, hfa.mono hdiv, hgb.mono (dvd_mul_left b a)⟩

/-- The reduction at a closure point detects the old lattice and
projects onto the old reduction there. -/
def ClosureAt (f : C.Coordinates) (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ)
    (w : ToralPoint D ℚ) (s : ℚ) (hv : t.Position v) (hw : t.Position w)
    (hd : (f.leading v d).range ≤ t.grade v d) (hs : (f.leading w s).range ≤ t.grade w s) : Prop :=
  ∃ h : f.lattice v d ≤ f.lattice w s,
    (∀ y : f.lattice w s, f.reduce w s t hs y ∈ t.allowed v d w s ↔ y.val ∈ f.lattice v d) ∧
    ∀ x : f.lattice v d, t.project v d w s hv hw (f.reduce w s t hs ⟨x.val, h x.property⟩) =
      f.reduce v d t hd x

/-- The coset of the higher weights inflates to one reduction fibre at
the nearby point. The singleton is specified by the same projection. -/
def MoveAt (f : C.Coordinates) (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ)
    (w : ToralPoint D ℚ) (s : ℚ) (hv : t.Position v) (hw : t.Position w)
    (hd : (f.leading v d).range ≤ t.grade v d) (hs : (f.leading w s).range ≤ t.grade w s)
    (μ : D.X →ₗ[ℤ] ℤ) (X : t.grade v d) : Prop :=
  f.lattice w s ≤ f.lattice v d ∧ ∀ x : f.lattice v d,
    f.reduce v d t hd x ∈ (fun u => X + u) '' t.higher v d μ ↔
      ∃ h : x.val ∈ f.lattice w s,
        f.reduce w s t hs ⟨x.val, h⟩ = t.project w s v d hw hv X

section Tests
open scoped Classical

variable {f : C.Coordinates} {t : Transport R k} {v w : ToralPoint D ℚ} {d s : ℚ}
  {hv : t.Position v} {hw : t.Position w}
  {hd : (f.leading v d).range ≤ t.grade v d} {hs : (f.leading w s).range ≤ t.grade w s}

/-- Extension by zero of an arbitrary grade test agrees with extension
of its projected test at the closure point, even at an open endpoint. -/
theorem ClosureAt.test_eq (h : f.ClosureAt t v d w s hv hw hd hs) (φ : t.grade v d → ℂ) :
    (fun x => if hx : x ∈ f.lattice v d then φ (f.reduce v d t hd ⟨x, hx⟩) else 0) =
    (fun x => if hx : x ∈ f.lattice w s then
      (t.allowed v d w s).indicator (φ ∘ t.project v d w s hv hw)
        (f.reduce w s t hs ⟨x, hx⟩) else 0) := by
  obtain ⟨hle, hmem, hproj⟩ := h
  funext x
  by_cases hx : x ∈ f.lattice w s
  · rw [dite_eq_left hx]
    by_cases hy : x ∈ f.lattice v d
    · rw [dite_eq_left hy, Set.indicator_of_mem ((hmem ⟨x, hx⟩).mpr hy)]
      exact congrArg φ (hproj ⟨x, hy⟩).symm
    · rw [dite_eq_right hy, Set.indicator_of_notMem (mt (hmem ⟨x, hx⟩).mp hy)]
  · rw [dite_eq_right hx, dite_eq_right (mt (@hle x) hx)]

/-- The inflated higher-weight coset and the inflated nearby singleton
have the same characteristic function on the rational Lie algebra. -/
theorem MoveAt.test_eq {μ : D.X →ₗ[ℤ] ℤ} {X : t.grade v d}
    (h : f.MoveAt t v d w s hv hw hd hs μ X) :
    (fun x => if hx : x ∈ f.lattice v d then
      ((fun u => X + u) '' t.higher v d μ).indicator (fun _ => (1 : ℂ))
        (f.reduce v d t hd ⟨x, hx⟩) else 0) =
    (fun x => if hx : x ∈ f.lattice w s then
      ({t.project w s v d hw hv X} : Set _).indicator (fun _ => (1 : ℂ))
        (f.reduce w s t hs ⟨x, hx⟩) else 0) := by
  obtain ⟨hle, hfibre⟩ := h
  funext x
  by_cases hx : x ∈ f.lattice v d
  · rw [dite_eq_left hx]
    by_cases hy : x ∈ f.lattice w s
    · rw [dite_eq_left hy, Set.indicator_apply, Set.indicator_apply, hfibre ⟨x, hx⟩]
      simp [hy]
    · rw [dite_eq_right hy, Set.indicator_of_notMem (mt (hfibre ⟨x, hx⟩).mp
        (fun ⟨hy', _⟩ => hy hy'))]
  · rw [dite_eq_right hx, dite_eq_right (mt (@hle x) hx)]

end Tests

end Chart.Coordinates

/-- Both comparisons for arbitrary field coordinates on a common valuation
grid. The sets and projections depend only on the common transport. -/
def PullbackStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} (f : C.Coordinates) (e : ℕ), f.Gridded e →
    ∀ (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ) (w : ToralPoint D ℚ) (s : ℚ)
      (hv : t.Position v) (hw : t.Position w) (hd : (f.leading v d).range ≤ t.grade v d)
      (hs : (f.leading w s).range ≤ t.grade w s),
      CellClosure (cuts R) e (v,d) (w,s) →
        f.ClosureAt t v d w s hv hw hd hs ∧
        ∀ (μ : D.X →ₗ[ℤ] ℤ) (δ : ℚ), 0 < δ → v = step w μ δ → d = s + 2 * δ →
          ∀ X : t.grade w s, t.weightTwo w s μ X → f.MoveAt t w s v d hw hv hs hd μ X

end Langlands.Endoscopy.Weighted.Facet
