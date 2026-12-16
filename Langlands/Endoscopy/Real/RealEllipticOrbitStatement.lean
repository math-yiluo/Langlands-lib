import Langlands.Endoscopy.Real.RealEllipticRegularStatement

/-! # Unmarked conjugacy in signed elliptic charts -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes

/-- Send pair `i` to pair `w.1 i`, interchanging the two axes there if `w.2 i`. -/
abbrev SignedOrder (m : ℕ) := Equiv.Perm (Fin m) × (Fin m → Bool)

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m}

namespace SignedOrder

/-- The target of a first axis. -/
def axis (i : Fin m) (flip : Bool) : Index m :=
  if flip then .inr (some i) else .inl (some i)

/-- The scalar on an axis with a specified orientation. -/
def oriented (z : ℂˣ) (flip : Bool) : ℂˣ := if flip then z⁻¹ else z

theorem axis_value (a : Points m) (i : Fin m) (b : Bool) :
    eigenvalues a (axis i b) = (oriented (a (some i)) b).val := by
  cases b <;> rfl

theorem reverse_value (a : Points m) (i : Fin m) (b : Bool) :
    eigenvalues a (axis i (!b)) = ((oriented (a (some i)) b)⁻¹).val := by
  cases b <;> simp [axis_value, oriented]

/-- The exchanged pair places no condition on the last scalar. -/
def Matches (w : SignedOrder m) (a b : Points m) : Prop :=
  ∀ i, a (some i) = oriented (b (some (w.1 i))) (w.2 i)

/-- Transport signs along the permutation, leaving the last plane in place. -/
def pullSigns (w : SignedOrder m) (t : PairSigns m) : PairSigns m :=
  fun i => t (i.map w.1)

theorem Matches.unique {a b : Points m} {v w : SignedOrder m}
    (hv : Matches v a b) (hw : Matches w a b) (hb : Function.Injective (eigenvalues b)) : v = w := by
  have h (i : Fin m) : v.1 i = w.1 i ∧ v.2 i = w.2 i := by
    have hx : axis (v.1 i) (v.2 i) = axis (w.1 i) (w.2 i) := by
      apply hb
      rw [axis_value, axis_value, ← hv, ← hw]
    cases h₁ : v.2 i <;> cases h₂ : w.2 i <;> simp_all only [axis,
      Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq,
      and_true, reduceCtorEq]
  exact Prod.ext (Equiv.ext fun i => (h i).1) (funext fun i => (h i).2)

theorem of_spectrum {a b : Points m} (ha : Function.Injective (eigenvalues a))
    (hs : ∀ i, ∃ j, eigenvalues a i = eigenvalues b j) : ∃ w : SignedOrder m, Matches w a b := by
  have hex (i : Fin m) : ∃ j c, a (some i) = oriented (b (some j)) c := by
    obtain ⟨j, hj⟩ := hs (.inl (some i))
    rcases j with (_ | j) | (_ | j)
    · exact absurd (ha (show eigenvalues a (.inl (some i)) = eigenvalues a (.inl none) from hj))
        (by simp)
    · exact ⟨j, false, Units.ext hj⟩
    · exact absurd (ha (show eigenvalues a (.inl (some i)) = eigenvalues a (.inr none) from hj))
        (by simp)
    · exact ⟨j, true, Units.ext hj⟩
  choose p c hp using hex
  have hinj : Function.Injective p := by
    intro i j hij
    by_cases hc : c i = c j
    · have h : eigenvalues a (.inl (some i)) = eigenvalues a (.inl (some j)) := by
        simp only [eigenvalues, hp, hij, hc]
      exact Option.some.inj (Sum.inl.inj (ha h))
    · have hh : c i = !(c j) := Bool.eq_not_of_ne hc
      have h : eigenvalues a (.inl (some i)) = eigenvalues a (.inr (some j)) := by
        simp only [eigenvalues, hp, hij, hh]
        cases c j <;> simp [oriented]
      exact absurd (ha h) (by simp)
  exact ⟨(Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), c), hp⟩

theorem Matches.spectrum {a b : Points m} {w : SignedOrder m} (h : Matches w a b)
    (i : Index m) : ∃ j, eigenvalues a i = eigenvalues b j := by
  rcases i with (_ | i) | (_ | i)
  · exact ⟨.inl none, rfl⟩
  · exact ⟨axis (w.1 i) (w.2 i), by rw [axis_value, eigenvalues, h]⟩
  · exact ⟨.inr none, rfl⟩
  · exact ⟨axis (w.1 i) (!(w.2 i)), by rw [reverse_value, eigenvalues, h]⟩

theorem Matches.simple {a b : Points m} {w : SignedOrder m} (h : Matches w a b)
    (ha : Function.Injective (eigenvalues a)) : Function.Injective (eigenvalues b) := by
  choose p hp using h.spectrum
  have hinj : Function.Injective p := fun i j he => ha (by rw [hp i, hp j, he])
  have hs := (Finite.injective_iff_bijective.mp hinj).2
  intro i j
  obtain ⟨k, rfl⟩ := hs i
  obtain ⟨l, rfl⟩ := hs j
  rw [← hp k, ← hp l]
  exact fun hkl => congrArg p (ha hkl)

theorem Matches.same_order {a b : Points m} {v w : SignedOrder m}
    (hv : Matches v a b) (hw : Matches w a b) (ha : Function.Injective (eigenvalues a)) : v = w :=
  hv.unique hw (hw.simple ha)

end SignedOrder

variable {K : Type*} [Field K] {D : Kˣ}

/-- Conjugacy by an element of determinant one. -/
def SOConjugate (x y : full m D) : Prop := ∃ g : special m D, g.val * x = y * g.val

theorem soConjugate_iff [CharZero K] {x y : full m D} (hx : det m D x = -1) :
    SOConjugate x y ↔ ∃ g : full m D, g * x = y * g := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.val, hg⟩
  rintro ⟨g, hg⟩
  rcases det_eq_one_or_neg_one g with h | h
  · exact ⟨⟨g, Units.ext h⟩, hg⟩
  · have hd : det m D (g * x) = 1 := by
      rw [map_mul, hx, show det m D g = -1 from Units.ext h, neg_one_mul, neg_neg]
    exact ⟨⟨g * x, hd⟩, show g * x * x = y * (g * x) by rw [← mul_assoc y, hg]⟩

namespace ComplexChart

variable {e : Chart d s} {f : Chart d t} {E : ComplexChart e} {F : ComplexChart f}
    {a b : Points m}

theorem spectrum_of_intertwiner {g : full m (complexUnit d)}
    (hg : g * E.twisted a = F.twisted b * g) (i : Index m) :
    ∃ j, eigenvalues a i = eigenvalues b j := by
  let A := E.coord.trans (eigenBasis a)
  let B := F.coord.trans (eigenBasis b)
  let x := A.symm (Pi.single i 1)
  have hx : A x = Pi.single i 1 := A.apply_symm_apply _
  have hx0 : x ≠ 0 := by
    intro hz
    have hi := congrFun hx i
    simp [hz] at hi
  have hv : (E.twisted a).val x = eigenvalues a i • x := by
    apply A.injective
    rw [map_smul, hx]
    funext j
    change eigenBasis a (E.coord ((E.twisted a).val x)) j = _
    rw [E.twisted_eigenvalues, show eigenBasis a (E.coord x) = _ from hx]
    by_cases h : j = i <;> simp [h]
  have hn : ∃ j, B (g.val x) j ≠ 0 := by
    by_contra! h
    exact hx0 (g.val.map_eq_zero_iff.mp (B.map_eq_zero_iff.mp (funext h)))
  obtain ⟨j, hj⟩ := hn
  refine ⟨j, mul_right_cancel₀ hj ?_⟩
  have he : g.val ((E.twisted a).val x) = (F.twisted b).val (g.val x) :=
    congrArg (fun z : full m (complexUnit d) => z.val x) hg
  rw [hv, map_smul] at he
  have hb := congrArg (fun z => B z j) he
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at hb
  exact hb.trans (F.twisted_eigenvalues b _ j)

theorem order_of_conjugate (ha : Function.Injective (eigenvalues a))
    (hg : SOConjugate (E.twisted a) (F.twisted b)) : ∃ w : SignedOrder m, SignedOrder.Matches w a b := by
  obtain ⟨g, hg⟩ := hg
  exact SignedOrder.of_spectrum ha (spectrum_of_intertwiner hg)

end ComplexChart

end EllipticPlanes

/-- Complex conjugacy forgets the plane signs. Real conjugacy requires them
to agree under the same signed permutation of the simple spectrum. -/
def RealEllipticOrbitStatement : Prop :=
  ∀ (m : ℕ) (d : ℝˣ) (s t : PairSigns m) (e : Chart d s) (f : Chart d t)
    (E : ComplexChart e) (F : ComplexChart f),
    (∀ (a b : Points m) (w : SignedOrder m), SignedOrder.Matches w a b →
      SOConjugate (E.twisted a) (F.twisted b)) ∧
    (∀ (u v : CompactElliptic m) (δ γ : full m d), E.Realizes δ u → F.Realizes γ v →
      Function.Injective (eigenvalues (includeCircle m u)) →
      (SOConjugate δ γ ↔ ∃ w : SignedOrder m,
        SignedOrder.Matches w (includeCircle m u) (includeCircle m v) ∧
        s = SignedOrder.pullSigns w t))

namespace RealEllipticOrbitStatement

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m} {e : Chart d s} {f : Chart d t}
    (h : RealEllipticOrbitStatement) (E : ComplexChart e) (F : ComplexChart f)

include h

theorem complex_iff {a b : Points m} (ha : Function.Injective (eigenvalues a)) :
    SOConjugate (E.twisted a) (F.twisted b) ↔ ∃! w : SignedOrder m, SignedOrder.Matches w a b := by
  constructor
  · intro hg
    obtain ⟨w, hw⟩ := ComplexChart.order_of_conjugate ha hg
    exact ⟨w, hw, fun _ hv => hv.same_order hw ha⟩
  · rintro ⟨w, hw, _⟩
    exact (h m d s t e f E F).1 a b w hw

theorem same_spectrum_iff {a b : Points m} (ha : Function.Injective (eigenvalues a)) :
    SOConjugate (E.twisted a) (F.twisted b) ↔
      ∀ i, ∃ j, eigenvalues a i = eigenvalues b j := by
  constructor
  · rintro ⟨g, hg⟩
    exact ComplexChart.spectrum_of_intertwiner hg
  · intro hs
    obtain ⟨w, hw⟩ := SignedOrder.of_spectrum ha hs
    exact (h m d s t e f E F).1 a b w hw

theorem real_iff {u v : CompactElliptic m} {δ γ : full m d}
    (hδ : E.Realizes δ u) (hγ : F.Realizes γ v)
    (hu : Function.Injective (eigenvalues (includeCircle m u)))
    {w : SignedOrder m} (hw : SignedOrder.Matches w (includeCircle m u) (includeCircle m v)) :
    SOConjugate δ γ ↔ s = SignedOrder.pullSigns w t := by
  rw [(h m d s t e f E F).2 u v δ γ hδ hγ hu]
  exact ⟨fun ⟨z, hz, he⟩ => (hz.same_order hw hu) ▸ he, fun he => ⟨w, hw, he⟩⟩

theorem real_over_complex {u v : CompactElliptic m} {δ γ : full m d}
    (hδ : E.Realizes δ u) (hγ : F.Realizes γ v)
    (hr : RealEllipticRegularStatement) (hu : E.AbelianFixed (includeCircle m u))
    (hc : SOConjugate (E.twisted (includeCircle m u)) (F.twisted (includeCircle m v))) :
    ∃! w : SignedOrder m, SignedOrder.Matches w (includeCircle m u) (includeCircle m v) ∧
      ((∃ g : full m d, g * δ = γ * g) ↔ s = SignedOrder.pullSigns w t) := by
  have ha := (hr.abelian_iff E _).mp hu
  obtain ⟨w, hw, huniq⟩ := (h.complex_iff E F ha).mp hc
  exact ⟨w, ⟨hw, (soConjugate_iff (E.det_realizes hδ)).symm.trans
    (h.real_iff E F hδ hγ ha hw)⟩, fun _ hz => huniq _ hz.1⟩

end RealEllipticOrbitStatement

end Langlands.Endoscopy.Real
