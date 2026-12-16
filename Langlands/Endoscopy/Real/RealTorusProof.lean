import Langlands.Endoscopy.Real.RealTorusStatement
import Langlands.Endoscopy.Real.RealPlaneProof
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Preorder.Finite

/-! # Ordered torus coordinates for the real even orthogonal parameter -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter Weil.Archimedean RealWeil Module

variable {m t : ℕ} {ρ : RealWeil →* full m (1 : ℂˣ)}

/-- Enumerate the constituents using the order pulled back from the reversed indices. -/
private theorem order_planes {ι : Type} [Fintype ι] (u : ι ↪ ℕ) (hc : Fintype.card ι = m) :
    ∃ s : Fin m ≃ ι, StrictAnti (fun i => u (s i)) := by
  let := LinearOrder.lift' (fun i => OrderDual.toDual (u i))
    (OrderDual.toDual.injective.comp u.injective)
  let s := monoEquivOfFin ι hc
  exact ⟨s.toEquiv, fun _ _ h => s.strictMono h⟩

private theorem card_planes (D : OrthogonalBlocks ρ (Fin t)) (h : D.HasRealLines) :
    Fintype.card {i // D.dim i = 2} = m := by
  obtain ⟨p, q, hpq, hp, hq, rest, hc⟩ := h
  have hs : Finset.univ.filter (fun i => D.dim i = 2) = ({p, q} : Finset (Fin t))ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hi => ⟨?_, ?_⟩, fun h => rest i h.1 h.2⟩
    · rintro rfl
      simp [hp.1] at hi
    · rintro rfl
      simp [hq.1] at hi
  rw [Fintype.card_subtype, hs, Finset.card_compl, Finset.card_pair hpq, hc, Nat.add_sub_cancel]

/-- The sum and difference of coordinates on the two lines carry the zero model. -/
private theorem line_pair {a b : ℕ}
    {r : RealWeil →* Matrix.GeneralLinearGroup (Fin a) ℂ}
    {s : RealWeil →* Matrix.GeneralLinearGroup (Fin b) ℂ}
    (hr : IsRealLine r 1) (hs : IsRealLine s (-1)) (i : Fin a) (l : Fin b)
    (w : RealWeil) (x : Fin a → ℂ) (y : Fin b → ℂ) :
    (columnRep r w x i + columnRep s w y l, columnRep r w x i - columnRep s w y l) =
      twoDimensionalAction (planeCharacter 0) w (x i + y l, x i - y l) := by
  have h (z : ComplexWeil) : planeCharacter 0 z = 1 := pow_zero (z / star z)
  rcases cases_complex_j w with hw | hw
  · rw [hw, hr.2.1, hs.2.1, twoDimensionalAction_ofComplex, h, h]
    simp
  · rw [hw, map_mul, map_mul, map_mul, End.mul_apply, End.mul_apply, End.mul_apply,
      hr.2.1, hs.2.1, hr.2.2, hs.2.2]
    simp [h, sub_eq_add_neg]

/-- Assemble a linear basis and then correct its form and determinant. -/
private theorem assemble_pairs (D : OrthogonalBlocks ρ (Fin t)) (h : D.HasRealLines)
    (s : Fin m ≃ {i // D.dim i = 2}) (k : Fin m → ℕ)
    (e : ∀ i, (columnRep (D.block (s i).val)).Equiv (twoDimensionalAction (planeCharacter (k i)))) :
    HasRealTorus ρ k := by
  obtain ⟨p, q, _, hp, hq, rest, _⟩ := h
  let a : Fin (D.dim p) := ⟨0, D.pos p⟩
  let b : Fin (D.dim q) := ⟨0, D.pos q⟩
  let f : Space m ℂ →ₗ[ℂ] (Half m → ℂ × ℂ) :=
    { toFun := fun x i => match i with
        | some l => e l (D.coord x (s l).val)
        | none => (D.coord x p a + D.coord x q b, D.coord x p a - D.coord x q b)
      map_add' := by
        intro x y
        funext i
        cases i <;> simp
        constructor <;> ring
      map_smul' := by
        intro c x
        funext i
        cases i <;> simp
        constructor <;> ring }
  have hi : Function.Injective f := by
    intro x y hxy
    have h₀ := congrFun hxy none
    have h₁ : D.coord x p a + D.coord x q b = D.coord y p a + D.coord y q b :=
      congrArg Prod.fst h₀
    have h₂ : D.coord x p a - D.coord x q b = D.coord y p a - D.coord y q b :=
      congrArg Prod.snd h₀
    apply D.coord.injective
    funext i
    by_cases hip : i = p
    · subst i
      funext l
      have hl : l = a := Fin.ext (by have := hp.1; omega)
      rw [hl]
      linear_combination (h₁ + h₂) / 2
    by_cases hiq : i = q
    · subst i
      funext l
      have hl : l = b := Fin.ext (by have := hq.1; omega)
      rw [hl]
      linear_combination (h₁ - h₂) / 2
    obtain ⟨l, hl⟩ := s.surjective ⟨i, rest i hip hiq⟩
    have he : D.coord x (s l).val = D.coord y (s l).val :=
      (e l).injective (congrFun hxy (some l))
    rw [hl] at he
    exact he
  apply IsWeightBasis.specialize (e := LinearEquiv.ofInjectiveOfFinrankEq f hi
    (torusPairs m).finrank_eq)
  intro w x i
  change f ((ρ w).val x) i = twoDimensionalAction (planeCharacter (stableWeight k i)) w (f x i)
  cases i with
  | none =>
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, D.equivariant, stableWeight]
    exact line_pair hp hq a b w _ _
  | some i =>
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, D.equivariant, stableWeight]
    exact (e i).toIntertwiningMap.isIntertwining _ _ w _

/-- A plane equivalent to the zero model would have a nonzero fixed vector. -/
private theorem plane_index_pos {n k : ℕ}
    {r : RealWeil →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hn : n = 2) (hirr : (columnRep r).IsIrreducible)
    (e : (columnRep r).Equiv (twoDimensionalAction (planeCharacter k))) : 0 < k := by
  by_contra! hk
  obtain rfl := Nat.eq_zero_of_le_zero hk
  obtain ⟨v, hv⟩ := e.surjective (1, 1)
  have hv₀ : v ≠ 0 := by
    intro hz
    simpa [hz] using congrArg Prod.fst hv
  have hfix (w : RealWeil) : columnRep r w v = v := by
    apply e.injective
    have he : e.toLinearEquiv (columnRep r w v) =
        twoDimensionalAction (planeCharacter 0) w (e.toLinearEquiv v) :=
      e.toIntertwiningMap.isIntertwining _ _ w v
    have h (z : ComplexWeil) : planeCharacter 0 z = 1 := pow_zero (z / star z)
    rw [he, hv]
    simp [twoDimensionalAction_apply, h]
  have hspan := FiniteIndexRestriction.span_orbit_eq_top (columnRep r) hirr hv₀
  simp_rw [hfix, Set.range_const] at hspan
  have hd := finrank_span_singleton (K := ℂ) hv₀
  rw [hspan, finrank_top] at hd
  simp [hn] at hd

/-- Every irreducible plane occurs in any weight basis. Project its inclusion to a
nonzero component and use irreducibility and the equality of dimensions. -/
private theorem project_plane (D : OrthogonalBlocks ρ (Fin t)) (i : Fin t) (hi : D.dim i = 2)
    {k : Fin m → ℕ} (h : HasRealTorus ρ k) :
    ∃ l, 0 < k l ∧ Nonempty ((columnRep (D.block i)).Equiv
      (twoDimensionalAction (planeCharacter (k l)))) := by
  obtain ⟨g, hg⟩ := h
  let e := g.val.val.trans (torusPairs m)
  let inc := D.coord.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun j => Fin (D.dim j) → ℂ) i
  have he (v) : D.coord (inc v) = Pi.single i v := D.coord.apply_symm_apply _
  have hiw (w : RealWeil) (v) : inc (columnRep (D.block i) w v) = (ρ w).val (inc v) := by
    apply D.coord.injective
    funext j
    rw [D.equivariant, he, he]
    by_cases hji : j = i
    · subst j
      simp
    · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, map_zero]
  let f (l : Half m) : (columnRep (D.block i)).IntertwiningMap
      (twoDimensionalAction (planeCharacter (stableWeight k l))) :=
    ⟨LinearMap.proj l ∘ₗ e.toLinearMap ∘ₗ inc, fun w => LinearMap.ext fun v => by
      change e (inc (columnRep (D.block i) w v)) l = _
      rw [hiw]
      exact hg w (inc v) l⟩
  have hirr := D.irreducible i
  obtain ⟨l, hl⟩ : ∃ l, f l ≠ 0 := by
    by_contra! hz
    obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero _ hirr
    have hzero : inc v = 0 := by
      apply e.injective
      rw [map_zero]
      funext l
      change f l v = 0
      rw [hz]
      rfl
    have hv' := congrFun (he v) i
    simp [hzero] at hv'
    exact hv hv'.symm
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero (f l)).resolve_right hl
  have hdim : finrank ℂ (Fin (D.dim i) → ℂ) = finrank ℂ (ℂ × ℂ) := by
    simp [hi, Module.finrank_prod]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (f l).toLinearMap) hdim).mp hinj
  let u := (f l).ofBijective ⟨hinj, hsurj⟩
  have hpos := plane_index_pos hi hirr u
  cases l with
  | none => exact False.elim (Nat.lt_irrefl 0 hpos)
  | some l => exact ⟨l, hpos, ⟨u⟩⟩

/-- The positive plane indices, in decreasing order, give the unique ordered
weight tuple attainable by special orthogonal conjugation. -/
theorem realTorus : RealTorusStatement := by
  intro m t χ φ D hφ hlines
  obtain ⟨u, hu⟩ := realPlane.weights D hφ
  obtain ⟨s, hs⟩ := order_planes u (card_planes D hlines)
  let k := fun i => u (s i)
  have hk (i : Fin m) : 0 < k i ∧ Nonempty ((columnRep (D.block (s i).val)).Equiv
      (twoDimensionalAction (planeCharacter (k i)))) := hu (s i)
  refine ⟨k, ⟨hs, fun i => (hk i).1, assemble_pairs D hlines s k
    (fun i => Classical.choice (hk i).2)⟩, ?_⟩
  rintro l ⟨hl, _, ht⟩
  have hmatch (i : Fin m) : ∃ j, l j = k i := by
    obtain ⟨j, hj⟩ := project_plane D (s i).val (s i).property ht
    exact ⟨j, (realPlane _ (s i).property (D.irreducible _) (D.parity _)
      (D.continuous_apply hφ _)).unique hj (hk i)⟩
  choose f hf using hmatch
  have hmono : StrictMono f := by
    intro i j hij
    apply hl.lt_iff_gt.mp
    rw [hf, hf]
    exact hs hij
  rw [hmono.eq_id] at hf
  exact funext hf

end Langlands.Endoscopy.Real
