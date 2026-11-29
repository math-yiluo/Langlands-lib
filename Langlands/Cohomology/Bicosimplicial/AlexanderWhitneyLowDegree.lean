import Langlands.Cohomology.Bicosimplicial.AlexanderWhitneyLowDegreeStatement
import Langlands.Cohomology.Bicosimplicial.FormalOperators

/-!
# The Alexander–Whitney map is a quasi-isomorphism in degrees zero through two

For a bicosimplicial module `F`, the theorem `alexanderWhitneyLowDegreeQuasiIso` proves
`AlexanderWhitneyLowDegreeQuasiIsoStatement`: the Alexander–Whitney map from the total complex
to the diagonal complex induces isomorphisms on cohomology in degrees `0`, `1` and `2`.

For `n ≤ 2` the short complexes of the two complexes in degrees `n - 1 ⟶ n ⟶ n + 1` (with
`0 ⟶ 0 ⟶ 1` for `n = 0`) are homotopy equivalent through the Alexander–Whitney map, with
inverse the shuffle map. The shuffle map and the two homotopies are given in degrees `0` to
`3` by explicit tables of integer combinations of maps `F(α × β)`, and every identity
between them follows from an equality of normal forms of formal combinations, checked by
`decide +kernel` with the framework of `Langlands.Cohomology.Bicosimplicial.FormalOperators`.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Prod
open scoped Simplicial

namespace Langlands.Cohomology.Bicosimplicial

open Formal

namespace LowDegree

/-! ### The total and diagonal complexes as families of summands -/

/-- The bidegrees `(p, n - p)`, `0 ≤ p ≤ n`, of the summands of the total complex in
degree `n`. -/
def totS (n : ℕ) : List (ℕ × ℕ) := (List.range (n + 1)).map fun p => (p, n - p)

lemma mem_totS {n : ℕ} {s : ℕ × ℕ} : s ∈ totS n ↔ s.1 + s.2 = n := by
  obtain ⟨p, q⟩ := s
  simp only [totS, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩
    omega
  · intro h
    exact ⟨p, by omega, rfl, by omega⟩

lemma totS_nodup (n : ℕ) : (totS n).Nodup :=
  List.nodup_range.map fun _ _ h => (Prod.mk.inj h).1

variable {R : Type u} [CommRing R] (F : SimplexCategory × SimplexCategory ⥤ ModuleCat.{v} R)

/-- The inclusion of the summand `F([s.1], [s.2])` into the total complex in degree `n`, and
`0` when `s.1 + s.2 ≠ n`. -/
def totι (n : ℕ) (s : ℕ × ℕ) : F.obj (⦋s.1⦌, ⦋s.2⦌) ⟶ (totalComplex F).X n :=
  if h : s.1 + s.2 = n then (bicomplex F).ιTotal (ComplexShape.up ℕ) s.1 s.2 n h else 0

lemma totι_eq {n p q : ℕ} (h : p + q = n) :
    totι F n (p, q) = (bicomplex F).ιTotal (ComplexShape.up ℕ) p q n h :=
  dite_eq_left h

/-- The total complex in degree `n` as the direct sum of the `F([p], [q])`, `p + q = n`. -/
def tot (n : ℕ) : Summands F ((totalComplex F).X n) where
  S := totS n
  nodup := totS_nodup n
  ι := totι F n
  desc f := (bicomplex F).totalDesc fun p q _ => f (p, q)
  ι_desc f s hs := by
    obtain ⟨p, q⟩ := s
    rw [totι_eq F (mem_totS.mp hs)]
    exact HomologicalComplex₂.ι_totalDesc _ _ _ _ _
  hom_ext f g h := HomologicalComplex₂.total.hom_ext _ fun p q hpq => by
    have := h (p, q) (mem_totS.mpr hpq)
    rw [totι_eq F hpq] at this
    exact this

lemma tot_S (n : ℕ) : (tot F n).S = totS n := rfl

lemma tot_ι {n p q : ℕ} (h : p + q = n) :
    (tot F n).ι (p, q) = (bicomplex F).ιTotal (ComplexShape.up ℕ) p q n h :=
  totι_eq F h

variable {F} in
lemma termMap_range (s : ℕ × ℕ) :
    termMap F s s (List.range (s.1 + 1), List.range (s.2 + 1)) = 𝟙 _ := by
  rw [termMap, ofList_range, ofList_range, ← prod_id, F.map_id]

/-- The diagonal complex in degree `n` as the single summand `F([n], [n])`. -/
def diag (n : ℕ) : Summands F ((diagonalComplex F).X n) where
  S := [(n, n)]
  nodup := List.nodup_singleton _
  ι s := termMap F s (n, n) (List.range (s.1 + 1), List.range (s.2 + 1))
  desc f := f (n, n)
  ι_desc f s hs := by
    obtain rfl := List.mem_singleton.mp hs
    rw [termMap_range]
    exact Category.id_comp _
  hom_ext f g h := by
    have := h (n, n) (List.mem_singleton_self _)
    rw [termMap_range] at this
    exact (Category.id_comp f).symm.trans (this.trans (Category.id_comp g))

lemma diag_S (n : ℕ) : (diag F n).S = [(n, n)] := rfl

lemma diag_ι (n : ℕ) : (diag F n).ι (n, n) = 𝟙 _ := termMap_range (n, n)

/-! ### The differentials and the Alexander–Whitney map as matrices -/

/-- The sign `(-1) ^ k`. -/
def sgn (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

lemma sgn_eq (k : ℕ) : sgn k = (-1) ^ k := by
  rcases Nat.even_or_odd k with h | h
  · rw [sgn, ite_eq_left (Nat.even_iff.mp h), h.neg_one_pow]
  · rw [sgn, ite_eq_right (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow]

/-- The horizontal differential `∑ i, (-1) ^ i F(δ i, 𝟙)` on `F([p], [q])`. -/
def dhL (p q : ℕ) : List Term :=
  (List.range (p + 2)).map fun i => (sgn i, deltaList p i, List.range (q + 1))

/-- The signed vertical differential `∑ j, (-1) ^ (p + j) F(𝟙, δ j)` on `F([p], [q])`. -/
def dvL (p q : ℕ) : List Term :=
  (List.range (q + 2)).map fun j => (sgn (p + j), List.range (p + 1), deltaList q j)

/-- The diagonal differential `∑ k, (-1) ^ k F(δ k, δ k)` on `F([n], [n])`. -/
def ddL (n : ℕ) : List Term :=
  (List.range (n + 2)).map fun k => (sgn k, deltaList n k, deltaList n k)

/-- The matrix of the differential of the total complex from degree `i` to degree `j`. -/
def DTot (i j : ℕ) : Mat := fun s t =>
  if i + 1 = j then
    (if t = (s.1 + 1, s.2) then dhL s.1 s.2 else []) ++
      (if t = (s.1, s.2 + 1) then dvL s.1 s.2 else [])
  else []

/-- The matrix of the differential of the diagonal complex from degree `i` to degree `j`. -/
def DDiag (i j : ℕ) : Mat := fun s _ => if i + 1 = j then ddL s.1 else []

/-- The matrix of the Alexander–Whitney map: the front face and the back face. -/
def AWM : Mat := fun s _ => [(1, segList 0 s.1, segList s.1 s.2)]

variable {F}

lemma interp_map_range (s t : ℕ × ℕ) (N : ℕ) (g : ℕ → Term) :
    interp F s t ((List.range N).map g) = ∑ i : Fin N, (g i).1 • termMap F s t (g i).2 := by
  rw [interp, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range]
  rfl

lemma interp_dhL (p q : ℕ) :
    interp F (p, q) (p + 1, q) (dhL p q) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • F.map (SimplexCategory.δ i ×ₘ 𝟙 ⦋q⦌) := by
  rw [dhL, interp_map_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [termMap]
  rw [sgn_eq, ← δ_eq_ofList, ofList_range]

lemma interp_dvL (p q : ℕ) :
    interp F (p, q) (p, q + 1) (dvL p q) =
      (-1 : ℤ) ^ p • ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
        F.map (𝟙 ⦋p⦌ ×ₘ SimplexCategory.δ j) := by
  rw [dvL, interp_map_range, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [termMap]
  rw [sgn_eq, ← δ_eq_ofList, ofList_range, smul_smul, pow_add]

lemma interp_ddL (n : ℕ) :
    interp F (n, n) (n + 1, n + 1) (ddL n) =
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
        F.map (SimplexCategory.δ k ×ₘ SimplexCategory.δ k) := by
  rw [ddL, interp_map_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [termMap]
  rw [sgn_eq, ← δ_eq_ofList]

variable (F)

/-- The differential of the total complex on the summand `F([p], [q])`: the horizontal
coface sum into bidegree `(p + 1, q)` plus `(-1) ^ p` times the vertical coface sum into
bidegree `(p, q + 1)`. -/
lemma ιTotal_totalComplex_d (p q i : ℕ) (h : p + q = i) :
    (bicomplex F).ιTotal (ComplexShape.up ℕ) p q i h ≫ (totalComplex F).d i (i + 1) =
      (∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • F.map (SimplexCategory.δ k ×ₘ 𝟙 ⦋q⦌)) ≫
          (bicomplex F).ιTotal (ComplexShape.up ℕ) (p + 1) q (i + 1)
            (show p + 1 + q = i + 1 by omega) +
        ((-1 : ℤ) ^ p • ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
            F.map (𝟙 ⦋p⦌ ×ₘ SimplexCategory.δ j)) ≫
          (bicomplex F).ιTotal (ComplexShape.up ℕ) p (q + 1) (i + 1)
            (show p + (q + 1) = i + 1 by omega) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ (ComplexShape.up ℕ)
      (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl) q (i + 1)
      (show p + 1 + q = i + 1 by omega),
    HomologicalComplex₂.d₂_eq _ (ComplexShape.up ℕ) p
      (show (ComplexShape.up ℕ).Rel q (q + 1) from rfl) (i + 1)
      (show p + (q + 1) = i + 1 by omega),
    Units.smul_def, Units.smul_def, ε₁_up_ℕ, ε₂_up_ℕ, one_smul, ← Preadditive.zsmul_comp,
    bicomplex_d_f, bicomplex_X_d]
  rfl

lemma totalComplex_d_eq (i j : ℕ) :
    (totalComplex F).d i j = interpM (tot F i) (tot F j) (DTot i j) := by
  by_cases hij : i + 1 = j
  · subst hij
    refine (tot F i).hom_ext _ _ fun s hs => ?_
    rw [ι_interpM _ _ _ s hs]
    obtain ⟨p, q⟩ := s
    have hpq : p + q = i := mem_totS.mp hs
    have h₁ : (p + 1, q) ∈ (tot F (i + 1)).S.toFinset :=
      List.mem_toFinset.mpr (mem_totS.mpr (by dsimp only; omega))
    have h₂ : (p, q + 1) ∈ (tot F (i + 1)).S.toFinset :=
      List.mem_toFinset.mpr (mem_totS.mpr (by dsimp only; omega))
    simp only [DTot, ite_true, interp_append, Preadditive.add_comp, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single_of_mem _ h₁ (fun t _ ht => by
        rw [ite_eq_right ht, interp_nil, Limits.zero_comp]),
      Finset.sum_eq_single_of_mem _ h₂ (fun t _ ht => by
        rw [ite_eq_right ht, interp_nil, Limits.zero_comp]),
      ite_eq_left rfl, ite_eq_left rfl, tot_ι F hpq, tot_ι F (show p + 1 + q = i + 1 by omega),
      tot_ι F (show p + (q + 1) = i + 1 by omega), interp_dhL, interp_dvL]
    exact ιTotal_totalComplex_d F p q i hpq
  · rw [HomologicalComplex.shape _ _ _ hij]
    have : DTot i j = zeroM := by
      funext s t
      simp only [DTot, hij, ite_false, zeroM]
    rw [this, interpM_zero]

lemma diagonalComplex_d_eq (i j : ℕ) :
    (diagonalComplex F).d i j = interpM (diag F i) (diag F j) (DDiag i j) := by
  by_cases hij : i + 1 = j
  · subst hij
    refine (diag F i).hom_ext _ _ fun s hs => ?_
    obtain rfl := List.mem_singleton.mp hs
    rw [ι_interpM _ _ _ _ hs, diag_S, List.sum_toFinset _ (List.nodup_singleton _),
      List.map_singleton, List.sum_singleton, DDiag, ite_eq_left rfl, diag_ι, diag_ι,
      interp_ddL, diagonalComplex_d]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · rw [HomologicalComplex.shape _ _ _ hij]
    have : DDiag i j = zeroM := by
      funext s t
      simp only [DDiag, hij, ite_false, zeroM]
    rw [this, interpM_zero]

lemma alexanderWhitney_f_eq (n : ℕ) :
    (alexanderWhitney F).f n = interpM (tot F n) (diag F n) AWM := by
  refine (tot F n).hom_ext _ _ fun s hs => ?_
  rw [ι_interpM _ _ _ s hs, diag_S, List.sum_toFinset _ (List.nodup_singleton _),
    List.map_singleton, List.sum_singleton, diag_ι, AWM, interp_cons, interp_nil, add_zero,
    one_smul]
  obtain ⟨p, q⟩ := s
  have hpq : p + q = n := mem_totS.mp hs
  rw [tot_ι F hpq]
  refine (ιTotal_alexanderWhitney_f F p q n hpq).trans ?_
  rw [awComponent, subinterval_eq_ofList, subinterval_eq_ofList]
  exact (Category.comp_id _).symm

/-! ### The comparison data

The shuffle map `∇` from the diagonal complex to the total complex in degrees `0` to `3`, the
components from degree `2` to `1` and from degree `3` to `2` of a homotopy `k` between
`AW ≫ ∇` and the identity of the total complex, and the same components of a homotopy `h`
between `∇ ≫ AW` and the identity of the diagonal complex, as tables of formal combinations;
the components of `k` and `h` out of degrees `0` and `1` are zero. The entry
`((p, q), (p', q'), L)` is the component `F([p], [q]) ⟶ F([p'], [q'])` given by `L`.

The shuffle map sends `F([n], [n])` to the summand `F([p], [q])`, `p + q = n`, by the sum
over the lattice paths from `(0, 0)` to `(p, q)` of `F` applied to the pair of degeneracies
traced by the path, with the sign `(-1) ^ m` for `m` the number of pairs of a vertical step
preceding a horizontal step. The homotopy components were computed degree by degree as in
the method of acyclic models: a term `F(α × β)` out of bidegree `(p, q)` of the map still to
be written as `d ≫ k` gives the term `F((0 ⋆ α) × β)` out of `(p + 1, q)`, and, when
`p = 0`, also the term `F(0 × (0 ⋆ β))` out of `(0, q + 1)`; on the diagonal, it gives
`F((0 ⋆ α) × (0 ⋆ β))`. Here `0 ⋆ α` is the map with values `0, α(0), α(1), …` and `0` is
the map with value `0`. Only the identities proved below matter for the proof, not how the
tables were found.
-/

/-- An entry of a table of formal combinations: source bidegree, target bidegree, and a
formal combination. -/
abbrev Entry := (ℕ × ℕ) × (ℕ × ℕ) × List Term

/-- The matrix of a table: at `(s, t)` the concatenation of the combinations of its entries
with source `s` and target `t`, and `[]` when there are none. -/
def lookup (tbl : List Entry) : Mat := fun s t =>
  (tbl.filter fun e => decide (e.1 = s ∧ e.2.1 = t)).flatMap fun e => e.2.2

/-- The shuffle map in degrees `0` to `3`. -/
def nablaTable : List Entry := [
  ((0, 0), (0, 0), [(1, [0], [0])]),
  ((1, 1), (0, 1), [(1, [0, 0], [0, 1])]),
  ((1, 1), (1, 0), [(1, [0, 1], [0, 0])]),
  ((2, 2), (0, 2), [(1, [0, 0, 0], [0, 1, 2])]),
  ((2, 2), (1, 1), [(-1, [0, 0, 1], [0, 1, 1]), (1, [0, 1, 1], [0, 0, 1])]),
  ((2, 2), (2, 0), [(1, [0, 1, 2], [0, 0, 0])]),
  ((3, 3), (0, 3), [(1, [0, 0, 0, 0], [0, 1, 2, 3])]),
  ((3, 3), (1, 2), [(1, [0, 0, 0, 1], [0, 1, 2, 2]), (-1, [0, 0, 1, 1], [0, 1, 1, 2]), (1, [0, 1, 1, 1], [0, 0, 1, 2])]),
  ((3, 3), (2, 1), [(1, [0, 0, 1, 2], [0, 1, 1, 1]), (-1, [0, 1, 1, 2], [0, 0, 1, 1]), (1, [0, 1, 2, 2], [0, 0, 0, 1])]),
  ((3, 3), (3, 0), [(1, [0, 1, 2, 3], [0, 0, 0, 0])])]

/-- The homotopy on the total complex in degrees `2` and `3`. -/
def kTable : List Entry := [
  ((0, 2), (1, 0), [(1, [0], [0, 0, 0])]),
  ((1, 1), (1, 0), [(1, [0, 0], [0, 0])]),
  ((2, 0), (0, 1), [(1, [0, 0, 0], [1])]),
  ((0, 3), (1, 1), [(-1, [0], [0, 0, 0, 0]), (1, [0], [0, 0, 0, 1]), (-1, [0], [0, 0, 1, 1]), (1, [0], [0, 1, 1, 1])]),
  ((1, 2), (1, 1), [(-1, [0, 0], [0, 0, 0]), (1, [0, 0], [0, 0, 1]), (-1, [0, 0], [0, 1, 1]), (1, [0, 0], [1, 1, 1])]),
  ((1, 2), (2, 0), [(1, [0, 0], [0, 0, 0]), (-1, [0, 1], [0, 0, 0])]),
  ((2, 1), (0, 2), [(1, [0, 0, 0], [1, 2])]),
  ((2, 1), (1, 1), [(-1, [0, 0, 0], [0, 0])]),
  ((2, 1), (2, 0), [(1, [0, 0, 1], [0, 0]), (-1, [0, 1, 1], [0, 0])]),
  ((3, 0), (0, 2), [(-1, [0, 0, 0, 0], [1]), (1, [0, 0, 0, 0], [2])]),
  ((3, 0), (1, 1), [(1, [0, 0, 0, 0], [1]), (-1, [0, 0, 0, 1], [1]), (1, [0, 0, 1, 1], [1]), (-1, [0, 1, 1, 1], [1])])]

/-- The homotopy on the diagonal complex in degrees `2` and `3`. -/
def hTable : List Entry := [
  ((2, 2), (1, 1), [(1, [0, 0, 0], [0, 0, 1]), (-1, [0, 0, 1], [0, 0, 1]), (1, [0, 0, 1], [0, 1, 1])]),
  ((3, 3), (2, 2), [(-1, [0, 0, 0, 0], [0, 0, 0, 1]), (1, [0, 0, 0, 0], [0, 0, 0, 2]), (1, [0, 0, 0, 0], [0, 0, 1, 2]), (1, [0, 0, 0, 1], [0, 0, 0, 1]), (-1, [0, 0, 0, 1], [0, 0, 1, 1]), (-1, [0, 0, 0, 1], [0, 1, 2, 2]), (-1, [0, 0, 0, 2], [0, 0, 0, 2]), (1, [0, 0, 0, 2], [0, 0, 2, 2]), (1, [0, 0, 1, 1], [0, 1, 1, 2]), (-1, [0, 0, 1, 2], [0, 0, 1, 2]), (1, [0, 0, 1, 2], [0, 2, 2, 2]), (-1, [0, 1, 1, 1], [0, 1, 1, 2]), (1, [0, 1, 1, 2], [0, 1, 1, 2]), (-1, [0, 1, 1, 2], [0, 1, 2, 2])])]

/-- The matrix of the shuffle map. -/
def nabM : Mat := lookup nablaTable

/-- The matrix of the homotopy on the total complex. -/
def kM : Mat := lookup kTable

/-- The matrix of the homotopy on the diagonal complex. -/
def hM : Mat := lookup hTable

/-! ### The identities, as checks of normal forms -/

/-- The shuffle map commutes with the differentials from degree `i` to degree `j`. -/
def checkNabla (i j : ℕ) : Bool :=
  eqM [(i, i)] (totS j) (mulM (totS i) nabM (DTot i j)) (mulM [(j, j)] (DDiag i j) nabM)

/-- `(AW ≫ ∇ - d ≫ k - 𝟙) ≫ d = 0` on the total complex from degree `i` to degree `j`. -/
def checkTot₀ (i j : ℕ) : Bool :=
  eqM (totS i) (totS j)
    (mulM (totS i) (subM (subM (mulM [(i, i)] AWM nabM) (mulM (totS j) (DTot i j) kM)) idM)
      (DTot i j)) zeroM

/-- `AW ≫ ∇ = d ≫ k + k ≫ d + 𝟙` on the total complex in degree `j`. -/
def checkTot₂ (i j k : ℕ) : Bool :=
  eqM (totS j) (totS j) (mulM [(j, j)] AWM nabM)
    (addM (addM (mulM (totS k) (DTot j k) kM) (mulM (totS i) kM (DTot i j))) idM)

/-- `d ≫ (AW ≫ ∇ - k ≫ d - 𝟙) = 0` on the total complex from degree `j` to degree `k`. -/
def checkTot₃ (j k : ℕ) : Bool :=
  eqM (totS j) (totS k)
    (mulM (totS k) (DTot j k)
      (subM (subM (mulM [(k, k)] AWM nabM) (mulM (totS j) kM (DTot j k))) idM)) zeroM

/-- `(∇ ≫ AW - d ≫ h - 𝟙) ≫ d = 0` on the diagonal complex from degree `i` to degree `j`. -/
def checkDiag₀ (i j : ℕ) : Bool :=
  eqM [(i, i)] [(j, j)]
    (mulM [(i, i)] (subM (subM (mulM (totS i) nabM AWM) (mulM [(j, j)] (DDiag i j) hM)) idM)
      (DDiag i j)) zeroM

/-- `∇ ≫ AW = d ≫ h + h ≫ d + 𝟙` on the diagonal complex in degree `j`. -/
def checkDiag₂ (i j k : ℕ) : Bool :=
  eqM [(j, j)] [(j, j)] (mulM (totS j) nabM AWM)
    (addM (addM (mulM [(k, k)] (DDiag j k) hM) (mulM [(i, i)] hM (DDiag i j))) idM)

/-- `d ≫ (∇ ≫ AW - h ≫ d - 𝟙) = 0` on the diagonal complex from degree `j` to degree `k`. -/
def checkDiag₃ (j k : ℕ) : Bool :=
  eqM [(j, j)] [(k, k)]
    (mulM [(k, k)] (DDiag j k)
      (subM (subM (mulM (totS k) nabM AWM) (mulM [(j, j)] hM (DDiag j k))) idM)) zeroM

/-- All the identities needed for the homotopy equivalence on the short complexes in degrees
`i ⟶ j ⟶ k`. -/
def check (i j k : ℕ) : Bool :=
  checkNabla i j && checkNabla j k && checkTot₀ i j && checkTot₂ i j k && checkTot₃ j k &&
    checkDiag₀ i j && checkDiag₂ i j k && checkDiag₃ j k

lemma check_spec {i j k : ℕ} (h : check i j k = true) :
    checkNabla i j = true ∧ checkNabla j k = true ∧ checkTot₀ i j = true ∧
      checkTot₂ i j k = true ∧ checkTot₃ j k = true ∧ checkDiag₀ i j = true ∧
        checkDiag₂ i j k = true ∧ checkDiag₃ j k = true := by
  simpa only [check, Bool.and_eq_true, and_assoc] using h

/-! ### The maps and the identities they satisfy -/

/-- The shuffle map in degree `n` (meaningful for `n ≤ 3`). -/
def nabla (n : ℕ) : (diagonalComplex F).X n ⟶ (totalComplex F).X n :=
  interpM (diag F n) (tot F n) nabM

/-- The homotopy on the total complex from degree `a` to degree `b`. -/
def homotTot (a b : ℕ) : (totalComplex F).X a ⟶ (totalComplex F).X b :=
  interpM (tot F a) (tot F b) kM

/-- The homotopy on the diagonal complex from degree `a` to degree `b`. -/
def homotDiag (a b : ℕ) : (diagonalComplex F).X a ⟶ (diagonalComplex F).X b :=
  interpM (diag F a) (diag F b) hM

lemma nabla_comm (i j : ℕ) (hc : checkNabla i j = true) :
    nabla F i ≫ (totalComplex F).d i j = (diagonalComplex F).d i j ≫ nabla F j := by
  rw [totalComplex_d_eq, diagonalComplex_d_eq, nabla, nabla, interpM_comp, interpM_comp]
  exact interpM_eq_of_eqM _ _ hc

lemma tot_h₀_f (i j : ℕ) (hc : checkTot₀ i j = true) :
    ((alexanderWhitney F).f i ≫ nabla F i - (totalComplex F).d i j ≫ homotTot F j i - 𝟙 _) ≫
      (totalComplex F).d i j = 0 := by
  rw [alexanderWhitney_f_eq, nabla, totalComplex_d_eq, homotTot, ← interpM_id (tot F i)]
  simp only [interpM_comp, interpM_sub]
  refine (interpM_eq_of_eqM _ _ ?_).trans (interpM_zero _ _)
  exact hc

lemma tot_comm₂ (i j k : ℕ) (hc : checkTot₂ i j k = true) :
    (alexanderWhitney F).f j ≫ nabla F j =
      (totalComplex F).d j k ≫ homotTot F k j + homotTot F j i ≫ (totalComplex F).d i j +
        𝟙 _ := by
  rw [alexanderWhitney_f_eq, nabla, totalComplex_d_eq, totalComplex_d_eq, homotTot, homotTot,
    ← interpM_id (tot F j)]
  simp only [interpM_comp, interpM_add]
  exact interpM_eq_of_eqM _ _ hc

lemma tot_g_h₃ (j k : ℕ) (hc : checkTot₃ j k = true) :
    (totalComplex F).d j k ≫
      ((alexanderWhitney F).f k ≫ nabla F k - homotTot F k j ≫ (totalComplex F).d j k - 𝟙 _) =
        0 := by
  rw [alexanderWhitney_f_eq, nabla, totalComplex_d_eq, homotTot, ← interpM_id (tot F k)]
  simp only [interpM_comp, interpM_sub]
  refine (interpM_eq_of_eqM _ _ ?_).trans (interpM_zero _ _)
  exact hc

lemma diag_h₀_f (i j : ℕ) (hc : checkDiag₀ i j = true) :
    (nabla F i ≫ (alexanderWhitney F).f i - (diagonalComplex F).d i j ≫ homotDiag F j i -
      𝟙 _) ≫ (diagonalComplex F).d i j = 0 := by
  rw [alexanderWhitney_f_eq, nabla, diagonalComplex_d_eq, homotDiag, ← interpM_id (diag F i)]
  simp only [interpM_comp, interpM_sub]
  refine (interpM_eq_of_eqM _ _ ?_).trans (interpM_zero _ _)
  exact hc

lemma diag_comm₂ (i j k : ℕ) (hc : checkDiag₂ i j k = true) :
    nabla F j ≫ (alexanderWhitney F).f j =
      (diagonalComplex F).d j k ≫ homotDiag F k j + homotDiag F j i ≫ (diagonalComplex F).d i j +
        𝟙 _ := by
  rw [alexanderWhitney_f_eq, nabla, diagonalComplex_d_eq, diagonalComplex_d_eq, homotDiag,
    homotDiag, ← interpM_id (diag F j)]
  simp only [interpM_comp, interpM_add]
  exact interpM_eq_of_eqM _ _ hc

lemma diag_g_h₃ (j k : ℕ) (hc : checkDiag₃ j k = true) :
    (diagonalComplex F).d j k ≫
      (nabla F k ≫ (alexanderWhitney F).f k - homotDiag F k j ≫ (diagonalComplex F).d j k -
        𝟙 _) = 0 := by
  rw [alexanderWhitney_f_eq, nabla, diagonalComplex_d_eq, homotDiag, ← interpM_id (diag F k)]
  simp only [interpM_comp, interpM_sub]
  refine (interpM_eq_of_eqM _ _ ?_).trans (interpM_zero _ _)
  exact hc

/-! ### The homotopy equivalence and the quasi-isomorphism -/

/-- When the checks hold, the Alexander–Whitney map on the short complexes in degrees
`i ⟶ j ⟶ k` is a homotopy equivalence with inverse the shuffle map. -/
def homotopyEquiv (i j k : ℕ) (hc : check i j k = true) :
    ShortComplex.HomotopyEquiv ((totalComplex F).sc' i j k) ((diagonalComplex F).sc' i j k) where
  hom := (HomologicalComplex.shortComplexFunctor' _ _ i j k).map (alexanderWhitney F)
  inv :=
    { τ₁ := nabla F i
      τ₂ := nabla F j
      τ₃ := nabla F k
      comm₁₂ := nabla_comm F i j (check_spec hc).1
      comm₂₃ := nabla_comm F j k (check_spec hc).2.1 }
  homotopyHomInvId :=
    { h₀ := (alexanderWhitney F).f i ≫ nabla F i - (totalComplex F).d i j ≫ homotTot F j i - 𝟙 _
      h₀_f := tot_h₀_f F i j (check_spec hc).2.2.1
      h₁ := homotTot F j i
      h₂ := homotTot F k j
      h₃ := (alexanderWhitney F).f k ≫ nabla F k - homotTot F k j ≫ (totalComplex F).d j k - 𝟙 _
      g_h₃ := tot_g_h₃ F j k (check_spec hc).2.2.2.2.1
      comm₁ := by
        change (alexanderWhitney F).f i ≫ nabla F i = (totalComplex F).d i j ≫ homotTot F j i +
          ((alexanderWhitney F).f i ≫ nabla F i - (totalComplex F).d i j ≫ homotTot F j i -
            𝟙 ((totalComplex F).X i)) + 𝟙 ((totalComplex F).X i)
        abel
      comm₂ := tot_comm₂ F i j k (check_spec hc).2.2.2.1
      comm₃ := by
        change (alexanderWhitney F).f k ≫ nabla F k =
          ((alexanderWhitney F).f k ≫ nabla F k - homotTot F k j ≫ (totalComplex F).d j k -
            𝟙 ((totalComplex F).X k)) + homotTot F k j ≫ (totalComplex F).d j k +
              𝟙 ((totalComplex F).X k)
        abel }
  homotopyInvHomId :=
    { h₀ := nabla F i ≫ (alexanderWhitney F).f i - (diagonalComplex F).d i j ≫ homotDiag F j i -
        𝟙 _
      h₀_f := diag_h₀_f F i j (check_spec hc).2.2.2.2.2.1
      h₁ := homotDiag F j i
      h₂ := homotDiag F k j
      h₃ := nabla F k ≫ (alexanderWhitney F).f k - homotDiag F k j ≫ (diagonalComplex F).d j k -
        𝟙 _
      g_h₃ := diag_g_h₃ F j k (check_spec hc).2.2.2.2.2.2.2
      comm₁ := by
        change nabla F i ≫ (alexanderWhitney F).f i =
          (diagonalComplex F).d i j ≫ homotDiag F j i + (nabla F i ≫ (alexanderWhitney F).f i -
            (diagonalComplex F).d i j ≫ homotDiag F j i - 𝟙 ((diagonalComplex F).X i)) +
              𝟙 ((diagonalComplex F).X i)
        abel
      comm₂ := diag_comm₂ F i j k (check_spec hc).2.2.2.2.2.2.1
      comm₃ := by
        change nabla F k ≫ (alexanderWhitney F).f k =
          (nabla F k ≫ (alexanderWhitney F).f k - homotDiag F k j ≫ (diagonalComplex F).d j k -
            𝟙 ((diagonalComplex F).X k)) + homotDiag F k j ≫ (diagonalComplex F).d j k +
              𝟙 ((diagonalComplex F).X k)
        abel }

end LowDegree

/-- The forward map of a homotopy equivalence of short complexes is a quasi-isomorphism. -/
lemma quasiIso_hom_of_homotopyEquiv {C : Type*} [Category* C] [Preadditive C]
    {S₁ S₂ : ShortComplex C} [S₁.HasHomology] [S₂.HasHomology]
    (e : ShortComplex.HomotopyEquiv S₁ S₂) : ShortComplex.QuasiIso e.hom := by
  rw [ShortComplex.quasiIso_iff]
  refine ⟨ShortComplex.homologyMap e.inv, ?_, ?_⟩
  · rw [← ShortComplex.homologyMap_comp, e.homotopyHomInvId.homologyMap_congr,
      ShortComplex.homologyMap_id]
  · rw [← ShortComplex.homologyMap_comp, e.homotopyInvHomId.homologyMap_congr,
      ShortComplex.homologyMap_id]

variable {R : Type u} [CommRing R] (F : SimplexCategory × SimplexCategory ⥤ ModuleCat.{v} R)

/-- The Alexander–Whitney map induces isomorphisms on cohomology in degrees `0`, `1` and
`2`. -/
theorem alexanderWhitney_quasiIsoAt (n : ℕ) (hn : n ≤ 2) :
    QuasiIsoAt (alexanderWhitney F) n := by
  match n, hn with
  | 0, _ =>
    rw [quasiIsoAt_iff' _ 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)]
    exact quasiIso_hom_of_homotopyEquiv (LowDegree.homotopyEquiv F 0 0 1 (by decide +kernel))
  | 1, _ =>
    rw [quasiIsoAt_iff' _ 0 1 2 (CochainComplex.prev_nat_succ 0) (CochainComplex.next ℕ 1)]
    exact quasiIso_hom_of_homotopyEquiv (LowDegree.homotopyEquiv F 0 1 2 (by decide +kernel))
  | 2, _ =>
    rw [quasiIsoAt_iff' _ 1 2 3 (CochainComplex.prev_nat_succ 1) (CochainComplex.next ℕ 2)]
    exact quasiIso_hom_of_homotopyEquiv (LowDegree.homotopyEquiv F 1 2 3 (by decide +kernel))
  | n + 3, h => omega

theorem alexanderWhitneyLowDegreeQuasiIso : AlexanderWhitneyLowDegreeQuasiIsoStatement.{u, v} :=
  fun _ _ F n hn => alexanderWhitney_quasiIsoAt F n hn

end Langlands.Cohomology.Bicosimplicial
