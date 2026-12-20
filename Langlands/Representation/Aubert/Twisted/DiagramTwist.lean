import Langlands.Representation.Aubert.Twisted.OrientationProof
import Langlands.Representation.Aubert.SubgroupComplexNaturality

/-! Twisted maps of signed cut diagrams over a bijection of the removed roots. -/

noncomputable section

namespace Langlands.Aubert.Twisted

open Finset

universe uI uA uB uC uD

variable {ι : Type uI} [LinearOrder ι]

omit [LinearOrder ι] in
theorem map_symm_map (a : Equiv.Perm ι) (t : Finset ι) :
    (t.map a.symm.toEmbedding).map a.toEmbedding = t := by
  ext x
  simp

omit [LinearOrder ι] in
theorem map_map_symm (a : Equiv.Perm ι) (s : Finset ι) :
    (s.map a.toEmbedding).map a.symm.toEmbedding = s := by
  ext x
  simp

/-- Maps of the cut terms of `D` to the cut terms of `E` over a bijection `a`
of the removed roots, commuting with the canonical transition maps. -/
structure DiagramTwist (D : CutComplex.Diagram.{uI, uA} ι)
    (E : CutComplex.Diagram.{uI, uB} ι) (a : Equiv.Perm ι) where
  /-- The map on the term indexed by `s`. -/
  obj : ∀ s, D.Obj s →ₗ[ℂ] E.Obj (s.map a.toEmbedding)
  /-- Compatibility with the transition maps. -/
  natural : ∀ {s t : Finset ι} (hst : s ⊆ t) (v : D.Obj s),
    obj t (D.map hst v) = E.map (Finset.map_subset_map.mpr hst) (obj s v)

namespace DiagramTwist

variable {D : CutComplex.Diagram.{uI, uA} ι} {E : CutComplex.Diagram.{uI, uB} ι}
  {a : Equiv.Perm ι} (T : DiagramTwist D E a)

/-- The twisted map into the term indexed by any set equal to the image. -/
def app {s t : Finset ι} (h : s.map a.toEmbedding = t) : D.Obj s →ₗ[ℂ] E.Obj t :=
  E.map h.subset ∘ₗ T.obj s

theorem app_apply {s t : Finset ι} (h : s.map a.toEmbedding = t) (v : D.Obj s) :
    T.app h v = E.map h.subset (T.obj s v) := rfl

theorem app_rfl (s : Finset ι) (v : D.Obj s) :
    T.app (rfl : s.map a.toEmbedding = s.map a.toEmbedding) v = T.obj s v := by
  rw [app_apply]
  change E.map Finset.Subset.rfl _ = _
  rw [E.map_refl]
  rfl

theorem app_natural {s s' t t' : Finset ι} (h : s.map a.toEmbedding = t)
    (h' : s'.map a.toEmbedding = t') (hs : s ⊆ s') (ht : t ⊆ t') (v : D.Obj s) :
    T.app h' (D.map hs v) = E.map ht (T.app h v) := by
  rw [app_apply, app_apply, T.natural, E.map_map, E.map_map]

theorem app_congr {s s' t : Finset ι} (hs : s = s') (h : s.map a.toEmbedding = t)
    (h' : s'.map a.toEmbedding = t) (x : D.Total) :
    T.app h (x s) = T.app h' (x s') := by
  subst hs
  rfl

/-- The signed twist on total families: the value at `t` is the orientation
sign of `a` on `a⁻¹ t` times the twisted value at `a⁻¹ t`. -/
def total : D.Total →ₗ[ℂ] E.Total where
  toFun x t := orientationSign a (t.map a.symm.toEmbedding) •
    T.app (map_symm_map a t) (x (t.map a.symm.toEmbedding))
  map_add' x y := by
    funext t
    simp only [Pi.add_apply, map_add, smul_add]
  map_smul' c x := by
    funext t
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact smul_comm _ _ _

theorem total_apply (x : D.Total) (t : Finset ι) :
    T.total x t = orientationSign a (t.map a.symm.toEmbedding) •
      T.app (map_symm_map a t) (x (t.map a.symm.toEmbedding)) := rfl

/-- The signed twist carries the insertion of `i` to the insertion of `a i`. -/
theorem total_step (i : ι) (x : D.Total) :
    T.total (D.step i x) = E.step (a i) (T.total x) := by
  funext t
  set s := t.map a.symm.toEmbedding with hs_def
  have hst : s.map a.toEmbedding = t := map_symm_map a t
  have hmem : i ∈ s ↔ a i ∈ t := by
    rw [hs_def, Finset.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      simpa using hb
    · intro h
      exact ⟨a i, h, by simp⟩
  rw [total_apply, CutComplex.Diagram.step_apply, CutComplex.Diagram.step_apply]
  by_cases hi : i ∈ s
  · have hai : a i ∈ t := hmem.mp hi
    rw [ite_eq_left hi, ite_eq_left hai, total_apply]
    have herase : (t.erase (a i)).map a.symm.toEmbedding = s.erase i := by
      rw [hs_def, Finset.map_erase]
      simp
    have hmap : (s.erase i).map a.toEmbedding = t.erase (a i) := by
      rw [Finset.map_erase, hst]
      rfl
    rw [T.app_congr herase (map_symm_map a _) hmap x, herase, map_smul, map_smul, smul_smul,
      smul_smul, T.app_natural hmap hst (Finset.erase_subset i s) (Finset.erase_subset (a i) t)]
    congr 1
    have hsign := orientationSign_mul_sign a s i hi
    rw [hst] at hsign
    exact hsign
  · have hai : a i ∉ t := fun h => hi (hmem.mpr h)
    rw [ite_eq_right hi, ite_eq_right hai, map_zero, smul_zero]

variable [Fintype ι]

theorem total_differential (x : D.Total) :
    T.total (D.differential x) = E.differential (T.total x) := by
  rw [CutComplex.Diagram.differential_apply, CutComplex.Diagram.differential_apply, map_sum]
  simp only [T.total_step]
  exact Equiv.sum_comp a (fun j => E.step j (T.total x))

/-- The signed twist on one homogeneous degree. -/
def degree (k : ℕ) : D.Degree k →ₗ[ℂ] E.Degree k :=
  E.restrict k ∘ₗ T.total ∘ₗ D.extend k

omit [LinearOrder ι] [Fintype ι] in
theorem card_map_symm (t : Finset ι) : (t.map a.symm.toEmbedding).card = t.card :=
  Finset.card_map _

omit [Fintype ι] in
theorem degree_apply (k : ℕ) (x : D.Degree k) (t : {t : Finset ι // t.card = k}) :
    T.degree k x t = orientationSign a (t.1.map a.symm.toEmbedding) •
      T.app (map_symm_map a t.1)
        (x ⟨t.1.map a.symm.toEmbedding, (card_map_symm t.1).trans t.2⟩) := by
  change T.total (D.extend k x) t.1 = _
  rw [total_apply, CutComplex.Diagram.extend_apply,
    dite_eq_left ((card_map_symm (a := a) t.1).trans t.2)]

omit [Fintype ι] in
theorem extend_degree (k : ℕ) (x : D.Degree k) :
    E.extend k (T.degree k x) = T.total (D.extend k x) := by
  funext t
  by_cases ht : t.card = k
  · rw [CutComplex.Diagram.extend_apply, dite_eq_left ht]
    rfl
  · rw [CutComplex.Diagram.extend_apply, dite_eq_right ht, total_apply,
      CutComplex.Diagram.extend_apply,
      dite_eq_right (fun h => ht ((card_map_symm (a := a) t).symm.trans h)), map_zero, smul_zero]

theorem degree_differential (k : ℕ) (x : D.Degree k) :
    T.degree (k + 1) (D.degreeDifferential k x) = E.degreeDifferential k (T.degree k x) := by
  apply E.extend_injective (k + 1)
  rw [extend_degree, CutComplex.Diagram.extend_degreeDifferential,
    CutComplex.Diagram.extend_degreeDifferential, extend_degree, total_differential]

end DiagramTwist

namespace DiagramTwist

variable {D : CutComplex.Diagram.{uI, uA} ι} {E : CutComplex.Diagram.{uI, uB} ι}
  {D' : CutComplex.Diagram.{uI, uC} ι} {E' : CutComplex.Diagram.{uI, uD} ι}
  {a : Equiv.Perm ι}

/-- Twists commute with termwise maps that commute with them. -/
theorem total_mapTotal (T : DiagramTwist D E a) (T' : DiagramTwist D' E' a)
    (f : ∀ s, D.Obj s →ₗ[ℂ] D'.Obj s) (f' : ∀ s, E.Obj s →ₗ[ℂ] E'.Obj s)
    (hf' : ∀ {s t : Finset ι} (hst : s ⊆ t) (v : E.Obj s),
      f' t (E.map hst v) = E'.map hst (f' s v))
    (hT : ∀ s (v : D.Obj s), f' (s.map a.toEmbedding) (T.obj s v) = T'.obj s (f s v))
    (x : D.Total) :
    CutComplex.Diagram.mapTotal E E' f' (T.total x) =
      T'.total (CutComplex.Diagram.mapTotal D D' f x) := by
  funext t
  rw [CutComplex.Diagram.mapTotal_apply, total_apply, total_apply, map_smul,
    CutComplex.Diagram.mapTotal_apply, app_apply, app_apply, hf', hT]

theorem degree_mapDegree (T : DiagramTwist D E a) (T' : DiagramTwist D' E' a)
    (f : ∀ s, D.Obj s →ₗ[ℂ] D'.Obj s) (f' : ∀ s, E.Obj s →ₗ[ℂ] E'.Obj s)
    (hf' : ∀ {s t : Finset ι} (hst : s ⊆ t) (v : E.Obj s),
      f' t (E.map hst v) = E'.map hst (f' s v))
    (hT : ∀ s (v : D.Obj s), f' (s.map a.toEmbedding) (T.obj s v) = T'.obj s (f s v))
    (k : ℕ) (x : D.Degree k) :
    CutComplex.Diagram.mapDegree E E' f' k (T.degree k x) =
      T'.degree k (CutComplex.Diagram.mapDegree D D' f k x) := by
  apply E'.extend_injective k
  rw [← CutComplex.Diagram.mapTotal_extend, extend_degree, extend_degree,
    ← CutComplex.Diagram.mapTotal_extend]
  exact total_mapTotal T T' f f' hf' hT _

/-- For an involution `a`, two twists that are mutually inverse on terms give
mutually inverse signed degree maps. -/
theorem degree_degree (T : DiagramTwist D E a) (S : DiagramTwist E D a)
    (ha : Function.Involutive a)
    (hST : ∀ {s t : Finset ι} (h : s.map a.toEmbedding = t) (h' : t.map a.toEmbedding = s)
      (v : D.Obj s), S.app h' (T.app h v) = v)
    (k : ℕ) (x : D.Degree k) : S.degree k (T.degree k x) = x := by
  have hsymm : a.symm = a := by
    ext i
    rw [Equiv.symm_apply_eq]
    exact (ha i).symm
  funext t
  rw [degree_apply, degree_apply, map_smul, smul_smul]
  have hmapmap : (t.1.map a.symm.toEmbedding).map a.symm.toEmbedding = t.1 := by
    rw [hsymm]
    have := map_map_symm a t.1
    rw [hsymm] at this
    exact this
  have hscalar : orientationSign a (t.1.map a.symm.toEmbedding) *
      orientationSign a ((t.1.map a.symm.toEmbedding).map a.symm.toEmbedding) = 1 := by
    rw [hmapmap, hsymm]
    exact orientationSign_square a ha t.1
  have key : ∀ (u : Finset ι) (hu : u = t.1) (hcard : u.card = k)
      (h : u.map a.toEmbedding = t.1.map a.symm.toEmbedding)
      (h' : (t.1.map a.symm.toEmbedding).map a.toEmbedding = t.1),
      S.app h' (T.app h (x ⟨u, hcard⟩)) = x t := by
    intro u hu hcard h h'
    subst hu
    exact hST h h' (x t)
  rw [hscalar, one_smul]
  exact key _ hmapmap _ _ _

end DiagramTwist

end Langlands.Aubert.Twisted
