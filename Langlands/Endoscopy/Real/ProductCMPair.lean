import Langlands.Endoscopy.Real.ProductCMDeterminant
import Langlands.ClassFieldTheory.Global.IdeleClassPlaceProduct

/-! # Finite character pairs for a CM Hecke character -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.AdelicFunctoriality Global.CMHalfWeight Global.CompletionPadic
  ClassFieldTheory.Global IsDedekindDomain
open NumberField (IsTotallyReal)
open scoped Global.AdelicFunctoriality.FiniteExtension

universe u w
variable {K : Type u} [Field K] [NumberField K]

private theorem signs {x : ℂˣ} (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h : (x : ℂ) ^ 2 = 1 := congrArg Units.val hx
  exact (sq_eq_one_iff.mp h).imp Units.ext Units.ext

private theorem through_sign {v : FinitePlace K} (η ψ : Quasi v)
    (hη : ∀ x, η x ^ 2 = 1) (hk : ∀ x, η x = 1 → ψ x = 1) : ψ = 1 ∨ ψ = η := by
  by_cases h : ∀ x, ψ x = 1
  · exact .inl (ContinuousMonoidHom.ext h)
  push Not at h
  obtain ⟨x, hx⟩ := h
  have hm : η x = -1 := (signs (hη x)).resolve_left (fun e => hx (hk x e))
  have hs : ψ x ^ 2 = 1 := by rw [← map_pow]; exact hk _ (by rw [map_pow, hη])
  have hp := (signs hs).resolve_left hx
  right
  apply ContinuousMonoidHom.ext
  intro y
  rcases signs (hη y) with hy | hy
  · exact (hk _ hy).trans hy.symm
  · have he := hk (y / x) (by rw [map_div, hm, hy, div_self'])
    rw [map_div, div_eq_one] at he
    exact he.trans (hp.trans hy.symm)

namespace AuxiliaryField

variable (L : AuxiliaryField K) (v : FinitePlace K)

theorem unique_of_not_split (h : ¬ L.Split v) : Subsingleton (FinitePlacesAbove L.E v) := by
  unfold Split at h
  push Not at h
  obtain ⟨q, hq⟩ := h
  apply subsingleton_finitePlacesAbove_of_degree_two v q
  have hsum := finiteLocalDegree_sum (L := L.E) v
  rw [Algebra.IsQuadraticExtension.finrank_eq_two] at hsum
  have hd := (Finset.single_le_sum (f := fun r : FinitePlacesAbove L.E v =>
    Module.finrank (FiniteCompletion K v) (FiniteCompletion L.E r.1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)).trans_eq hsum
  have hpos : 0 < Module.finrank (FiniteCompletion K v) (FiniteCompletion L.E q.1) :=
    Module.finrank_pos
  omega

theorem card_of_split (h : L.Split v) : Fintype.card (FinitePlacesAbove L.E v) = 2 := by
  have hsum := finiteLocalDegree_sum (L := L.E) v
  rw [Algebra.IsQuadraticExtension.finrank_eq_two] at hsum
  calc
    _ = ∑ _q : FinitePlacesAbove L.E v, (1 : ℕ) := by simp
    _ = ∑ q : FinitePlacesAbove L.E v,
        Module.finrank (FiniteCompletion K v) (FiniteCompletion L.E q.1) :=
      Finset.sum_congr rfl fun q _ => (h q).symm
    _ = _ := hsum

/-- Twisting by the determinant gives all choices with the same norm pullback. -/
theorem norm_fibre (q : FinitePlacesAbove L.E v) (ν ψ : Quasi v) :
    (∀ y, ψ (FiniteExtension.localUnitNorm v q.1 y) = ν (FiniteExtension.localUnitNorm v q.1 y)) ↔
      ψ = ν ∨ ψ = ν * L.determinant.finiteComponent v := by
  let η := L.determinant.finiteComponent v
  have hη (x) : η x ^ 2 = 1 := by
    change L.determinant (finiteClassInclusion K v x) ^ 2 = 1
    rw [← ContinuousMonoidHom.pow_apply, L.determinant_sq]; rfl
  have hn (x) : η x = 1 ↔ ∃ y, FiniteExtension.localUnitNorm v q.1 y = x := by
    change x ∈ (L.determinant.finiteComponent v).toMonoidHom.ker ↔ _
    rw [L.determinant_local_kernel v q]
    rfl
  constructor
  · intro h
    have he : ∀ x, η x = 1 → (ψ / ν) x = 1 := by
      intro x hx
      obtain ⟨y, rfl⟩ := (hn x).mp hx
      exact div_eq_one.mpr (h y)
    rcases through_sign η (ψ / ν) hη he with e | e
    · exact .inl (div_eq_one.mp e)
    · right
      rw [div_eq_iff_eq_mul] at e
      rw [e]
      exact mul_comm η ν
  · rintro (rfl | rfl) y
    · rfl
    · change ν _ * η _ = _
      rw [(hn _).mpr ⟨y, rfl⟩, mul_one]

variable (χ : HeckeCharacter L.E)

/-- The two coordinates at a split place are the two upper characters
transported to the base. At a nonsplit place the pair describes the fibre
of pullback by the norm, with the unramified order character first. -/
structure LocalPair where
  coord : Fin 2 → Quasi v
  split : L.Split v → ∃ e : Fin 2 ≃ FinitePlacesAbove L.E v, ∀ j,
    coord j = (χ.finiteComponent (e j).1).comp (completionUnitInclusion v (e j).1)
  nonsplit : ¬ L.Split v → ∀ q : FinitePlacesAbove L.E v, ∀ ψ : Quasi v,
    (∀ y, ψ (FiniteExtension.localUnitNorm v q.1 y) = χ.finiteComponent q.1 y) ↔
      ∃ j, ψ = coord j
  twist : ¬ L.Split v → coord 1 = coord 0 * L.determinant.finiteComponent v
  det : ∀ x, ∏ j, coord j x = L.determinant.finiteComponent v x
  ramified : ∀ j, ¬ Unramified (coord j) ↔ j = 1 ∧ v ∈ L.ramified

theorem localPair_split (h : L.Split v) (hu : ∀ w, χ.IsUnramifiedAt w)
    (hb : ∀ x : Ideles K, χ.onIdeles (ideleInclusion x) = 1) :
    Nonempty (L.LocalPair v χ) := by
  let e := (Fintype.equivFinOfCardEq (L.card_of_split v h)).symm
  let f (q : FinitePlacesAbove L.E v) := (χ.finiteComponent q.1).comp (completionUnitInclusion v q.1)
  refine ⟨⟨f ∘ e, fun _ => ⟨e, fun _ => rfl⟩, fun hn => (hn h).elim,
    fun hn => (hn h).elim, ?_, ?_⟩⟩
  · intro x
    rw [L.determinant_of_split v h]
    change ∏ j, f (e j) x = 1
    rw [Equiv.prod_comp e (fun q => f q x)]
    have he := hb (finiteIdeleInclusion K v x)
    change χ.onIdeles (ideleInclusion (L := L.E)
      (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v x)) = 1 at he
    rw [ideleInclusion_ofAdicCompletion, map_prod] at he
    exact he
  · intro j
    have hj : Unramified (f (e j)) := by
      intro a
      exact hu _ _ (completionMap_unit_integral v (e j).1
        (Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom a) a.val.property a.inv.property)
    exact iff_of_false (not_not.mpr hj) (fun b => L.notMem_of_split h b.2)

variable [IsTotallyReal K] {m : InfinitePlace L.E → ℕ}

theorem norm_pullback (h : ¬ L.Split v) (hc : Realized m L.radical.axis χ)
    (q : FinitePlacesAbove L.E v) (y : (FiniteCompletion L.E q.1)ˣ) :
    χ.finiteComponent q.1 y = orderCharacter v (if v = L.p then sign m else 1)
      (FiniteExtension.localUnitNorm v q.1 y) := by
  let : Subsingleton (FinitePlacesAbove L.E v) := L.unique_of_not_split v h
  split
  · next he =>
      subst v
      obtain rfl := Subsingleton.elim q (placeAbove L.E L.p)
      change χ.finiteComponent L.radical.axis.w y =
        orderCharacter L.p (sign m) (L.radical.norm.map y)
      rw [hc.selected]
      exact congrArg (fun k : ℤ => sign m ^ k) (L.radical.order_norm y).symm
  · next he =>
      have hf := finitePlaceEquiv_eq_of_unique q (fun _ => Subsingleton.elim _ _)
        (conjugation K L.E)
      have hn : q.1 ≠ L.radical.axis.w := by
        intro hw
        apply he
        apply HeightOneSpectrum.ext
        rw [q.2.over, L.radical.liesOver.over, hw]
      rw [hc.other _ hf hn, orderCharacter_apply, one_zpow]
      rfl

theorem localPair (hc : Realized m L.radical.axis χ)
    (hb : ∀ x : Ideles K, χ.onIdeles (ideleInclusion x) = 1) :
    Nonempty (L.LocalPair v χ) := by
  by_cases h : L.Split v
  · exact L.localPair_split v χ h hc.unramified hb
  let a := if v = L.p then sign m else 1
  have ha : a ^ 2 = 1 := by
    unfold a
    split
    · exact sign_sq m
    · simp
  let η := L.determinant.finiteComponent v
  refine ⟨⟨planePair v a η, fun hs => (h hs).elim, ?_, fun _ => rfl,
    planePair_det v ha η, L.pair_ramified v a⟩⟩
  intro _ q ψ
  simp_rw [L.norm_pullback v χ h hc q]
  rw [L.norm_fibre v q]
  constructor
  · rintro (e | e)
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact .inl rfl
    · exact .inr rfl

end AuxiliaryField

namespace Family

variable {I : Type w} (F : Family K I)
  {χ : ∀ i, HeckeCharacter (F.ext i).E}

theorem localPairs [IsTotallyReal K] {m : ∀ i, InfinitePlace (F.ext i).E → ℕ}
    (hc : ∀ i, Realized (m i) (F.ext i).radical.axis (χ i))
    (hb : ∀ i, ∀ x : Ideles K, (χ i).onIdeles (ideleInclusion x) = 1) :
    Nonempty (∀ v : FinitePlace K, ∀ i, (F.ext i).LocalPair v (χ i)) :=
  ⟨fun v i => ((F.ext i).localPair v (χ i) (hc i) (hb i)).some⟩

variable (v : FinitePlace K) (P : ∀ i, (F.ext i).LocalPair v (χ i))

theorem localPairs_sparse :
    {p : I × Fin 2 | ¬ Unramified ((P p.1).coord p.2)}.Subsingleton := by
  rintro ⟨i, a⟩ hi ⟨j, b⟩ hj
  obtain ⟨rfl, hri⟩ := ((P i).ramified a).mp hi
  obtain ⟨rfl, hrj⟩ := ((P j).ramified b).mp hj
  exact Prod.ext (F.sparse v hri hrj) rfl

variable [Fintype I]

/-- The exceptional set is independent of the weights and of the CM characters. -/
def exceptional : Finset (FinitePlace K) :=
  Finset.univ.biUnion fun i => (F.ext i).ramified

theorem mem_exceptional_iff :
    v ∈ F.exceptional ↔ ∃ i j, ¬ Unramified ((P i).coord j) := by
  simp only [exceptional, Finset.mem_biUnion, Finset.mem_univ, true_and,
    AuxiliaryField.LocalPair.ramified, exists_eq_left]

theorem unramified_outside (h : v ∉ F.exceptional) (i : I) (j : Fin 2) :
    Unramified ((P i).coord j) :=
  by_contradiction fun hj => h ((F.mem_exceptional_iff v P).mpr ⟨i, j, hj⟩)

end Family
end Langlands.Endoscopy.Real.ProductGlobalization.CM
