import Langlands.Endoscopy.Real.ProductCMFields
import Langlands.Endoscopy.Real.ProductCMNorm
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

/-! # Simultaneous quadratic CM fields for the orthogonal planes -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.AdelicFunctoriality Global.CMHalfWeight ClassFieldTheory.Global
  IsDedekindDomain Filter
open NumberField (IsTotallyReal)
open scoped Global.AdelicFunctoriality.FiniteExtension

universe u v w
variable {K : Type u} [Field K] [NumberField K]

namespace AuxiliaryField

variable (L : AuxiliaryField K)

/-- The finite set of primes below a place with nontrivial ramification index. -/
def ramified : Finset (FinitePlace K) :=
  (eventually_cofinite.mp (eventually_ramificationIdx_eq_one K L.E)).toFinset

theorem notMem_ramified (v : FinitePlace K) : v ∉ L.ramified ↔
    ∀ q : FinitePlace L.E, q.asIdeal.LiesOver v.asIdeal → q.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  simp only [ramified, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not]

theorem notMem_of_split {v : FinitePlace K} (h : L.Split v) : v ∉ L.ramified := by
  apply (L.notMem_ramified v).mpr
  intro q hq
  have hd := h ⟨q, hq⟩
  change Module.finrank (FiniteCompletion K v) (FiniteCompletion L.E q) = 1 at hd
  rw [localDegree_eq] at hd
  exact Nat.eq_one_of_mul_eq_one_right hd

theorem p_mem : L.p ∈ L.ramified := by
  by_contra hp
  let q := placeAbove L.E L.p
  have h := (L.notMem_ramified _).mp hp q.1 q.2
  rw [(L.radical.ramification q).1] at h
  contradiction

end AuxiliaryField

/-- Fields for distinct planes have disjoint sets of ramified base primes. -/
structure Family (K : Type u) [Field K] [NumberField K] (I : Type v) where
  ext : I → AuxiliaryField K
  disjoint : Pairwise fun i j => Disjoint (ext i).ramified (ext j).ramified

namespace Family

variable {I : Type v} (F : Family K I)

theorem sparse (v : FinitePlace K) : {i | v ∈ (F.ext i).ramified}.Subsingleton := by
  intro i hi j hj
  by_contra h
  exact Finset.disjoint_left.mp (F.disjoint h) hi hj

theorem injective : Function.Injective fun i => (F.ext i).p := by
  intro i j h
  apply F.sparse (F.ext i).p (F.ext i).p_mem
  change (F.ext i).p ∈ (F.ext j).ramified
  rw [show (F.ext i).p = (F.ext j).p from h]
  exact (F.ext j).p_mem

variable [IsTotallyReal K]

theorem exists_split (I : Type v) [Finite I] (S : Finset (FinitePlace K)) :
    ∃ F : Family K I, ∀ i v, v ∈ S → (F.ext i).Split v := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨⟨fun i => G.ext (e.symm i), ?_⟩, fun i => hG (e.symm i)⟩
    exact fun _ _ h => G.disjoint (e.symm.injective.ne h)
  | h_empty => exact ⟨⟨PEmpty.elim, fun i => i.elim⟩, fun i => i.elim⟩
  | @h_option J _ ih =>
    obtain ⟨G, hG⟩ := ih
    let R := Finset.univ.biUnion fun i : J => (G.ext i).ramified
    obtain ⟨L, hL⟩ := AuxiliaryField.exists_split (S ∪ R)
    have hd (i : J) : Disjoint L.ramified (G.ext i).ramified := by
      refine Finset.disjoint_left.mpr fun v hv hi => ?_
      exact L.notMem_of_split (hL v (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩))) hv
    refine ⟨⟨fun i => i.elim L G.ext, ?_⟩, ?_⟩
    · rintro (_ | i) (_ | j) h
      · exact (h rfl).elim
      · exact hd j
      · exact (hd i).symm
      · exact G.disjoint (fun e => h (congrArg some e))
    · rintro (_ | i) v hv
      · exact hL v (Finset.mem_union_left _ hv)
      · exact hG i v hv

end Family

abbrev Orthogonal (s : Shape) := {i : s.I // s.kind i = .orthogonal}

variable [IsTotallyReal K] {s : Shape} {D : RealData.{w} s} {P : Problem D}
  {u₀ : InfinitePlace K} {n : ℕ} {T : CentralTests s K}

local instance {E : Type u} [Field E] [NumberField E] (q : FinitePlace E) :
    NeZero (2 : FiniteCompletion E q) := by
  constructor
  simpa only [map_ofNat] using (map_ne_zero (algebraMap E (FiniteCompletion E q))).mpr
    (two_ne_zero : (2 : E) ≠ 0)

/-- A fixed family works for every balanced scale. The character on each
plane restricts to the specified finite central character. -/
theorem Family.globalize (F : Family K (Orthogonal s)) (h : Balanced P u₀ T n)
    (hs : ∀ i : Orthogonal s, T.Signs i.2) :
    ∃ χ : ∀ i, HeckeCharacter (F.ext i).E, ∀ i : Orthogonal s,
      let L := F.ext i
      Realized (exponents P u₀ (places K L.E) n i.1) L.radical.axis (χ i) ∧
      (∀ x : Ideles K, (χ i).onIdeles (ideleInclusion x) = 1) ∧
      (∀ y, (χ i).finiteComponent L.radical.axis.w y =
        T.correction i.2 L.radical.norm (L.radical.axis.plane.ratio y)) ∧
      ∀ z, T.correction i.2 L.radical.norm (T.localization i.2 L.radical.axis.plane (hs i) z) =
        T.finitePart i.1 z := by
  exact Classical.axiomOfChoice fun i =>
    (F.ext i).radical.globalize (F.ext i).torsion_eq_two h i.2 (hs i)

end Langlands.Endoscopy.Real.ProductGlobalization.CM
