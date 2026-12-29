import Langlands.Endoscopy.LieGlobal.SupportIsolation
import Langlands.Global.PrincipalAdelesDiscreteProof
import Langlands.BaseChange.WeylDiscriminantTopology

/-! # Arithmetic isolation by characteristic polynomials -/

noncomputable section

open Set hiding diagonal
open Topology
open scoped Classical

namespace Langlands.Endoscopy.LieGlobal

open Global

universe u t b

variable {k : Type u} [Field k] [NumberField k] {n : ℕ}

private theorem finite_rational_preimage {K : Set (Adeles k)} (hK : IsCompact K) :
    (diagonal k ⁻¹' K).Finite := by
  have hd : IsDiscrete (principalAdeles k : Set (Adeles k)) :=
    SetLike.isDiscrete_iff_discreteTopology.mpr (principalAdeles_discreteTopology k)
  have hf := (hK.inter_right (principalAdeles_isClosed k)).finite (hd.mono inter_subset_right)
  have hi : Function.Injective (diagonal k) :=
    NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers k) k
  exact (hf.preimage hi.injOn).subset fun x hx => ⟨hx, x, rfl⟩

private theorem finite_polynomials (D : Fin (n + 1) → Set (Adeles k))
    (hD : ∀ i, IsCompact (D i)) :
    {p : Polynomial k | p.natDegree ≤ n ∧ ∀ i, diagonal k (p.coeff i.val) ∈ D i}.Finite := by
  let c : Polynomial k → Fin (n + 1) → k := fun p i => p.coeff i.val
  apply Set.Finite.of_finite_image (f := c)
  · apply (Set.Finite.pi (fun i => finite_rational_preimage (hD i))).subset
    rintro _ ⟨p, hp, rfl⟩ i _
    exact hp.2 i
  · intro p hp q hq he
    apply (Polynomial.ext_iff_natDegree_le hp.1 hq.1).mpr
    intro i hi
    exact congrFun he ⟨i, Nat.lt_succ_of_le hi⟩

private theorem finite_weight_fiber {E R : Type*} [Field R] (w : E → Fin n → R)
    (hi : Function.Injective w) (p : Polynomial R) :
    {z | p = (Matrix.diagonal (w z)).charpoly}.Finite := by
  apply Set.Finite.of_finite_image (f := w) _ hi.injOn
  apply (Set.Finite.pi (fun _ : Fin n => p.roots.toFinset.finite_toSet)).subset
  rintro _ ⟨z, hz, rfl⟩ i _
  change p = _ at hz
  rw [hz, Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Matrix.charpoly_diagonal]
  apply Polynomial.dvd_iff_isRoot.mp
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

variable {T : InfinitePlace k → Type t} [∀ v, TopologicalSpace (T v)]

private theorem finite_spectral_inter {C : Set (Matrix (Fin n) (Fin n) (FiniteAdeles k))}
    {w : ∀ v, T v → Fin n → InfiniteCompletion k v}
    (hC : IsCompact C) (hw : ∀ v, Continuous (w v)) (hi : ∀ v, Function.Injective (w v))
    {L : Set (∀ v, T v)} (hL : IsCompact L) : (L ∩ spectralSupport C w).Finite := by
  let f (i : Fin (n + 1)) (y : (∀ v, T v) × Matrix (Fin n) (Fin n) (FiniteAdeles k)) :
      Adeles k := ((fun v => (Matrix.diagonal (w v (y.1 v))).charpoly.coeff i.val),
        y.2.charpoly.coeff i.val)
  have hf (i : Fin (n + 1)) : Continuous (f i) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro v
      exact (BaseChange.continuous_matrix_charpoly_coeff i.val).comp
        ((hw v).comp ((continuous_apply v).comp continuous_fst)).matrix_diagonal
    · exact (BaseChange.continuous_matrix_charpoly_coeff i.val).comp continuous_snd
  let D := fun i => f i '' (L ×ˢ C)
  have hD := finite_polynomials D fun i => (hL.prod hC).image (hf i)
  let V (p : Polynomial k) (v : InfinitePlace k) :=
    {z : T v | p.map ((infiniteProjection k v).comp (diagonal k)) =
      (Matrix.diagonal (w v z)).charpoly}
  have hV (p : Polynomial k) : (univ.pi (V p)).Finite :=
    Set.Finite.pi fun v => finite_weight_fiber _ (hi v) _
  apply (hD.biUnion fun p _ => hV p).subset
  rintro z ⟨hz, p, A, hA, hp, hv⟩
  refine mem_biUnion ?_ (show z ∈ univ.pi (V p) from fun v _ => hv v)
  constructor
  · obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace k))
    rw [← Polynomial.natDegree_map ((infiniteProjection k v).comp (diagonal k)), hv,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · intro i
    refine ⟨(z, A), ⟨hz, hA⟩, ?_⟩
    apply Prod.ext
    · funext v
      exact (congrArg (fun q => Polynomial.coeff q i.val) (hv v).symm).trans
        (Polynomial.coeff_map _ _)
    · exact (congrArg (fun q => Polynomial.coeff q i.val) hp.symm).trans
        (Polynomial.coeff_map _ _)

/-- A common product neighborhood isolating the center for every weight system. -/
theorem supportIsolation : SupportIsolationStatement.{u, t, b} := by
  intro k _ _ T _ _ _ B _ n C w hC hw hi
  let S := ⋃ a, spectralSupport (C a) (w a)
  have hfin (L : Set (∀ v, T v)) (hL : IsCompact L) : (L ∩ S).Finite := by
    unfold S
    rw [inter_iUnion]
    exact finite_iUnion fun a => finite_spectral_inter (hC a) (hw a) (hi a) hL
  refine ⟨hfin, ?_⟩
  intro x O hO
  obtain ⟨L, hLx, hLO, hL⟩ := local_compact_nhds hO
  have hnear : L ∩ ((L ∩ S) \ {x})ᶜ ∈ 𝓝 x := by
    apply Filter.inter_mem hLx
    exact (hfin L hL).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  rw [nhds_pi, Filter.mem_pi] at hnear
  obtain ⟨I, _, V, hV, hsub⟩ := hnear
  choose U hxU hUV hUc using fun v => local_compact_nhds (hV v)
  have hU : univ.pi U ⊆ L ∩ ((L ∩ S) \ {x})ᶜ :=
    fun z hz => hsub fun v _ => hUV v (hz v (mem_univ v))
  refine ⟨U, fun v => ⟨hxU v, hUc v⟩, fun z hz => hLO (hU hz).1, ?_⟩
  intro a z hz ha
  by_contra hne
  exact (hU hz).2 ⟨⟨(hU hz).1, mem_iUnion.mpr ⟨a, ha⟩⟩, hne⟩

end Langlands.Endoscopy.LieGlobal

