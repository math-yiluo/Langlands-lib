import Langlands.Geometry.FormalGroup.FiniteDieudonnePointRing
import Langlands.Geometry.FormalGroup.DieudonneCovectorPairedEntries
import Langlands.Algebra.FullWittCovectorDescent
import Langlands.Algebra.PTorsionHopf.RelativeReducedMonomials
import Mathlib.RingTheory.Finiteness.NilpotentKer

/-! # Finiteness of the coordinate ring of a Dieudonné module -/

noncomputable section

namespace Langlands.FiniteDieudonneModule

open WittCovector DieudonneCovectors Function

universe u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {M : FiniteDieudonneModule p k} {B : Type u} [CommRing B] [Algebra k B] [CharP B p]

local notation "W" => WittVector p k

attribute [local instance] Full.residueModule

/-- Covectors defined over a subalgebra up to an initial entry in a prescribed subspace. -/
def initialExtension (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP B p]
    (S : Subalgebra k B) [CharP S p] (L : Submodule k B) :
    Submodule (WittVector p k) (Full p B) where
  carrier := {x | ∃ (z : Full p S) (a : B), a ∈ L ∧ x = Full.map S.val z + Full.single p k B a}
  zero_mem' := ⟨0,0,L.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨z,a,ha,rfl⟩ ⟨w,b,hb,rfl⟩
    exact ⟨z+w,a+b,L.add_mem ha hb,by rw [map_add, map_add, add_add_add_comm]⟩
  smul_mem' := by
    rintro c x ⟨z,a,ha,rfl⟩
    refine ⟨c • z,c.coeff 0 • a,L.smul_mem _ ha,?_⟩
    rw [smul_add, map_smul, ← map_smul (Full.single p k B)]
    rfl

private theorem initialExtension_mem (S : Subalgebra k B) [CharP S p] (L : Submodule k B)
    (x : Full p B) (h : ∀ i, x.coeff (i+1) ∈ S) (h₀ : x.coeff 0 ∈ L) :
    x ∈ initialExtension p S L := by
  obtain ⟨z,hz⟩ := (Full.mem_range_map_iff S.val Subtype.val_injective
    (Full.verschiebung (k := k) x)).mpr (fun i => ⟨⟨_,h i⟩,rfl⟩)
  refine ⟨zeroLift p z,_,h₀,?_⟩
  have he : Full.map S.val (zeroLift p z) = zeroLift p (Full.map S.val z) := by
    apply Full.ext
    rintro (_|i) <;> rfl
  rw [he,hz,zeroLift_add_single]

theorem vImage_F {n : ℕ} {x : M.X} (hx : x ∈ M.vImage n) : M.F x ∈ M.vImage n := by
  obtain ⟨y,rfl⟩ := (mem_vImage _ _).mp hx
  have h : Function.Commute M.V M.F := fun z => (M.VF z).trans (M.FV z).symm
  exact (mem_vImage _ _).mpr ⟨M.F y,h.iterate_left n y⟩

variable (g : M.points B)

private theorem layer_step [Nontrivial B] (n : ℕ) (S : Subalgebra k B) [Module.Finite k S]
    (hS : ∀ x ∈ M.vImage (n+1), entry g x ∈ S) :
    ∃ T : Subalgebra k B, Module.Finite k T ∧ ∀ x ∈ M.vImage n, entry g x ∈ T := by
  obtain ⟨hN,_⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp M.finiteLength
  obtain ⟨r,y,hy⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (M.vImage n))
  let b := entry g ∘ y
  let L := S.toSubmodule ⊔ Submodule.span k (Set.range b)
  have hy' (i) : y i ∈ M.vImage n := by
    rw [← hy]; exact Submodule.subset_span (Set.mem_range_self _)
  have : CharP S p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have hl (x : M.X) (hx : x ∈ M.vImage n) : entry g x ∈ L := by
    have he : M.vImage n ≤ (initialExtension p S L).comap g.val := by
      rw [← hy]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply initialExtension_mem
      · intro j
        rw [← entry_V_iterate]
        apply hS
        obtain ⟨z,hz⟩ := (mem_vImage _ _).mp (hy' i)
        rw [← hz, ← iterate_add_apply, show j+1+n = n+1+j by omega, iterate_add_apply]
        exact (mem_vImage _ _).mpr ⟨_,rfl⟩
      · exact (le_sup_right : Submodule.span k (Set.range b) ≤ L)
          (Submodule.subset_span (Set.mem_range_self i))
    obtain ⟨z,a,ha,he'⟩ := he hx
    rw [entry, he', initial_add_single, Full.map_coeff]
    exact L.add_mem ((le_sup_left : S.toSubmodule ≤ L) (z.coeff 0).property) ha
  have hp (i) : b i ^ p ∈ L := by
    change entry g (y i) ^ p ∈ L
    rw [← entry_F]
    exact hl _ (vImage_F (hy' i))
  let T := S ⊔ Algebra.adjoin k (Set.range b)
  refine ⟨T,(Langlands.Algebra.PTorsionHopf.finite_relative_adjoin p S b hp).1,fun x hx => ?_⟩
  have hle : L ≤ T.toSubmodule := by
    refine sup_le (show S ≤ T from le_sup_left) (Submodule.span_le.mpr ?_)
    exact fun _ ha => (le_sup_right : Algebra.adjoin k (Set.range b) ≤ T) (Algebra.subset_adjoin ha)
  exact hle (hl x hx)

/-- A point with vanishing late entries is defined over a finite subalgebra. -/
theorem exists_finite_subalgebra [Nontrivial B] (n : ℕ)
    (hn : ∀ x ∈ M.vImage n, entry g x = 0) :
    ∃ S : Subalgebra k B, Module.Finite k S ∧ ∀ x, entry g x ∈ S := by
  suffices ∀ m : ℕ, ∀ T : Subalgebra k B, Module.Finite k T →
      (∀ x ∈ M.vImage m, entry g x ∈ T) →
      ∃ S : Subalgebra k B, Module.Finite k S ∧ ∀ x, entry g x ∈ S by
    apply this n ⊥ (Module.Finite.of_injective (Algebra.botEquiv k B).toLinearMap
      (Algebra.botEquiv k B).injective)
    intro x hx
    rw [hn x hx]; exact Subalgebra.zero_mem _
  intro m
  induction m with
  | zero =>
    intro T ht he
    exact ⟨T,ht,fun x => he _ ((mem_vImage _ _).mpr ⟨x,rfl⟩)⟩
  | succ m ih =>
    intro T ht he
    obtain ⟨S,hs,h⟩ := layer_step g m T he
    exact ih S hs h

variable (M)

/-- The representing algebra of a finite Dieudonné module is finite over the base field. -/
instance pointRingFinite : Module.Finite k M.PointRing := by
  obtain ⟨n,e,h⟩ := M.uniform_tail
  let I := tailIdeal M.universalPoint n
  have hI : IsNilpotent I := ⟨e+1,h _ M.universalPoint⟩
  have hfg : I.FG := by
    obtain ⟨hN,_⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp M.finiteLength
    obtain ⟨s,hs⟩ := IsNoetherian.noetherian (M.vImage n)
    exact Submodule.fg_def.mpr ⟨_,s.finite_toSet.image _,(tailIdeal_eq _ hI hs).symm⟩
  let q := Ideal.Quotient.mkₐ k I
  have hker : RingHom.ker q = I := by ext; exact Ideal.Quotient.eq_zero_iff_mem
  have : Nontrivial (M.PointRing ⧸ I) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro ht
    have he : I^(e+1) = ⊥ := h _ M.universalPoint
    rw [ht, Ideal.top_pow] at he
    exact top_ne_bot he
  have : CharP (M.PointRing ⧸ I) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨S,hS,hs⟩ := exists_finite_subalgebra (M.mapPoint q M.universalPoint) n
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (coeff_mem_tailIdeal M.universalPoint hx 0))
  have ht : ⊤ ≤ S.comap q := by
    rw [← adjoin_coord M]
    apply Algebra.adjoin_le
    rintro _ ⟨x,rfl⟩
    exact hs x
  have : Module.Finite k (M.PointRing ⧸ I) := by
    apply Module.Finite.of_surjective S.val.toLinearMap
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨⟨q x,ht (Algebra.mem_top)⟩,rfl⟩
  apply Module.finite_of_surjective_of_ker_le_nilradical q Ideal.Quotient.mk_surjective
  · rw [hker]; exact hfg.isNilpotent_iff_le_nilradical.mp hI
  · rw [hker]; exact hfg

end Langlands.FiniteDieudonneModule
