import Langlands.Representation.Category.SubrepresentationTransitivity
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Filtration.RepresentationLength
import Langlands.Representation.Exponents.TemperedGeometricLengthBound

/-! # Irreducible subquotients of smooth representations of length at most two -/

namespace Langlands.SmoothRep

open _root_.CategoryTheory

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A subrepresentation of `B` is a subrepresentation of every representation isomorphic to
`B`. -/
theorem IsSubrepresentation.of_iso_right {A B C : SmoothRep.{0, uG, uV} ℂ G}
    (h : IsSubrepresentation A B) (e : B ≅ C) : IsSubrepresentation A C := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f ≫ e.hom, ?_⟩
  rw [hom_comp]
  exact (hom_hom_injective e).comp hf

/-- An intertwiner whose kernel has length zero is injective. -/
private theorem injective_of_repLength_ker_eq_zero {A B : SmoothRep.{0, uG, uV} ℂ G}
    (q : A ⟶ B) (h : repLength (hom q).ker.toRepresentation = 0) :
    Function.Injective (hom q) := by
  have hs : Subsingleton (hom q).ker.toSubmodule := repLength_eq_zero_iff.mp h
  intro x y hxy
  have hmem : x - y ∈ (hom q).ker := by
    change (hom q) (x - y) = 0
    rw [map_sub, hxy, sub_self]
  have h0 := congrArg Subtype.val
    (Subsingleton.elim (⟨x - y, hmem⟩ : (hom q).ker.toSubmodule) ⟨0, (hom q).ker.toSubmodule.zero_mem⟩)
  exact sub_eq_zero.mp h0

/-- The length of the source of a surjective intertwiner is the length of its kernel plus the
length of its target. -/
private theorem repLength_eq_ker_add {A B : SmoothRep.{0, uG, uV} ℂ G}
    (q : A ⟶ B) (hq : Function.Surjective (hom q)) :
    repLength A.representation =
      repLength (hom q).ker.toRepresentation + repLength B.representation := by
  let f : (hom q).ker.toRepresentation.IntertwiningMap A.representation :=
    { toLinearMap := (hom q).ker.toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  refine repLength_eq_add_of_exact f (hom q) (Submodule.injective_subtype _) hq ?_
  change LinearMap.range (hom q).ker.toSubmodule.subtype = LinearMap.ker (hom q).toLinearMap
  rw [Submodule.range_subtype]
  rfl

/-- The length of the target of an injective intertwiner is the length of its source plus the
length of the quotient by its image. -/
private theorem repLength_eq_add_quotient_range {A B : SmoothRep.{0, uG, uV} ℂ G}
    (i : A ⟶ B) (hi : Function.Injective (hom i)) :
    repLength B.representation = repLength A.representation +
      repLength (B.representation.quotient (hom i).range.toSubmodule
        (fun g _ hv => (hom i).range.apply_mem_toSubmodule g hv)) := by
  let p : B.representation.IntertwiningMap (B.representation.quotient
      (hom i).range.toSubmodule (fun g _ hv => (hom i).range.apply_mem_toSubmodule g hv)) :=
    { toLinearMap := (hom i).range.toSubmodule.mkQ
      isIntertwining' := fun _ => rfl }
  refine repLength_eq_add_of_exact (hom i) p hi (Submodule.mkQ_surjective _) ?_
  change LinearMap.range (hom i).toLinearMap = LinearMap.ker (hom i).range.toSubmodule.mkQ
  rw [Submodule.ker_mkQ]
  rfl

/-- **Irreducible subquotients of length at most two.** An irreducible subquotient `B` of a
smooth representation `A` of length at most two is isomorphic to a subrepresentation of `A` or
to a quotient of `A`. Write `B` as a quotient of a subrepresentation `C` of `A`. If the kernel
of `C → B` is zero, `B` is isomorphic to `C`; otherwise `C` has length at least two, hence equal
to the length of `A`, so `C = A` and `B` is a quotient of `A`. -/
theorem isSubrepresentation_or_isQuotient_of_isSubquotient
    {A B : SmoothRep.{0, uG, uV} ℂ G} (hB : B.IsIrreducible) (h : IsSubquotient B A)
    (hA : repLength A.representation ≤ 2) :
    IsSubrepresentation B A ∨ IsQuotient B A := by
  obtain ⟨C, i, q, hi, hq⟩ := isSubquotient_iff_exists.mp h
  have hB1 : repLength B.representation = 1 := repLength_eq_one_iff.mpr hB
  have hCA : repLength C.representation ≤ repLength A.representation :=
    repLength_le_of_injective (hom i) hi
  have hCq := repLength_eq_ker_add q hq
  have hAC := repLength_eq_add_quotient_range i hi
  -- All lengths are finite.
  obtain ⟨a, ha⟩ : ∃ a : ℕ, repLength A.representation = a :=
    ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hA) |>.imp fun _ h => h.symm
  obtain ⟨c, hc⟩ : ∃ c : ℕ, repLength C.representation = c :=
    ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by rw [ha]; exact ENat.natCast_ne_top a) hCA)
      |>.imp fun _ h => h.symm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, repLength (hom q).ker.toRepresentation = k := by
    refine ENat.ne_top_iff_exists.mp ?_ |>.imp fun _ h => h.symm
    intro htop
    rw [htop, top_add] at hCq
    rw [hc] at hCq
    exact ENat.natCast_ne_top c hCq
  obtain ⟨x, hx⟩ : ∃ x : ℕ, repLength (A.representation.quotient (hom i).range.toSubmodule
      (fun g _ hv => (hom i).range.apply_mem_toSubmodule g hv)) = x := by
    refine ENat.ne_top_iff_exists.mp ?_ |>.imp fun _ h => h.symm
    intro htop
    rw [htop, add_top, ha] at hAC
    exact ENat.natCast_ne_top a hAC
  rw [ha] at hA hCA hAC
  rw [hc] at hCA hCq hAC
  rw [hk, hB1] at hCq
  rw [hx] at hAC
  have hA' : a ≤ 2 := by exact_mod_cast hA
  have hCA' : c ≤ a := by exact_mod_cast hCA
  have hCq' : c = k + 1 := by exact_mod_cast hCq
  have hAC' : a = c + x := by exact_mod_cast hAC
  by_cases hk0 : k = 0
  · -- `C → B` is injective, so `B` embeds in `A`.
    left
    have hqi : Function.Injective (hom q) :=
      injective_of_repLength_ker_eq_zero q (by rw [hk, hk0]; rfl)
    let e := (hom q).ofBijective ⟨hqi, hq⟩
    exact ⟨ofHom ((hom i).comp e.symm.toIntertwiningMap), hi.comp e.symm.injective⟩
  · -- `C = A`, so `B` is a quotient of `A`.
    right
    have hx0 : x = 0 := by omega
    have hsub : Subsingleton (A ⧸ (hom i).range.toSubmodule) :=
      repLength_eq_zero_iff.mp (by rw [hx, hx0]; rfl)
    have htop : (hom i).range.toSubmodule = ⊤ := Submodule.Quotient.subsingleton_iff.mp hsub
    have his : Function.Surjective (hom i) := fun y => by
      have hy : y ∈ (hom i).range.toSubmodule := htop ▸ Submodule.mem_top
      exact hy
    let e := (hom i).ofBijective ⟨hi, his⟩
    exact ⟨ofHom ((hom q).comp e.symm.toIntertwiningMap), hq.comp e.symm.surjective⟩

/-- An irreducible subquotient of an irreducible smooth representation is isomorphic to it. -/
theorem nonempty_iso_of_isSubquotient_of_isIrreducible
    {A B : SmoothRep.{0, uG, uV} ℂ G} (hA : A.IsIrreducible) (hB : B.IsIrreducible)
    (h : IsSubquotient B A) : Nonempty (B ≅ A) := by
  have hA1 : repLength A.representation = 1 := repLength_eq_one_iff.mpr hA
  let _ : A.representation.IsIrreducible := hA
  let _ : B.representation.IsIrreducible := hB
  have hBnt : Nontrivial B := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule B.representation).mp hB
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) B.representation.asModule
  rcases isSubrepresentation_or_isQuotient_of_isSubquotient hB h (by rw [hA1]; decide) with
    ⟨f, hf⟩ | ⟨g, hg⟩
  · rcases Representation.IsIrreducible.bijective_or_eq_zero (hom f) with hbij | h0
    · exact ⟨mkIso ((hom f).ofBijective hbij)⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : B)
      exact absurd (hf (by rw [h0]; simp)) hv
  · rcases Representation.IsIrreducible.bijective_or_eq_zero (hom g) with hbij | h0
    · exact ⟨(mkIso ((hom g).ofBijective hbij)).symm⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : B)
      obtain ⟨w, rfl⟩ := hg v
      exact absurd (by rw [h0]; simp) hv

end Langlands.SmoothRep
