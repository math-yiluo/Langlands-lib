import Langlands.Representation.Homological.FlagProjective
import Langlands.Representation.Category.ExactInclusion
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-! # Dimension shifting for a bounded complex of flags -/

noncomputable section

open CategoryTheory Finsupp
namespace Langlands.SmoothRep.Flag

universe u v
variable {G α : Type u} [Group G] [TopologicalSpace G] [MulAction G α]
  {R : α → α → Prop} (A : SmoothRep.{0,u,max u v} ℂ G) (H : Action G R)

/-- Cycles in length `n`, computed in the ambient space of list chains. -/
def closedChains (n : ℕ) : Subrepresentation (term.{u,v} A H n).representation where
  toSubmodule := LinearMap.ker (d.comp (level A H n).toSubmodule.subtype)
  apply_mem_toSubmodule g := by
    intro c hc
    change d c.val = 0 at hc
    change d (push (List.map (g • ·)) (A.representation g) c.val) = 0
    rw [d_push, hc, map_zero]

abbrev cycles (n : ℕ) := subrepresentation (term.{u,v} A H n) (closedChains A H n)

def boundary (n : ℕ) : term.{u,v} A H (n + 1) ⟶ cycles.{u,v} A H n := by
  let f : term.{u,v} A H (n + 1) →ₗ[ℂ] term.{u,v} A H n :=
    (d.comp (level A H (n + 1)).toSubmodule.subtype).codRestrict
      (level A H n).toSubmodule (fun z => On.strict_d (R := R) (n := n)
        (c := (z.val : Chain α A)) z.property)
  refine ofHom ⟨f.codRestrict (closedChains A H n).toSubmodule (fun z => dd z.val), ?_⟩
  intro g
  apply LinearMap.ext
  intro z
  exact Subtype.ext (Subtype.ext (d_push (g • ·) (A.representation g) z.val))

/-- The complex formed by inclusion and the boundary with codomain restricted to cycles. -/
def sequence (n : ℕ) : ShortComplex (SmoothRep.{0,u,max u v} ℂ G) :=
  ShortComplex.mk (subtype _ (closedChains A H (n + 1))) (boundary A H n) (by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    exact Subtype.ext (Subtype.ext z.property))

theorem sequence_exact (n : ℕ) : (sequence A H n).Exact := by
  apply ((sequence A H n).exact_map_iff_of_faithful
    (toRep ⋙ forget₂ (Rep.{max u v} ℂ G) (ModuleCat.{max u v} ℂ))).mp
  apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
  apply Submodule.ext
  intro z
  change (∃ y : cycles.{u,v} A H (n + 1), y.val = z) ↔ hom (boundary A H n) z = 0
  constructor
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (Subtype.ext y.property)
  · intro hz
    exact ⟨⟨z, congrArg (fun y : cycles.{u,v} A H n => (y.val.val : Chain α A)) hz⟩, rfl⟩

/-- The augmentation object is the given coefficient representation. -/
def emptyFlag : A ⟶ cycles.{u,v} A H 0 := by
  have he : Strict R 0 [] := ⟨⟨by simp, rfl⟩, List.nodup_nil⟩
  refine ofHom ⟨(put A H he).codRestrict (closedChains A H 0).toSubmodule
    (fun v => d_nil v), ?_⟩
  intro g
  exact LinearMap.ext fun v => Subtype.ext (put_smul A H g he v).symm

theorem emptyFlag_isIso : IsIso (emptyFlag A H) := by
  have : Mono (emptyFlag A H) := by
    apply (mono_iff_injective _).mpr
    intro x y e
    have he : single ([] : List α) x = single [] y := congrArg
      (fun z : cycles.{u,v} A H 0 => (z.val.val : Chain α A)) e
    exact single_injective _ he
  have : Epi (emptyFlag A H) := by
    apply (epi_iff_surjective _).mpr
    intro z
    refine ⟨z.val.val [], Subtype.ext (Subtype.ext ?_)⟩
    change single [] (z.val.val []) = (z.val.val : Chain α A)
    ext l
    cases l with
    | nil => simp
    | cons x l =>
      have h : On (Strict R 0) (z.val.val : Chain α A) := z.val.property
      have hn : x :: l ∉ z.val.val.support := fun hl => Nat.succ_ne_zero _ (h _ hl).1.2
      rw [notMem_support_iff.mp hn, single_eq_of_ne (by simp)]
  exact isIso_of_mono_of_epi _

variable [SemilatticeSup α] [Nonempty α] {δ : α → α} (hδ : Shrink δ)
  (D : Action G (Near δ))

include hδ in
theorem shortExact (n : ℕ) : (sequence A D n).ShortExact where
  exact := sequence_exact A D n
  mono_f := (mono_iff_injective _).mpr (subtype_injective _ _)
  epi_g := by
    apply (epi_iff_surjective _).mpr
    intro z
    obtain ⟨b, hb, e⟩ := hδ.exact (n := n) (c := (z.val.val : Chain α A)) z.val.property z.property
    exact ⟨⟨b, hb⟩, Subtype.ext (Subtype.ext e)⟩

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]

include hδ D in
/-- Any common bound on the cardinalities of strict flags bounds the ambient
projective dimension for arbitrary smooth complex coefficients. -/
theorem dimension (b : ℕ) (hb : ∀ l : List α, l.Pairwise (Near δ) → l.Nodup → l.length ≤ b) :
    HasProjectiveDimensionLE A b := by
  have aux (i n : ℕ) (hi : b < n + i) : HasProjectiveDimensionLT (cycles.{u,v} A D n) i := by
    induction i generalizing n with
    | zero =>
      apply (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
      rw [Limits.IsZero.iff_id_eq_zero]
      apply ObjectProperty.hom_ext
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      apply Subtype.ext
      change (z.val.val : Chain α A) = 0
      have hz : On (Strict (Near δ) n) (z.val.val : Chain α A) := z.val.property
      ext l
      apply notMem_support_iff.mp
      intro hl
      have h := hz _ hl
      exact Nat.not_le_of_lt hi (by simpa [h.1.2] using hb l h.1.1 h.2)
    | succ i ih =>
      have := projective_term A D n
      exact (shortExact A hδ D n).hasProjectiveDimensionLT_X₃ i
        (ih (n + 1) (by omega)) (hasProjectiveDimensionLT_of_ge (term.{u,v} A D (n + 1))
          1 (i + 1) (by omega))
  have := aux (b + 1) 0 (by omega)
  have := emptyFlag_isIso A D
  exact hasProjectiveDimensionLT_of_iso (asIso (emptyFlag A D)).symm (b + 1)

end Langlands.SmoothRep.Flag
