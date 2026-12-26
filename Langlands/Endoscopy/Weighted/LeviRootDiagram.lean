import Langlands.Endoscopy.Weighted.OrdinarySplitting
import Langlands.Endoscopy.Weighted.LeviNormalSpan
import Langlands.Endoscopy.Weighted.LeviRegroupingProof

/-! # The logarithmic descent diagram of a Levi root arrangement -/

noncomputable section
open Classical Module
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm BasisRestriction ChamberWeight Unramified
universe e

variable {ι I : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι] [OrderTop ι]
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Integral coordinates for the restrictions of the roots of a Levi row.
The linear map identifies real characters with their Euclidean vectors. -/
structure LeviRootCoordinates (D : LeviSpaces ι E) (I : Type) where
  row : LeviRootRow D ⊤
  joins : ∀ A B, D.flat (A ⊔ B) = D.flat A ⊓ D.flat B
  χ : E → I → ℤ
  vector : (I → ℝ) →ₗ[ℝ] E
  faithful : Function.Injective vector
  restrict : ∀ r ∈ row.R, vector (fun i => (χ r i : ℝ)) = (restrictedRoot (D.flat ⊥) r : E)

namespace LeviRootCoordinates
variable {D : LeviSpaces ι E} (C : LeviRootCoordinates D I)

def vec (α : I → ℤ) := C.vector (fun i => (α i : ℝ))

/-- The distinct nontrivial restrictions. -/
def characters : Finset (I → ℤ) := (C.row.R.image C.χ).erase 0

def roots (B : ι) : Finset (I → ℤ) :=
  C.characters.filter fun α => C.vec α ∈ D.relative B

theorem roots_mono : Monotone C.roots := by
  intro A B h α ha
  obtain ⟨hm, hv⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hm, D.relative_mono h hv⟩

theorem positive {B : ι} (hB : ⊥ < B) : ∃ α ∈ C.roots B, α ≠ 0 := by
  have hL := (mem_leviSpaces_iff C.row.root C.row.levi _).mp (C.row.mem.mpr (le_top : B ≤ ⊤))
  obtain ⟨p, hp⟩ := hL.2
  by_contra! hn
  apply hB.ne
  apply D.injective
  refine le_antisymm ?_ hL.1
  intro z hz
  rw [hp, mem_leviSpaceOf_iff]
  intro r hr hrp
  have hv : C.vec (C.χ r) ∈ D.relative B := by
    rw [vec, C.restrict r hr]
    refine ⟨(restrictedRoot (D.flat ⊥) r).property, ?_⟩
    apply (Submodule.mem_orthogonal' (D.flat B) _).mpr
    intro w hw
    rw [inner_restrictedRoot (hL.1 hw)]
    exact mem_leviSpaceOf_iff.mp (hp ▸ hw) r hr hrp
  have hχ : C.χ r = 0 := by
    by_contra h
    exact h (hn _ (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩, hv⟩))
  rw [← inner_restrictedRoot hz, ← C.restrict r hr, hχ]
  simp only [Pi.zero_apply, Int.cast_zero]
  change ⟪C.vector 0, z⟫ = 0
  rw [map_zero, inner_zero_left]

theorem span_le (B : ι) :
    characterSpan (C.roots B) ≤ (D.relative B).comap C.vector := by
  apply Submodule.span_le.mpr
  rintro _ ⟨α, hα, rfl⟩
  exact (Finset.mem_filter.mp hα).2

theorem disjoint {R L B : ι} (h : D.d R L B ≠ 0) :
    Disjoint (characterSpan (C.roots L)) (characterSpan (C.roots B)) := by
  apply Submodule.disjoint_def.mpr
  intro z hl hb
  apply C.faithful
  rw [map_zero]
  exact Submodule.disjoint_def.mp ((D.d_ne_zero_iff R L B).mp h).2.2.1
    (C.vector z) (C.span_le L hl) (C.span_le B hb)

/-- All strict intermediate Levis and all partners of nonzero determinant,
in the same coordinates and with the determinant of the given spaces. -/
def diagram : LeviDiagram C.characters where
  Ambient := ι
  roots := C.roots
  within _ := Finset.filter_subset _ _
  Term R := {L // ⊥ < L ∧ L ≤ R}
  larger _ L := L.val
  sub _ L := C.roots_mono L.property.2
  positive _ L := C.positive L.property.1
  Partner R L := {B // D.d R L.val B ≠ 0}
  partner _ _ B := B.val
  d R L B := D.d R L.val B.val
  subPartner R L B := C.roots_mono ((D.d_ne_zero_iff R L.val _).mp B.property).2.1
  disjoint _ _ B := C.disjoint B.property

variable {Ω : Type}

/-- Any list of characters of `R` has the required normal spaces in the
interval below `R`. -/
theorem hasFlats (L R : ι) (χ : Ω → I → ℤ) (hχ : ∀ i, χ i ∈ C.roots R) :
    HasFlats D L R (C.vec ∘ χ) := by
  have hx (i : Ω) : C.vec (χ i) ∈ D.relative R := (Finset.mem_filter.mp (hχ i)).2
  refine ⟨hx, ?_⟩
  intro l _
  have h (k) : ∃ r ∈ C.row.R, C.χ r = χ (l k) :=
    Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (hχ (l k))).1).2
  choose r hr he using h
  obtain ⟨U, hu, _⟩ := normalSpan E _ _ C.row.root C.row.levi _ r hr Finset.univ
  have heq : directions (D.flat ⊥) r = (C.vec ∘ χ) ∘ l := by
    funext k
    exact (C.restrict _ (hr k)).symm.trans (congrArg C.vec (he k))
  rw [heq, Finset.coe_univ, Set.image_univ] at hu
  have hm : U.val ∈ (Finset.univ.filter (· ≤ (⊤ : ι))).image D.flat := by
    rw [← C.row.interval]
    exact U.property
  obtain ⟨B, _, hB⟩ := Finset.mem_image.mp hm
  have hspan : D.relative B = Submodule.span ℝ (Set.range ((C.vec ∘ χ) ∘ l)) := by
    rw [LeviSpaces.relative, hB]
    exact hu
  refine ⟨B, ?_, hspan.symm⟩
  have hle : D.relative B ≤ D.relative R := by
    rw [hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hx (l k)
  exact sup_eq_right.mp (D.relative_injective ((D.relative_sup C.joins B R).trans
    (sup_eq_right.mpr hle)))

theorem permitted (B : ι) (χ : Ω → I → ℤ) (hχ : ∀ i, χ i ∈ C.characters)
    (s : Index (D.relative B) (finrank ℝ (D.relative B)) (C.vec ∘ χ)) :
    Permitted (C.roots B) (χ ∘ enumerate s) := by
  let f := (Fintype.equivFinOfCardEq (α := ↥s.val) (by simpa using s.prop.1)).symm
  refine ⟨fun i => Finset.mem_filter.mpr ⟨hχ _, s.prop.2.1 _ (f i).property⟩, ?_⟩
  exact LinearIndependent.of_comp C.vector (s.prop.2.2.comp f f.injective)

/-- The signed basis coefficient with its permitted logarithmic monomials. -/
def coefficient [Fintype Ω] (B : ι) (χ : Ω → I → ℤ) (hχ : ∀ i, χ i ∈ C.characters)
    (c : Ω → ℝ) : BasisSum (C.diagram.roots B) :=
  basisSum (D.relative B) (C.vec ∘ χ) (fun i => c i • C.vec (χ i)) χ _
    (C.permitted B χ hχ)

end LeviRootCoordinates
end Langlands.Endoscopy.Weighted
