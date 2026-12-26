import Langlands.Endoscopy.Weighted.LeviRootDiagram
import Langlands.Endoscopy.Weighted.UnitRealization
import Langlands.Endoscopy.Weighted.BasisRestrictionProof
import Langlands.Endoscopy.Weighted.TwistedRootRestriction

/-! # Weighted descent and its restricted bases from integral root coordinates -/

noncomputable section
open Classical Module Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm BasisRestriction Unramified OrbitalGerm
universe u v e t f g

variable {ι I : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι] [OrderTop ι]
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : LeviSpaces ι E} {C : LeviRootCoordinates D I}

namespace LeviRootCoordinates

/-- A root of a complementary Levi survives projection. -/
theorem projects (C : LeviRootCoordinates D I) {R L B : ι} (h : D.d R L B ≠ 0)
    {α : I → ℤ} (ha : α ∈ C.roots B) : (D.relative L)ᗮ.starProjection (C.vec α) ≠ 0 := by
  intro he
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at he
  have hv := Submodule.disjoint_def.mp ((D.d_ne_zero_iff R L B).mp h).2.2.1 _ he
    (Finset.mem_filter.mp ha).2
  apply (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
  have hz : (fun i => (α i : ℝ)) = 0 := C.faithful (hv.trans (map_zero C.vector).symm)
  funext i
  exact_mod_cast (show (α i : ℝ) = 0 from congrFun hz i)

variable {Ω : Type} [Fintype Ω]

omit [FiniteDimensional ℝ E] in
private theorem smaller {U V : Submodule ℝ E} (h : U ≤ V) (x : Ω → E) (z : Ω → ℂ) :
    onFlat U (fun i : {i // x i ∈ V} => x i) (fun i => z i) = onFlat U x z := by
  let q : {i // x i ∈ V} → Ω := Subtype.val
  unfold onFlat
  rw [show (fun i : {i // x i ∈ V} => x i) = x ∘ q from rfl, groupMoment]
  congr 1
  funext i
  by_cases hi : x i ∈ U
  · let j : {i // x i ∈ V} := ⟨i, h hi⟩
    have he : (Finset.univ.filter fun k => q k = i) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change k.val = j.val ↔ k = j
      rw [Subtype.ext_iff]
    rw [he, Finset.sum_singleton]
    rfl
  · simp only [hi, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k hk
    have he : k.val = i := (Finset.mem_filter.mp hk).2
    simp [q, he, hi]

omit [FiniteDimensional ℝ E] in
private theorem bottom (x : Ω → E) (z : Ω → ℂ) : onFlat ⊥ x z = 1 := by
  simp [onFlat, moment, gramVolume, Matrix.det_isEmpty]

variable [Fintype I]

/-- Ordinary orbital data and an indexed list of root coefficients for each distribution. -/
structure Row (C : LeviRootCoordinates D I) (A : Tests.{u,v}) where
  generators : Set (Dist A)
  target : ι → Tests.{u,v}
  induce : ∀ L, Dist A →ₗ[ℂ] Dist (target L)
  form : ι → Ordinary A
  J : ∀ L, ι → Ordinary (target L)
  unit : ∀ H γ, (J ⊥ H).r (induce ⊥ γ) = (form H).r γ
  IndexSet : Dist A → Type
  [finite : ∀ γ, Fintype (IndexSet γ)]
  root : ∀ γ, IndexSet γ → I → ℤ
  mem : ∀ γ i, root γ i ∈ C.characters
  scale : ∀ γ, IndexSet γ → ℝ

attribute [instance] Row.finite
namespace Row
/-- Expose the ambient type of the diagram for order and finiteness instances. -/
abbrev model (C : LeviRootCoordinates D I) : LeviDiagram C.characters :=
  { C.diagram with Ambient := ι }
variable {A : Tests.{u,v}} (P : Row C A)

/-- Build the weighted deformation data with the signed Gram coefficients. -/
abbrev descent : WeightedDescent A C.characters where
  diagram := model C
  top := (⊤ : ι)
  generators := P.generators
  form := P.form
  target := P.target
  induce := P.induce
  inducedForm H l := P.J l.val H
  coefficient γ B := C.coefficient B (P.root γ) (P.mem γ) (P.scale γ)
  positive _ _ _ l := Nat.pos_of_ne_zero fun h => l.property.1.ne'
    (D.eq_bot_of_relative_eq_bot (Submodule.finrank_eq_zero.mp h))

/-- Use the same Euclidean relative spaces and determinants on the entire interval. -/
abbrev flatData : P.descent.FlatData.{u,v,e} where
  E := E
  D := D
  joins := C.joins
  terms _ := Equiv.refl _
  larger _ _ := rfl
  partners _ _ := Equiv.refl _
  partner _ _ _ := rfl
  determinant _ _ _ := rfl
  J := P.J
  bottom := P.unit
  forms _ _ := rfl

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {shift : Torus F I → Module.End ℂ (Dist A)} {γ : Dist A}
  {L : ι} (Q : WeightedDescent.InducedFamily (W := P.descent) shift γ L)

abbrev InLevi (γ : Dist A) (R : ι) := {i : P.IndexSet γ // C.vec (P.root γ i) ∈ D.relative R}

abbrev chars (γ : Dist A) (R : ι) (i : P.InLevi γ R) := P.root γ i.val

abbrev factors (γ : Dist A) (R : ι) (i : P.InLevi γ R) := P.scale γ i.val

private theorem value_eq (C : LeviRootCoordinates D I) (B : ι) (χ : Ω → I → ℤ)
    (hχ : ∀ i, χ i ∈ C.characters) (c : Ω → ℝ) (a : Torus F I) :
    (C.coefficient B χ hχ c).value a = onFlat (D.relative B) (C.vec ∘ χ) (weight χ c a) :=
  signedBasis E Ω I (D.relative B) (C.vec ∘ χ) c χ (C.roots B) (C.permitted B χ hχ) F a

/-- Filter to the roots of a larger Levi without changing the coefficient. -/
theorem original {B R : ι} (h : B ≤ R) (a : Torus F I) :
    P.descent.coeff γ a B =
    (C.coefficient B (P.chars γ R) (fun i => P.mem γ i.val) (P.factors γ R)).value a := by
  unfold WeightedDescent.coeff
  change (if B = ⊥ then (1 : ℂ) else (C.coefficient B (P.root γ) (P.mem γ) (P.scale γ)).value a) = _
  rw [value_eq, value_eq]
  split
  · rename_i he
    subst B
    rw [D.relative_bot, bottom]
  · exact (smaller (D.relative_mono h) (C.vec ∘ P.root γ) (weight (P.root γ) (P.scale γ) a)).symm

theorem avoid (restrict : ∀ α ∈ C.characters, (D.relative L)ᗮ.starProjection (C.vec α) ≠ 0 →
    ∃ β ∈ Q.roots, ∀ b, eval α (Q.t b) = eval β b) :
    ∀ R B, P.flatData.D.d R L B ≠ 0 → ∀ α ∈ P.descent.diagram.roots B,
      ∃ β ∈ Q.roots, ∀ b, eval α (Q.t b) = eval β b := by
  intro R B hd α ha
  exact restrict α (Finset.mem_filter.mp ha).1 (C.projects hd ha)

/-- Coordinates and scalar factors on the induced side. Zero vectors are allowed. -/
structure Images (R : ι) where
  Ω' : Type
  [finite : Fintype Ω']
  q : P.InLevi γ R → Ω'
  ψ : Ω' → Q.K → ℤ
  vector : (Q.K → ℝ) →ₗ[ℝ] E
  d : Ω' → ℝ
  mem : ∀ j, vector (fun k => (ψ j k : ℝ)) ≠ 0 → ψ j ∈ Q.roots
  project : ∀ i, (D.relative L)ᗮ.starProjection (C.vec (P.chars γ R i)) =
    vector (fun k => (ψ (q i) k : ℝ))
  restrict : ∀ i, vector (fun k => (ψ (q i) k : ℝ)) ≠ 0 → ∀ b,
    eval (P.chars γ R i) (Q.t b) = eval (ψ (q i)) b

attribute [instance] Images.finite

namespace Images
variable {P Q} {R : ι} (T : P.Images Q R)

abbrev y (j : T.Ω') := T.vector (fun k => (T.ψ j k : ℝ))

theorem permitted (s : Index (D.relative R ⊓ (D.relative L)ᗮ)
    (finrank ℝ (D.relative R ⊓ (D.relative L)ᗮ : Submodule ℝ E)) T.y) :
    Permitted Q.roots (T.ψ ∘ enumerate s) := by
  let e := (Fintype.equivFinOfCardEq (α := ↥s.val) (by simpa using s.prop.1)).symm
  have h := s.prop.2.2.comp e e.injective
  exact ⟨fun i => T.mem _ (h.ne_zero i), LinearIndependent.of_comp T.vector h⟩

def induced : BasisSum Q.roots :=
  basisSum (D.relative R ⊓ (D.relative L)ᗮ) T.y (fun j => T.d j • T.y j)
    T.ψ Q.roots T.permitted

variable [CharZero F]

/-- Construct the restricted bases using the twisted induction formula for the vectors. -/
def restricted (h : TwistedRootRestrictionStatement.{t,e,f,g,0})
    (data : CentralizerRootData.{t,e,f,g} F (D.relative L)ᗮ T.q (C.vec ∘ P.chars γ R)
      T.y (P.factors γ R) T.d) : WeightedDescent.RestrictedBases P.flatData Q R T.induced where
  Ω := P.InLevi γ R
  Ω' := T.Ω'
  x := C.vec ∘ P.chars γ R
  y := T.y
  q := T.q
  c := P.factors γ R
  d := T.d
  χ := P.chars γ R
  ψ := T.ψ
  flats := C.hasFlats L R (P.chars γ R) fun i => Finset.mem_filter.mpr ⟨P.mem γ i.val, i.property⟩
  project := T.project
  restrict := T.restrict
  rho := (h D L T.q (C.vec ∘ P.chars γ R) T.y (P.factors γ R) T.d T.project data).1
  original B hd := ⟨C.permitted B (P.chars γ R) (fun i => P.mem γ i.val),
    fun a => P.original ((D.d_ne_zero_iff R L B).mp hd).2.1 a⟩
  induced := ⟨T.permitted, fun _ => rfl⟩

end Images
end Row
end LeviRootCoordinates
end Langlands.Endoscopy.Weighted
