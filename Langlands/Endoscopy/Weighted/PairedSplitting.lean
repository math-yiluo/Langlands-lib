import Langlands.Endoscopy.Weighted.LeviSplitting
import Langlands.Endoscopy.Nonstandard.AnnihilatorQuotient
import Langlands.Endoscopy.Nonstandard.RelativeIndex
import Langlands.LinearAlgebra.GMFamilyRootRestriction

/-! # Paired Levi determinants and indices of intersections of fixed centers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily.RootRestriction Nonstandard
open scoped RealInnerProductSpace

universe u v w x y z

section
variable {ι : Type u} [PartialOrder ι] [OrderBot ι]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type w} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

/-- Transport of all entries, including the zeros, under an isometric embedding of flats. -/
theorem LeviSpaces.d_map (D : LeviSpaces ι E) (D' : LeviSpaces ι E') (f : E →ₗᵢ[ℝ] E')
    (hf : ∀ H, D'.flat H = (D.flat H).map f.toLinearMap) (L A B : ι) :
    D'.d L A B = D.d L A B := by
  have h (H : ι) : D'.relative H = mapSub (φ := f) (D.relative H) := by
    rw [LeviSpaces.relative, hf, hf]
    exact mapSub_inf_orthogonal (φ := f) _ _
  unfold LeviSpaces.d
  rw [h, h, h, measureFactor_mapSub]

end

/-- The lattice of relations in the character group of the common dual torus.
`q` realizes these relations modulo the initial Levi in a common comparison group.
Its kernel on each relation lattice is exactly the initial lattice. -/
structure CenterPresentation (ι : Type u) [PartialOrder ι] [OrderBot ι]
    (X : Type x) [AddCommGroup X] (V : Type z) [AddCommGroup V] where
  relations : ι → AddSubgroup X
  mono : Monotone relations
  q : X →+ V
  base : relations ⊥ ≤ q.ker
  faithful : ∀ H, q.ker ⊓ relations H ≤ relations ⊥

namespace CenterPresentation
variable {ι : Type u} [PartialOrder ι] [OrderBot ι]
  {X : Type x} [AddCommGroup X] {V : Type z} [AddCommGroup V] (P : CenterPresentation ι X V)

/-- The complex fixed center cut out by the relations. -/
def center (H : ι) : Subgroup (TorusPoints X) := latticeAnnihilator (P.relations H)

/-- The integral image in the common comparison group. -/
def lattice (H : ι) : AddSubgroup V := (P.relations H).map P.q

theorem center_antitone : Antitone P.center :=
  fun _ _ h _ ht x hx => ht x (P.mono h hx)

theorem lattice_mono : Monotone P.lattice := fun _ _ h => AddSubgroup.map_mono (P.mono h)

@[simp] theorem lattice_bot : P.lattice ⊥ = ⊥ :=
  bot_unique (by
    rintro _ ⟨x, hx, rfl⟩
    exact P.base hx)

theorem center_inf (A B : ι) :
    P.center A ⊓ P.center B = latticeAnnihilator (P.relations A ⊔ P.relations B) := by
  ext χ
  constructor
  · rintro ⟨ha,hb⟩ x hx
    obtain ⟨a,ha',b,hb',hab⟩ := AddSubgroup.mem_sup.mp
      (show x.toAdd ∈ P.relations A ⊔ P.relations B from hx)
    have he : Multiplicative.ofAdd a * Multiplicative.ofAdd b = x :=
      congrArg Multiplicative.ofAdd hab
    rw [← he, map_mul, ha (Multiplicative.ofAdd a) ha', hb (Multiplicative.ofAdd b) hb', one_mul]
  · intro h
    constructor <;> intro x hx <;> apply h x <;> change x.toAdd ∈ P.relations A ⊔ P.relations B
    · exact AddSubgroup.mem_sup_left hx
    · exact AddSubgroup.mem_sup_right hx

/-- Duality turns the finite intersection index into a sum index in `V`. -/
theorem center_index [Module.Free ℤ X] [Module.Finite ℤ X] {L A B : ι} (ha : A ≤ L) (hb : B ≤ L)
    (h : (P.lattice A ⊔ P.lattice B).IsFiniteRelIndex (P.lattice L)) :
    (P.center L).relIndex (P.center A ⊓ P.center B) =
      (P.lattice A ⊔ P.lattice B).relIndex (P.lattice L) := by
  let S := P.relations A ⊔ P.relations B
  have hS : S ≤ P.relations L := sup_le (P.mono ha) (P.mono hb)
  have hk : P.q.ker ⊓ P.relations L ≤ S := (P.faithful L).trans
    ((P.mono (bot_le : ⊥ ≤ A)).trans le_sup_left)
  have hr : (P.lattice A ⊔ P.lattice B).relIndex (P.lattice L) = S.relIndex (P.relations L) := by
    change ((P.relations A).map P.q ⊔ (P.relations B).map P.q).relIndex _ = _
    rw [← AddSubgroup.map_sup, lattice, ← AddSubgroup.relIndex_comap, AddSubgroup.comap_map_eq,
      ← AddSubgroup.inf_relIndex_right, sup_inf_assoc_of_le _ hS, sup_eq_left.mpr hk]
  have hfin : S.IsFiniteRelIndex (P.relations L) := ⟨hr ▸ h.relIndex_ne_zero⟩
  obtain ⟨_, _, _, he, hc⟩ := annihilatorQuotient X S (P.relations L) hS hfin
  rw [center_inf, hr]
  exact he.trans hc

/-- The lattice analogue of a nonzero complementary pair in the relative space. -/
def Complements (L A B : ι) : Prop :=
  Disjoint (P.lattice A) (P.lattice B) ∧
    (P.lattice A ⊔ P.lattice B).IsFiniteRelIndex (P.lattice L)

end CenterPresentation

/-- The paired stable splitting identity for two presentations of fixed centers.
The relative index uses the second lattice first, as in the paired coefficient. -/
def PairedSplittingStatement : Prop :=
  ∀ {ι : Type u} [PartialOrder ι] [OrderBot ι]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {E' : Type w} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (D : LeviSpaces ι E) (D' : LeviSpaces ι E') (f : E →ₗᵢ[ℝ] E'),
    (∀ H, D'.flat H = (D.flat H).map f.toLinearMap) →
    ∀ {X : Type x} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
      {Y : Type y} [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
      {V : Type z} [AddCommGroup V] (P : CenterPresentation ι X V) (Q : CenterPresentation ι Y V),
      (∀ H, (Q.lattice H).Commensurable (P.lattice H)) →
      (∀ L A B, D.d L A B ≠ 0 → P.Complements L A B ∧ Q.Complements L A B) →
      let c := fun H => relativeIndex (Q.lattice H) (P.lattice H)
      ∀ L A B, D.e P.center L A B * (c A : ℝ) * (c B : ℝ) =
        (c L : ℝ) * D'.e Q.center L A B

end Langlands.Endoscopy.Weighted
