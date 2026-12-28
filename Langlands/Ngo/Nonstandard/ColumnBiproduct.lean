import Langlands.Ngo.Nonstandard.ColumnChart
import Langlands.Ngo.Nonstandard.SplitResidue
import WeilConjectures.SixFunctors.ProEtale.Adic.SplitCovering

/-! # Finite assembly of the local perverse columns -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ProEtale
open scoped CategoryTheory.Obj ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

section Finite
variable {C : Type*} [Category* C] [Preadditive C]

/-- Extend the biproduct retractions by zero outside a finite set. -/
def columnRetract (K : ℤ → C) (s : Finset ℤ)
    (zero : ∀ i, i ∉ s → IsZero (K i)) [HasBiproduct fun i : s => K i.val] (i : ℤ) :
    Retract (K i) (⨁ fun i : s => K i.val) :=
  let F := fun i : s => K i.val
  if h : i ∈ s then
    ⟨biproduct.ι F ⟨i,h⟩, biproduct.π F ⟨i,h⟩, biproduct.ι_π_self F ⟨i,h⟩⟩
  else ⟨0, 0, (zero i h).eq_of_src _ _⟩

theorem IsColumnSum.of_biproduct (K : ℤ → C) (s : Finset ℤ)
    (zero : ∀ i, i ∉ s → IsZero (K i)) [HasBiproduct fun i : s => K i.val] :
    IsColumnSum (columnRetract K s zero) := by
  let F := fun i : s => K i.val
  refine ⟨?_, s, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · simp only [columnRetract, dite_eq_left hi, dite_eq_left hj]
        exact biproduct.ι_π_ne F (fun h => hij (congrArg Subtype.val h))
      · simp [columnRetract, hj]
    · simp [columnRetract, hi]
  · intro i hi
    simp [columnRetract, hi]
  · rw [Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
    refine Eq.trans (Finset.sum_congr rfl ?_) (biproduct.total (f := F))
    intro i _
    simp only [columnRetract, F, dite_eq_left i.property]

/-- No subobject or quotient on the boundary occurs in the finite sum
when each summand has this property. -/
theorem noBoundary_biproduct {D : Type*} [Category* D] (J : C ⥤ D)
    {ι : Type} [Finite ι] (K : ι → C) [HasBiproduct K] (h : ∀ i, NoBoundary J (K i)) :
    NoBoundary J (⨁ K) := by
  intro Z hZ
  constructor
  · intro f
    apply biproduct.hom_ext
    intro i
    rw [zero_comp]
    exact (h i Z hZ).1 _
  · intro f
    apply biproduct.hom_ext'
    intro i
    rw [comp_zero]
    exact (h i Z hZ).2 _

end Finite

attribute [local instance 30000] adicDerived restrictionAdditive

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y U : Scheme.{u}}

/-- Additivity of restriction and ordinary cohomology reduces lissity
to the finite biproduct of lisse adic sheaves. -/
theorem lisseColumns_biproduct {ι : Type} [Finite ι] (K : ι → Heart ℓ Y) [HasBiproduct K]
    (J : Heart ℓ Y ⥤ Heart ℓ U) [J.Additive] (h : ∀ i, LisseCohomology ℓ (J.obj (K i)).obj) :
    LisseCohomology ℓ (J.obj (⨁ K)).obj := by
  intro m
  let E := adicSheafEquivCondensedMod ℓ U
  let F := J ⋙ (heart ℓ U).ι ⋙ ordinary ℓ U m ⋙ E.inverse
  have : ((heart ℓ U).ι ⋙ ordinary ℓ U m).Additive := by
    constructor
    intro A B f g
    exact (ordinary ℓ U m).map_add (f := f.hom) (g := g.hom)
  have : F.Additive := by
    change (J ⋙ ((heart ℓ U).ι ⋙ ordinary ℓ U m) ⋙ E.inverse).Additive
    infer_instance
  have l (i) : IsAdicLisseSheaf (F.obj (K i)) :=
    isAdicLisseSheaf_inverse_obj_of_isLocallyFree (h i m)
  have hl := (IsAdicLisseSheaf.biproduct l).of_iso (F.mapBiproduct K).symm
  exact IsLocallyFree.of_iso (E.counitIso.app _) hl.isLocallyFree

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    [TopologicalSpace.NoetherianSpace U] {P B : ℤ → Heart ℓ X} {C : Db ℓ X}
    {a : ∀ i, (P i).obj⟦-i⟧ ⟶ C} {b : ∀ i, C ⟶ (P i).obj⟦-i⟧}
    {g : Y ⟶ X} {K : ℤ → Heart ℓ Y} {n : ℤ}

/-- The original perverse sum bounds the degrees of any shifted model
of the pullback of a family of retracts. -/
theorem finite_localColumns (sum : PerverseSum ℓ C P a b) (s : ∀ i, Retract (B i) (P i))
    (δ : ∀ i, (K i).obj⟦n - i⟧ ≅ (pull ℓ g).obj ((B i).obj⟦-i⟧)) :
    ∃ S : Finset ℤ, ∀ i, i ∉ S → IsZero (K i) := by
  obtain ⟨l, r, hz, _⟩ := sum.2.2
  refine ⟨Finset.Icc l r, fun i hi => ?_⟩
  have h : b i = 0 := hz i (fun h => hi (Finset.mem_Icc.mpr h))
  have hp : IsZero ((P i).obj⟦-i⟧) := by
    rw [IsZero.iff_id_eq_zero, ← sum.1 i, h, comp_zero]
  let e := (s i).map ((heart ℓ X).ι ⋙ shiftFunctor (Db ℓ X) (-i))
  have hb : IsZero ((B i).obj⟦-i⟧) := by
    rw [IsZero.iff_id_eq_zero]
    exact e.retract.symm.trans (by rw [hp.eq_of_tgt e.i 0, zero_comp])
  have : (pull ℓ g).Additive := by unfold pull; infer_instance
  have hk : IsZero ((K i).obj⟦n - i⟧) := ((pull ℓ g).map_isZero hb).of_iso (δ i)
  rw [isZero_heart_iff, IsZero.iff_id_eq_zero]
  apply (shiftFunctor (Db ℓ Y) (n - i)).map_injective
  exact hk.eq_of_src _ _

variable [IsLocallyNoetherian U] [CompactSpace U] [IrreducibleSpace U] [IsRegular U]
    {F : Type u} [Field F] {d : ℕ} {k : ℤ} {t : Y}

/-- A common intermediate extension for the local comparison follows
from the individual unshifted columns with lisse restrictions and no
boundary. Their range of degrees comes from the ambient perverse sum. -/
theorem HasLocalColumns.of_summands [HasFiniteBiproducts (Heart ℓ Y)]
    (sum : PerverseSum ℓ C P a b) (s : ∀ i, Retract (B i) (P i))
    (base : U ⟶ Spec (.of F)) (hd : topologicalKrullDim U = (d : ℕ∞))
    {j : U ⟶ Y} [IsOpenImmersion j] {h : PreservesHeart ℓ j}
    {I : Heart ℓ U ⥤ Heart ℓ Y} (ext : IsIntermediateExtension (restrictHeart ℓ j h) I)
    {w : U} (hw : IsGenericPoint w Set.univ) (hj : j w = t)
    (deg : -k + n = -(d : ℤ))
    (cols : ∀ i, ∃ L : Heart ℓ Y, NoBoundary (restrictHeart ℓ j h) L ∧
      LisseCohomology ℓ ((restrictHeart ℓ j h).obj L).obj ∧
      Nonempty (L.obj⟦n - i⟧ ≅ (pull ℓ g).obj ((B i).obj⟦-i⟧))) :
    HasLocalColumns B k g t := by
  choose K noB lisse δ using cols
  obtain ⟨S, zero⟩ := finite_localColumns sum s (fun i => (δ i).some)
  let L := fun i : S => K i.val
  exact ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    F, inferInstance, d, base, hd, j, inferInstance, h, I, ⨁ L, ext,
    noBoundary_biproduct _ L (fun i => noB i.val),
    lisseColumns_biproduct L _ (fun i => lisse i.val), w, hw, hj, n, deg, K,
    columnRetract K S zero, IsColumnSum.of_biproduct K S zero, δ⟩

end Langlands.Ngo.Nonstandard
