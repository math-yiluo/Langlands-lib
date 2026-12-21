import Langlands.Ngo.Nonstandard.SplitExtension
import Langlands.Geometry.Perverse.ArithmeticExtensionsProof
import Langlands.Geometry.Perverse.PerverseExtensionsProof
import Langlands.Geometry.Perverse.OpenIntermediateProof
import Langlands.Geometry.Perverse.GenericRankProof
import WeilConjectures.WeilSheaf.TraceTriangleAdditivity
import WeilConjectures.WeilSheaf.ShiftedSheaf

/-! # Arithmetic trace comparison from the perverse grading -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

attribute [local instance 30000] adicDerived

section
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [IsTriangulated C] (t : TStructure C) {A : Type*} [Add A] (χ : C → A)
    (hi : ∀ {X Y : C}, (X ≅ Y) → χ X = χ Y)
    (he : ∀ T : Triangle C, T ∈ distTriang C → χ T.obj₂ = χ T.obj₁ + χ T.obj₃)

include hi he

private theorem trunc_step (K : C) (i : ℤ) :
    χ ((t.truncLE i).obj K) = χ ((t.truncLE (i - 1)).obj K) + χ ((t.truncGELE i i).obj K) := by
  have hf := t.isIso_truncLE_map_truncLEι_app (i - 1) i (by omega) K
  exact (he _ (t.triangleLEGE_distinguished (i - 1) i (by omega) ((t.truncLE i).obj K))).trans
    (congrArg (· + χ ((t.truncGELE i i).obj K))
      (hi (@asIso _ _ _ _ _ hf)))

private theorem additive_eq_trunc (K L : C) (a c : ℤ) [t.IsGE K a] [t.IsGE L c]
    (hp : ∀ i : ℤ, χ ((t.truncGELE i i).obj K) = χ ((t.truncGELE i i).obj L)) (i : ℤ) :
    χ ((t.truncLE i).obj K) = χ ((t.truncLE i).obj L) := by
  by_cases h : i < min a c
  · have hk := (t.isGE_iff_isZero_truncLE_obj i (i+1) rfl K).mp (t.isGE_of_ge K _ a (by omega))
    have hl := (t.isGE_iff_isZero_truncLE_obj i (i+1) rfl L).mp (t.isGE_of_ge L _ c (by omega))
    exact hi (hk.isoZero ≪≫ hl.isoZero.symm)
  rw [trunc_step t χ hi he K i, trunc_step t χ hi he L i,
    additive_eq_trunc K L a c hp (i-1), hp i]
termination_by (i + 1 - min a c).toNat
decreasing_by omega

/-- Compare two bounded objects by adding the successive truncation factors. -/
theorem additive_eq_of_pieces (K L : C) (hK : t.bounded K) (hL : t.bounded L)
    (hp : ∀ i : ℤ, χ ((t.truncGELE i i).obj K) = χ ((t.truncGELE i i).obj L)) : χ K = χ L := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hK
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hL
  have aux := additive_eq_trunc t χ hi he K L a c hp
  have := t.isLE_of_le K b (max b d) (le_max_left _ _)
  have := t.isLE_of_le L d (max b d) (le_max_right _ _)
  exact (hi (asIso ((t.truncLEι (max b d)).app K)).symm).trans
    ((aux _).trans (hi (asIso ((t.truncLEι (max b d)).app L))))

end

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (n : ℕ) (y : X.hom.fieldPoints (FiniteField.galoisExtension k n))

local instance : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
local instance : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
local instance : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

/-- Local trace function of the Weil realization of an arithmetic complex. -/
def arithmeticTrace (K : Db ℓ X.left) : PadicAlgCl ℓ :=
  ((weilRealization k ℓ X).obj K).traceFunction n y

theorem arithmeticTrace_iso {K L : Db ℓ X.left} (e : K ≅ L) :
    arithmeticTrace ℓ X n y K = arithmeticTrace ℓ X n y L :=
  WeilComplex.traceFunction_eq_of_iso ((weilRealization k ℓ X).mapIso e) n y

theorem arithmeticTrace_triangle (T : Triangle (Db ℓ X.left)) (ht : T ∈ distTriang _) :
    arithmeticTrace ℓ X n y T.obj₂ = arithmeticTrace ℓ X n y T.obj₁ + arithmeticTrace ℓ X n y T.obj₃ := by
  obtain ⟨c, hc⟩ := weilRealization_triangulated ℓ X
  exact WeilComplex.traceFunction_eq_add_of_distTriang _ ((weilRealization k ℓ X).map_distinguished T ht) n y

/-- On a shifted perverse object the arithmetic trace only depends on
the semisimplification in the arithmetic heart. -/
theorem arithmeticTrace_shift_of_common (i : ℤ) {K L : Heart ℓ X.left}
    (h : CommonSemisimplification K L) :
    arithmeticTrace ℓ X n y (K.obj⟦i⟧) = arithmeticTrace ℓ X n y (L.obj⟦i⟧) := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  let hX := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  apply h.invariant (fun M => arithmeticTrace ℓ X n y (M.obj⟦i⟧))
  · intro M N e
    exact arithmeticTrace_iso ℓ X n y ((shiftFunctor _ i).mapIso ((heart ℓ X.left).ι.mapIso e))
  · intro S hs
    obtain ⟨δ, hd⟩ := (heart_shortExact_iff ℓ hX S).mp hs
    let T := Triangle.mk S.f.hom S.g.hom δ
    have ht := arithmeticTrace_triangle ℓ X n y (T⟦i⟧) (Triangle.shift_distinguished T hd i)
    exact ht

/-- Degreewise agreement after arithmetic semisimplification gives the
same trace function on the original complexes, over every extension. -/
theorem arithmeticTrace_eq_of_perverse (hX : HasMiddleCut ℓ X.left 0)
    (K L : Db ℓ X.left)
    (h : ∀ i, CommonSemisimplification ((perverseCohomology ℓ X.left hX i).obj K)
      ((perverseCohomology ℓ X.left hX i).obj L)) :
    arithmeticTrace ℓ X n y K = arithmeticTrace ℓ X n y L := by
  obtain ⟨d, hd⟩ := exists_topologicalKrullDim_le X.hom
  let s := middleTStructure ℓ X.left hX
  have hb := middle_bounded ℓ hX d hd
  refine additive_eq_of_pieces s (arithmeticTrace ℓ X n y) (arithmeticTrace_iso ℓ X n y)
    (arithmeticTrace_triangle ℓ X n y) K L (hb K) (hb L) ?_
  intro i
  exact (arithmeticTrace_iso ℓ X n y (gradedPieceIso s K i)).trans
    ((arithmeticTrace_shift_of_common ℓ X n y (-i) (h i)).trans
      (arithmeticTrace_iso ℓ X n y (gradedPieceIso s L i).symm))

end Langlands.Ngo.Nonstandard
