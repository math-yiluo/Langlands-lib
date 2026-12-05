import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalCorollariesStatement
import Langlands.Global.InfiniteAdeleMatrixChart
import Langlands.Automorphic.SupercuspidalComponentRepresentation

/-! # The Harris–Clozel statements as cases of the simple global correspondence: proof

`harrisClozelSupercuspidalCorollaries` proves `HarrisClozelSupercuspidalCorollariesStatement`:
the Harris division datum is a two-place datum (the infinite places are complex, so the algebra
splits over the infinite adele ring), and the summand of the Harris statement is in the
supercuspidal division class. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Automorphic Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

private local instance corollaryRationalGroup : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance corollaryContinuousGroup : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance corollaryFiniteSmoothGroup :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance corollaryFormsGroup : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance corollaryStableGroup : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
private local instance corollaryRealizationGroup (S : OperatorRealization F n) :
    AddCommGroup S.Space := Submodule.addCommGroup _
private local instance corollaryLocalGroup {p : Langlands.Global.FinitePlace F}
    (π : LocalRealization F n p) : AddCommGroup π.Space := Submodule.addCommGroup _

set_option maxRecDepth 2048 in
set_option maxHeartbeats 64000000 in
/-- **The Harris–Clozel statements from the simple global correspondence.** -/
theorem harrisClozelSupercuspidalCorollaries : HarrisClozelSupercuspidalCorollariesStatement := by
  intro hA hC
  refine ⟨?_, ?_⟩
  · intro E₀ E A _ _ _ _ _ _ _ _ _ _ _ _ _ _ r D S P v χ hχ hSχ b hb
    let : FiniteDimensional E A := D.finite
    let G := divisionGroup (E := E) (A := A)
    change ∀ (hCST : CentralSplitTorusCharacterStatement.{0}) (hDG : IsConnectedReductive G), _
    intro hCST hDG hS hne hdivision hv hw hsplit hP _hsq₁ hsq₂ hsc₁ _hsc₂
    let : Algebra.IsCentral E A := D.central
    let : IsSimpleRing A := D.simple
    exact hA E A r D.central hdivision D.dimension v (Langlands.Global.Harris.conjPlace E v)
      ⟨hne, hv, hw, hsplit, InfiniteAdeleMatrixChart.nonempty_infiniteAdeleRing_tensor_equiv_matrix
        E A (r + 1) D.dimension⟩ hCST hDG S P χ hχ hSχ b hb ⟨hS, hP, hsc₁, hsq₂⟩
  · intro E₀ E A _ _ _ _ _ _ _ _ _ _ _ _ _ _ r D S P v
    let : FiniteDimensional E A := D.finite
    let G := divisionGroup (E := E) (A := A)
    change ∀ (hCST : CentralSplitTorusCharacterStatement.{0}) (hDG : IsConnectedReductive G), _
    intro hCST hDG hne hdivision hv hw hsplit hsc T T' hT hTv hT' he
    obtain ⟨Y, τ, hτ, hdl⟩ := hTv
    let : Algebra.IsCentral E A := D.central
    let : IsSimpleRing A := D.simple
    refine hC E A r D.central hdivision D.dimension v (Langlands.Global.Harris.conjPlace E v)
      ⟨hne, hv, hw, hsplit, InfiniteAdeleMatrixChart.nonempty_infiniteAdeleRing_tensor_equiv_matrix
        E A (r + 1) D.dimension⟩ hCST hDG T T' hT ?_ hT' he
    refine ⟨_, Y, _, τ, ?_, ?_, hdl⟩
    · exact ((LocalRealization.isSupercuspidal_iff_representation _).mp hsc).2
    · exact hτ

end Langlands.Shimura.HarrisClozel
