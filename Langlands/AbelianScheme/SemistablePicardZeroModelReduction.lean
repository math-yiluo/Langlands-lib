import Langlands.AbelianScheme.PicardOpenSubgroupBaseChange
import Langlands.AbelianScheme.SemistablePicardZeroModelStatement
import Langlands.AbelianScheme.SemistablePicardZeroOpenSubgroupStatement
import Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityProof

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

/-!
# Reduction of the `Pic⁰` model theorem for semistable curves

The theorem `semistablePicardZeroModelReduction` derives
`SemistablePicardZeroModelStatement` (Bosch, Lütkebohmert and Raynaud, *Néron models*, §9.4,
Theorem 1) from `SemistablePicardZeroOpenSubgroupStatement`, using representability of the
Picard functor of a proper scheme over a field
(`Langlands.AlgebraicGeometry.Picard.fieldPicardFunctorRepresentability`, §8.2, Theorem 3).
-/

/-- **Reduction of the `Pic⁰` model theorem for semistable curves** (Bosch, Lütkebohmert and
Raynaud, *Néron models*, §9.4, Theorem 1) to the existence of `Pic⁰_{X/V}` as an open subgroup
of `Pic_{X/V}` represented by a smooth, separated, quasi-compact group scheme with
geometrically connected fibres. -/
def SemistablePicardZeroModelReductionStatement : Prop :=
  SemistablePicardZeroOpenSubgroupStatement.{u} → SemistablePicardZeroModelStatement.{u}

/-- Proof of `SemistablePicardZeroModelReductionStatement`: the open subgroup `G` of
`Pic_{X/V}` is the required group scheme. Its base change to every fibre is an open subgroup
of the Picard scheme of the fibre (`fieldPicardFunctorRepresentability`), smooth and
geometrically connected, hence the identity component of that Picard scheme. -/
theorem semistablePicardZeroModelReduction :
    SemistablePicardZeroModelReductionStatement.{u} := by
  intro h2 V _ _ _ X x hx
  obtain ⟨G, φ, hsm, hsep, hqc, hgc, hφ⟩ := h2 V X x hx
  refine ⟨G, hsm, hsep, hqc, fun k _ t Y y j h => ?_⟩
  have hy : IsProper y := MorphismProperty.of_isPullback (P := @IsProper) h hx.1
  obtain ⟨Q, -, hQlft, ⟨e⟩⟩ :=
    Langlands.AlgebraicGeometry.Picard.fieldPicardFunctorRepresentability k Y y hy
  have hφ' := hφ.baseChange h
  have hopen := isOpenImmersion_picardOpenSubgroupMap (e := e) hφ'
  let i : (CommGroupScheme.baseChange t).obj G ⟶ picardCommGroupScheme y e :=
    Additive.ofMul (picardOpenSubgroupHom hφ')
  have : IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left := hopen
  have : LocallyOfFiniteType (picardCommGroupScheme y e).X.hom := hQlft
  have : Smooth ((CommGroupScheme.baseChange t).obj G).X.hom := by
    change Smooth (pullback.snd G.X.hom t)
    infer_instance
  have : GeometricallyConnected ((CommGroupScheme.baseChange t).obj G).X.hom := by
    change GeometricallyConnected (pullback.snd G.X.hom t)
    infer_instance
  exact ⟨picardCommGroupScheme y e, e, i, isPicardMul_picardCommGroupScheme y e,
    isRelativeIdentityComponent_of_isOpenImmersion _⟩

end Langlands.AbelianScheme
