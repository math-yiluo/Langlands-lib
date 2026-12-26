import Langlands.Global.NumberFieldAdeleTensorNorm
import Langlands.GroupScheme.Reductive.AlmostAllPlacesQuasiSplitClauseReduction

/-! # Reductive groups over the full adele ring at almost all finite places -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Global NumberField IsDedekindDomain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Evaluation of an adelic group scheme at a finite place. -/
abbrev finiteFibre {F : Type} [Field F] [NumberField F]
    (C : GroupScheme (Spec (CommRingCat.of (Adeles F)))) (v : HeightOneSpectrum (𝓞 F)) :=
  (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom
    (adeleFiniteEvaluation F v).toRingHom))).obj C

/-- Integral reductive models and quasi-splitness of the evaluations outside a finite set. -/
def AdelicReductiveModelStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    (C : GroupScheme (Spec (CommRingCat.of (Adeles F)))), IsReductive C →
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      (∃ M : GroupScheme (Spec (CommRingCat.of (v.adicCompletionIntegers F))),
        IsReductive M ∧ IsRelativeQuasiSplit M ∧
        Nonempty ((GroupScheme.baseChange
          (Spec.algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))).obj M ≅
            finiteFibre C v)) ∧ IsQuasiSplit (finiteFibre C v)

end Langlands.Stabilization.Singular
