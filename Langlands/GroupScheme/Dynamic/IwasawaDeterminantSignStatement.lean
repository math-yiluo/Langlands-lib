import Langlands.GroupScheme.Dynamic.AdjointDeterminantLine
import Langlands.GroupScheme.Dynamic.CentralizerAdjointAction
import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterWeights
import Langlands.GroupScheme.IntegralModel.AffineWeilPoints
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.LocalField.ResidueNormalization

/-! # The sign of the adjoint determinant on Iwasawa factors of opposite unipotent points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.GroupScheme.Dynamic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A subgroup `K ⊆ G(F)` and a cocharacter `ν` of `G` are in *integral adjoint position*
when some finite coordinates `cG` of `Lie G` make, simultaneously, every adjoint matrix
`Ad(k)` (`k ∈ K`) and every weight projector of the cocharacter `Ad ∘ ν` of `GL(Lie G)`
integral, i.e. with entries in `𝒪[F]`. -/
def AdjointIntegralPosition {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (K : Subgroup (rationalPoints G)) (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) : Prop :=
  ∃ (N : ℕ) (cG : Lie.FiniteCoordinates G N),
    (∀ k ∈ K, ∀ i j : Fin N,
      ((Lie.adjointRepresentation cG).affineMatrix (CommAlgCat.of (CommRingCat.of F) F)
        (AffineWeil.sectionsCoeffEquiv F G k) : Matrix (Fin N) (Fin N) F) i j ∈ 𝒪[F]) ∧
    ∀ (a : ℤ) (i j : Fin N),
      GeneralLinear.weightProjector (ν ≫ Lie.adjointRepresentation cG) a i j ∈ 𝒪[F]

/-- **Sign of the adjoint determinant on Iwasawa factors.** Let `χ, χ'` be cocharacters of
`G` over a nonarchimedean local field `F`, with `χ'` factoring through the represented
parabolic `P(χ)`, and let `K ⊆ G(F)` be in integral adjoint position with `χ'`. If a point
`n` of the unipotent subgroup `U(χ')(F)` factors as `n = u · x · k` with `u ∈ U(χ)(F)`,
`x ∈ Z(χ)(F)` and `k ∈ K`, then `|det(Ad(x) | Lie U(χ))|_F ≤ 1`. -/
def IwasawaDeterminantSignStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G P Z U : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffineHom U.X.hom] [IsAffine P.X.left] [IsAffine Z.X.left]
    {χ χ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {iP : P ⟶ G} {iZ : Z ⟶ G} {iU : U ⟶ G}
    (_ : (parabolic χ).IsRepresentedBy iP) (hZ : (centralizer χ).IsRepresentedBy iZ)
    (hU : (unipotent χ).IsRepresentedBy iU) {d : ℕ} (c : Lie.FiniteCoordinates U d)
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ P), ν ≫ iP = χ' →
    ∀ K : Subgroup (rationalPoints G), AdjointIntegralPosition K χ' →
    ∀ n ∈ (unipotent χ').rationalPoints, ∀ u ∈ (unipotent χ).rationalPoints,
    ∀ (x : rationalPoints Z), ∀ k ∈ K, n = u * rationalPoints.map iZ x * k →
      LocalField.residueNormalizedAbsoluteValue F
        (rationalCharacterEval ((centralizerAdjointAction hZ hU).determinantCharacter c) x : F)
        ≤ 1

end Langlands.GroupScheme.Dynamic
