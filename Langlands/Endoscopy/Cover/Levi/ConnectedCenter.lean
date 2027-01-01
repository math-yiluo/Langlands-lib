import Langlands.Endoscopy.Cover.Levi.InvariantCharacters
import Langlands.Endoscopy.Cover.Levi.Pushout
import Langlands.Endoscopy.Data.TorusTransport

/-! # The dual of the abelianization as the connected centre -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality

universe u v w r s

/-- Kaletha §6.2 on the actual map of tori, in any presentation of the
algebraic fundamental group by the cocharacter lattice of the maximal torus. -/
def LeviConnectedCenterStatement : Prop :=
  LeviInvariantCharactersStatement.{u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    (S A : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : S.toGrp ⟶ M) (a : M ⟶ A.toGrp),
    IsConnectedReductive M → IsMaximalTorus j → IsLeviAbelianization a →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp →
    ∀ {I : Type v} (P : SplitPairing F K S I), IsSplitPairingOf j P →
    ∀ {N : Type u} [AddCommGroup N] {υ : Representation ℤ (K ≃ₐ[F] K) N}
      (p : Representation.IntertwiningMap (torusAction F K S) υ),
      Function.Surjective p → LinearMap.ker p.toLinearMap = P.corootSpan ℤ →
      let d := leviTorusMap j a
      ∃ f : Representation.IntertwiningMap υ (torusAction F K A),
        Function.Surjective f ∧ LinearMap.ker f.toLinearMap = Submodule.torsion ℤ N ∧
        (∀ y, f (p y) = y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map d) ∧
        ∀ {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)}
          {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
          {X : GroupExtension D E W} (Y : DualExtension υ q X)
          (i : AnalyticDual (torusAction F K S) →* D),
          (∀ z, Y.center z = i (analyticPull p z)) →
          let c := Y.center.comp (analyticPull f)
          Topology.IsEmbedding c ∧
          Set.range c = connectedComponentIn (Subgroup.center D : Set D) 1 ∧
          (∀ z, Y.center (analyticPull f z) = i ((AnalyticDual.character _).symm
            (Data.torusDualMap F K d (AnalyticDual.character _ z)))) ∧
          ∀ (g : E) z, g * X.inl (c z) = X.inl (c (q (X.rightHom g) • z)) * g

end Langlands.Endoscopy.Cover
