import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

private theorem locallyAcyclic_of_comparison {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (G G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hG : IsZero ((Scheme.pointSmallEtale x).sheafFiber.obj G))
    (hG' : IsZero ((Scheme.pointSmallEtale x).sheafFiber.obj G'))
    (e : ∀ (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω']
      (t : Spec (.of Ω') ⟶ Scheme.strictHenselizationScheme (x ≫ f)),
      Nonempty ((Etale.upperStar AddCommGrpCat.{u + 1}
          (pullback.fst (Etale.localAcyclicityStrictMap f x) t ≫
            Scheme.strictHenselizationStructuralMap x)).obj G ≅
        (Etale.upperStar AddCommGrpCat.{u + 1}
          (pullback.fst (Etale.localAcyclicityStrictMap f x) t ≫
            Scheme.strictHenselizationStructuralMap x)).obj G'))
    (h : Etale.IsLocallyAcyclicAtRelative f x G) :
    Etale.IsLocallyAcyclicAtRelative f x G' := by
  intro Ω' _ _ t
  obtain ⟨h0, hq⟩ := h Ω' t
  obtain ⟨φ⟩ := e Ω' t
  refine ⟨?_, fun q hq0 => ?_⟩
  · have hT := hG.of_iso (asIso (Etale.localAcyclicityAlpha f x t G)).symm
    have hT' := hT.of_iso ((Sheaf.Γ (Etale.localAcyclicityFiber f x t).smallEtaleTopology
      AddCommGrpCat.{u + 1}).mapIso φ).symm
    exact isIso_of_source_target_iso_zero _ hG'.isoZero hT'.isoZero
  · exact (hq q hq0).of_iso
      ((Etale.cohomology AddCommGrpCat.{u + 1} (Etale.localAcyclicityFiber f x t)
        (q : ℤ)).mapIso
        ((DerivedCategory.singleFunctor _ 0).mapIso φ)).symm

theorem locallyAcyclicVanishingCyclesComparison :
    LocallyAcyclicVanishingCyclesComparisonStatement.{u} := by
  intro X S f Ω _ _ x G G' hG hG' e
  exact ⟨locallyAcyclic_of_comparison f x G G' hG hG' e,
    locallyAcyclic_of_comparison f x G' G hG' hG
      (fun Ω' _ _ t => (e Ω' t).map Iso.symm)⟩

end Langlands.AlgebraicGeometry
