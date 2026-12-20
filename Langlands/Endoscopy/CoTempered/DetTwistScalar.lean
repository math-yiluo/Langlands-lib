import Langlands.Endoscopy.CoTempered.FirstWitnessInputs

/-! # Central action of a determinant twist along the base field -/

namespace Langlands.Endoscopy.CoTempered

universe f u g r

/-- On the scalar line of the GL factor the real exponent over the base field
is the determinant twist parameter times the block rank and the field degree. -/
def DetTwistScalarStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : Type u} [Field E] [tE : TopologicalSpace E]
    [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    {G : Type g} [Group G] [TopologicalSpace G] {P : Subgroup G}
    (L : ClassicalLevi E P) (T : LocalFieldData E), T.topology = tE →
    ∀ (ρ ρ₀ : SmoothRep.{0,u,r} ℂ (GeneralLinear L.k E)) (τ : SmoothRep.{0,g,r} ℂ L.H)
      (s : ℝ), ρ₀.IsIrreducible → GeneralLinear.IsSupercuspidal ρ₀.representation →
      IsUnitarizable ρ₀.representation → IsDetTwist T ρ.representation ρ₀.representation s →
      let σ := (Representation.tprod (ρ.representation.comp (MonoidHom.fst _ L.H))
        (τ.representation.comp (MonoidHom.snd (GeneralLinear L.k E) _))).comp L.equiv.toMonoidHom
      ∀ (t : Fˣ) (m : L.M),
        L.equiv m = (GeneralLinear.scalar (Units.map (algebraMap F E : F →* E) t), 1) →
        ∃ z : ℂ, (∀ w, σ m w = z • w) ∧
          ‖z‖ = LocalField.residueNormalizedAbsoluteValue F t ^
            ((Module.finrank F E : ℝ) * L.k * s)

end Langlands.Endoscopy.CoTempered
