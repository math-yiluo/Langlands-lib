import Langlands.BaseChange.Unitary.PrincipalSeriesCharacterQuotient
import Langlands.Representation.Induction.StructuralProof
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Smooth.FixedVectors.Definitions

/-! # Principal series embeddings detected by individual Jacquet weights -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open CategoryTheory Jacquet.Localization

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [IsTopologicalGroup G] {B : BorelData G} {V : SmoothRep.{0,u,u} ℂ G}
  {χ η : B.UnramifiedCharacter}

/-- The unnormalized Jacquet module has the character quotient corresponding to the
normalized inducing parameter `η`. -/
def HasInducingWeight (B : BorelData G) (V : SmoothRep.{0,u,u} ℂ G)
    (η : B.UnramifiedCharacter) : Prop :=
  HasCharacterQuotient (B.jacquet V).ρ (B.borel.halfModulus * η.toMonoidHom)

/-- Detection of the inducing weight in any Weyl-labelled filtration. -/
theorem hasInducingWeight_iff {S : Set B.W} (hw : B.HasWeylWeights χ V S)
    (hc : ∀ a b : B.borel.M, a * b = b * a) (η : B.UnramifiedCharacter) :
    B.HasInducingWeight V η ↔ ∃ w ∈ S, χ.weylCharacter w = η.toMonoidHom := by
  have hcomm (g t : B.borel.M) : Commute ((B.jacquet V).ρ g) ((B.jacquet V).ρ t) := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul, hc]
  rw [HasInducingWeight, HasCharacterFactors.hasCharacterQuotient_iff
    ((B.hasWeylWeights_iff _ _ _).mp hw) hcomm]
  simp only [mul_right_inj]

/-- Frobenius reciprocity for a fixed character of the torus. -/
theorem isSubrepresentation_iff_hasInducingWeight (hirr : V.IsIrreducible)
    (η : B.UnramifiedCharacter) :
    V.IsSubrepresentation (B.principalSeries η) ↔ B.HasInducingWeight V η := by
  let : V.representation.IsIrreducible := hirr
  let σ := B.trivialRadical.inducingRepresentation η.smoothCharacter.toSmoothRep.representation
  let e := Induction.smoothFrobeniusEquiv B.borel.P V.representation σ V.isSmooth
  let ψ := B.borel.halfModulus * η.toMonoidHom
  have hσ (u : B.borel.U) (m : B.borel.M) (x : ℂ) :
      σ (B.borel.combine u m) x = (ψ m : ℂ) * x := by
    refine Eq.trans (B.trivialRadical.inducingRepresentation_combine
      η.smoothCharacter.toSmoothRep.representation u m x) ?_
    change (((1 : ℂˣ) : ℂ) * (B.borel.halfModulus m : ℂ)) • ((η.toMonoidHom m : ℂ) • x) = _
    rw [Units.val_one, one_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    rfl
  let q := Jacquet.Localization.mk V.representation B.borel.U B.trivialRadical.theta
  have hq := mk_surjective V.representation B.borel.U B.trivialRadical.theta
  constructor
  · rintro ⟨i, hi⟩
    let F := e (SmoothRep.hom i)
    have hF (u : B.borel.U) (m : B.borel.M) (v : V) :
        F (V.representation ((u : G) * m) v) = (ψ m : ℂ) * (show ℂ from F v) := by
      rw [← hσ u]
      exact DFunLike.congr_fun (F.isIntertwining' (B.borel.combine u m)) v
    have hU (u : B.borel.U) (v : V) : F.toLinearMap (V.representation u v) =
        (B.trivialRadical.theta u : ℂ) • F.toLinearMap v := by
      change F (V.representation u v) = ((1 : ℂˣ) : ℂ) • F v
      have he := hF u 1 v
      rw [map_one, Units.val_one, one_mul] at he
      simpa using he
    let f := Jacquet.Localization.lift V.representation B.borel.U B.trivialRadical.theta F.toLinearMap hU
    refine ⟨f, ?_, ?_⟩
    · intro hf
      have hz : F = 0 := by
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro v
        exact DFunLike.congr_fun hf (q v)
      have hi0 := e.map_eq_zero_iff.mp hz
      have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) V.representation.asModule
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      apply hv
      apply hi
      rw [map_zero]
      exact DFunLike.congr_fun hi0 v
    · intro m x
      obtain ⟨v, rfl⟩ := hq x
      change F (V.representation m v) = (ψ m : ℂ) * (show ℂ from F v)
      simpa using hF 1 m v
  · rintro ⟨f, hf, he⟩
    let F := f.comp q
    have hF (u : B.borel.U) (m : B.borel.M) (v : V) :
        F (V.representation (B.borel.combine u m) v) = σ (B.borel.combine u m) (F v) := by
      rw [hσ, B.borel.combine_val, map_mul, Module.End.mul_apply]
      unfold F q
      rw [LinearMap.comp_apply, mk_apply_subgroup]
      change f (((1 : ℂˣ) : ℂ) • ((B.jacquet V).ρ m (q v))) = (ψ m : ℂ) * f (q v)
      rw [Units.val_one, one_smul]
      exact he m (q v)
    let j : Representation.IntertwiningMap (V.representation.comp B.borel.P.subtype) σ :=
      ⟨F, fun p => LinearMap.ext fun v => by
        obtain ⟨⟨u, m⟩, rfl⟩ := B.borel.combine_bijective.surjective p
        exact hF u m v⟩
    have hj : j ≠ 0 := by
      intro hz
      apply hf
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := hq x
      exact DFunLike.congr_fun hz v
    refine ⟨SmoothRep.ofHom (e.symm j), ?_⟩
    exact (Representation.IsIrreducible.injective_or_eq_zero (e.symm j)).resolve_right
      (fun h => hj (e.symm.map_eq_zero_iff.mp h))

/-- The irreducible representation embeds exactly for the parameters in its labelled
Jacquet module. -/
theorem isSubrepresentation_iff_exists_label (hirr : V.IsIrreducible)
    {S : Set B.W} (hw : B.HasWeylWeights χ V S)
    (hc : ∀ a b : B.borel.M, a * b = b * a) (η : B.UnramifiedCharacter) :
    V.IsSubrepresentation (B.principalSeries η) ↔ ∃ w ∈ S, χ.weylCharacter w = η.toMonoidHom :=
  (isSubrepresentation_iff_hasInducingWeight hirr η).trans (hasInducingWeight_iff hw hc η)

/-- In the presence of spherical weight separation, an irreducible representation
with an antidominant inducing weight is the spherical constituent for this parameter. -/
theorem HasInducingWeight.isSphericalConstituent {T : TorusCoordinates B} {R : RootData T}
    (hw : B.HasInducingWeight V η) (hirr : V.IsIrreducible)
    (hc : ∀ a b : B.borel.M, a * b = b * a)
    (hs : SphericalWeightSeparation R) (hη : R.IsAntidominant η) :
    B.IsSphericalConstituent η V := by
  have hsub := ((isSubrepresentation_iff_hasInducingWeight hirr η).mpr hw).isSubquotient
  obtain ⟨W, _, hW, -, -, -, hexcl⟩ := hs η hη
  have hi : Nonempty (V ≅ W) := by
    by_contra! h
    obtain ⟨S, hS, hno⟩ := hexcl V hirr hsub h
    obtain ⟨w, hwS, he⟩ := (hasInducingWeight_iff hS hc η).mp hw
    exact hno S hS w hwS he
  obtain ⟨e⟩ := hi
  exact ⟨hirr, hsub, (fixedVectorsEquiv (SmoothRep.equivOfIso e)
    B.level.subgroup).finrank_eq.trans hW.2.2⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
