import Langlands.Endoscopy.Cover.Levi.Baer

/-! # Descent of genuine characters along the disjoint union map -/

noncomputable section
open AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u r s v

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
  (A : CoverDatum F K T I) (B : CoverDatum F K T J) (D : CoverDatum F K T R)
  (e : (I ⊕ J) ≃ R)

/-- The two separate restrictions in Remark 6.4.6. -/
def GenuineOnPair (ρ : A.Pairs B →ₜ* ℂˣ) : Prop :=
  (∀ a, ρ (A.pairSigns B a 1) = (a : ℂˣ)) ∧ ∀ b, ρ (A.pairSigns B 1 b) = (b : ℂˣ)

/-- Multiply a genuine character by the pullback of an ordinary torus character. -/
def twistGenuine (hD : D.IsDoubleCover) (θ : GenuineCharacter D.inl)
    (ξ : Lie.AffinePoints T.toGrp F →ₜ* ℂˣ) : GenuineCharacter D.inl := by
  let p : D.DoubleCover →ₜ* Lie.AffinePoints T.toGrp F :=
    ⟨D.projection, hD.2.2.2.2.2.1.isOpenQuotientMap.continuous⟩
  refine ⟨θ.val * ξ.comp p, fun a => ?_⟩
  change θ.val (D.inl a) * ξ ((D.extension hD).rightHom ((D.extension hD).inl a)) = _
  rw [GroupExtension.rightHom_inl, map_one, mul_one, θ.property]

namespace BaerComparison

variable {A B D e} {hA : A.IsDoubleCover} {hB : B.IsDoubleCover} {hD : D.IsDoubleCover}
  (c : A.BaerComparison B D e hA hB hD)

/-- Product identity evaluated on every pair over the same base. -/
def IsProduct (α : GenuineCharacter A.inl) (β : GenuineCharacter B.inl)
    (θ : GenuineCharacter D.inl) : Prop :=
  ∀ x, θ.val (c.merge x) = α.val x.val.1 * β.val x.val.2

/-- Descent in both directions, ordinary twists, and the ambiguity in the two factors. -/
structure DescentLaws : Prop where
  descent : ∀ ρ, A.GenuineOnPair B ρ ↔
    ∃! θ : GenuineCharacter D.inl, ∀ x, θ.val (c.merge x) = ρ x
  product : ∀ α β, ∃! θ, c.IsProduct α β θ
  twist : ∀ α β θ, c.IsProduct α β θ → ∀ ξ ξB,
    c.IsProduct (A.twistGenuine hA α ξ) (B.twistGenuine hB β ξB) (D.twistGenuine hD θ (ξ * ξB))
  cancel : ∀ α β θ, c.IsProduct α β θ → ∀ ξ,
    c.IsProduct (A.twistGenuine hA α ξ) (B.twistGenuine hB β ξ⁻¹) θ
  ambiguity : ∀ α β θ, c.IsProduct α β θ → ∀ α' β', c.IsProduct α' β' θ ↔
    ∃! ξ, α' = A.twistGenuine hA α ξ ∧ β' = B.twistGenuine hB β ξ⁻¹

/-- Products of genuine and ordinary characters attached to families, and changes of data. -/
structure DataLaws : Prop where
  formulas : A.CharacterFormulas ∧ B.CharacterFormulas ∧ D.CharacterFormulas
  chi : ∀ χ, D.IsChi χ → D.IsContinuous χ →
    let χA := fun i => χ (e (.inl i))
    let χB := fun j => χ (e (.inr j))
    (A.IsChi χA ∧ A.IsContinuous χA) ∧ (B.IsChi χB ∧ B.IsContinuous χB) ∧
    ∀ α β θ, A.HasChiCharacter χA α → B.HasChiCharacter χB β → D.HasChiCharacter χ θ →
      c.IsProduct α β θ
  zeta : ∀ ζ, D.IsZeta ζ → D.IsContinuous ζ →
    let ζA := fun i => ζ (e (.inl i))
    let ζB := fun j => ζ (e (.inr j))
    (A.IsZeta ζA ∧ A.IsContinuous ζA) ∧ (B.IsZeta ζB ∧ B.IsContinuous ζB) ∧
    ∀ ξ ξB ν, A.HasZetaCharacter ζA ξ → B.HasZetaCharacter ζB ξB → D.HasZetaCharacter ζ ν →
      ν = ξ * ξB
  change : ∀ χ χ', D.IsChi χ → D.IsContinuous χ → D.IsChi χ' → D.IsContinuous χ' →
    ∀ θ θ', D.HasChiCharacter χ θ → D.HasChiCharacter χ' θ' →
    ∃ ξ ξB, A.HasZetaCharacter (fun i => (χ' / χ) (e (.inl i))) ξ ∧
      B.HasZetaCharacter (fun j => (χ' / χ) (e (.inr j))) ξB ∧
      θ' = D.twistGenuine hD θ (ξ * ξB)

end BaerComparison
end CoverDatum

/-- Character descent for the signed partition, with an unconditional specialization
for a common splitting field in characteristic zero. -/
def BaerCharacterStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (_ : IsTorus T.toGrp)
    {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
    (A : CoverDatum F K T I) (B : CoverDatum F K T J) (D : CoverDatum F K T R)
    (e : (I ⊕ J) ≃ R), A.IsPartition B D e →
    (∀ (hA : A.IsDoubleCover) (hB : B.IsDoubleCover) (hD : D.IsDoubleCover)
      (c : A.BaerComparison B D e hA hB hD), c.Laws → c.DescentLaws ∧ c.DataLaws) ∧
    (∀ [CharZero F], IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp →
      ∃ (hA : A.IsDoubleCover) (hB : B.IsDoubleCover) (hD : D.IsDoubleCover)
        (c : A.BaerComparison B D e hA hB hD), c.Laws ∧ c.DescentLaws ∧ c.DataLaws)

end Langlands.Endoscopy.Cover
