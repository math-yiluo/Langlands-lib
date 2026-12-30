import Langlands.Endoscopy.Cover.ChiDataComparison
import Langlands.GroupTheory.ExtensionPullback

/-! # Evaluation on the internal splitting and composition of torus parameters -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic GroupTheory

universe u w r s l

/-- The character and parameter calculation used in Fintzen–Kaletha, §4.7,
given the Baer product formula and the internally trivialized character. -/
def LeviCharacterCalculationStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {i : T.toGrp ⟶ G}
    {D : CoverDatum F K T ↥(rootFinset K i)} (C : D.TitsSystem), D.IsDoubleCover →
    ∀ {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
      (art : Subgroup W → W → Kˣ) (L : MatrixLGroup W) (p : D.Gauge)
      (f : weilPullback (C.cocycle p) q →ₜ* L.group)
      (χ : splitCharacters F K T → Kˣ → ℂˣ) (θS : GenuineCharacter D.inl)
      (H : D.WeilChoice q) (ξ : TorusLHom q L T), IsChiTwist C q art L p f χ θS H ξ →
    ∀ (M : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ))
      (E : ∀ p, GenuineCharacter D.inl ≃ ParameterClasses (C.cocycle p) q),
      C.IsCorrespondence q art M E →
    ∀ {X : Type r} {Y : Type s} {Z : Type l} [Group X] [Group Y] [Group Z]
      [TopologicalSpace X] [TopologicalSpace Z]
      (U : GroupExtension (rootsOfUnity 2 ℂ) X (Lie.AffinePoints T.toGrp F))
      (V : GroupExtension (rootsOfUnity 2 ℂ) Y (Lie.AffinePoints T.toGrp F))
      (sign : rootsOfUnity 2 ℂ →* Z) (g : Y →* Z)
      (m : Pullback U.rightHom V.rightHom →* D.DoubleCover)
      (α : GenuineCharacter U.inl) (β : GenuineCharacter sign),
      (∀ a, g (V.inl a) = sign a) →
      (∀ y, D.projection (m y) = V.rightHom y.val.2) →
      (∀ y, θS.val (m y) = α.val y.val.1 * β.val (g y.val.2)) →
    ∀ (s : Lie.AffinePoints T.toGrp F →* X) (hs : ∀ x, U.rightHom (s x) = x),
      (∀ x, α.val (s x) = 1) →
    ∀ z : ordinaryCocycles (torusAction F K T) q,
      let lift := fun y : Y => m ⟨(s (V.rightHom y), y), hs (V.rightHom y)⟩
      let evaluates := fun θ : GenuineCharacter D.inl =>
        ∀ y, θ.val (lift y) = M z (V.rightHom y) * β.val (g y)
      (∃! θ, evaluates θ) ∧
      ∀ θ, evaluates θ ↔
        (∀ x, θ.val x = M z (D.projection x) * θS.val x) ∧
        (∀ y, θ.val (m y) = M z (V.rightHom y.val.2) * α.val y.val.1 * β.val (g y.val.2)) ∧
        ∃ ψ : ParameterLift (C.cocycle p) q, E p θ = Quot.mk _ ψ ∧
          ∀ w, (ψ.val w).left = H.chiParameter art p (χ ∘ Subtype.val) w * z.val w ∧
            ξ (weilPoint 1 q (z.val w) w) = f (weilPoint (C.cocycle p) q (ψ.val w).left w)

end Langlands.Endoscopy.Cover
