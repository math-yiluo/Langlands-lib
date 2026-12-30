import Langlands.Endoscopy.Cover.Levi.Points
import Langlands.Endoscopy.Cover.Levi.Pushout
import Langlands.Endoscopy.Cover.ChiParameter

/-! # The torus and whole-group cases of the Levi cover -/

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality CoveredLGroup
open scoped Classical _root_.CategoryTheory.MonObj

universe u v w r s

/-- Definition 6.4.1 for the identity abelianization and for the empty
relative datum, including the dual extensions over the parameter source. -/
def LeviEndpointsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {R : Type v} [Finite R] (D : CoverDatum F K T R) (P : D.TitsSystem), D.IsDoubleCover →
    ∀ {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (q : W →ₜ* (K ≃ₐ[F] K)) (p : D.Gauge),
    let t := P.cocycle p
    let a := 𝟙 T.toGrp
    (∃! e : D.LeviCover a ≃ₜ* D.DoubleCover,
      (∀ x, e x = D.leviToTorus a x) ∧
      (∀ x, (e.symm x).val = (x, D.projection x)) ∧
      ∀ z, e (D.leviInl a z) = D.inl z) ∧
    (∀ {B : Type r} {E : Type s} [CommGroup B] [Group E]
      [TopologicalSpace B] [TopologicalSpace E] [IsTopologicalGroup B] [IsTopologicalGroup E]
      {S : GroupExtension B E W} (A : DualExtension (torusAction F K T) q S),
      ∃! J : weilPullback t q ≃ₜ* CoveredLGroup A t,
        (∀ z w, J (weilPoint t q z w) = inl A t (A.center z) * lift A t w) ∧
        ∀ y, projection A t (J y) = y.val.2) ∧
    (IsEmpty R →
      t = 1 ∧ (∀ p' σ, D.gaugeChange p p' σ = 1) ∧
      (∀ (H : D.WeilChoice q) art χ w, H.chiParameter art p χ w = 1) ∧
      (∀ {M : GroupScheme (Spec (CommRingCat.of F))} (b : M ⟶ T.toGrp),
        Continuous (leviQuotient b) →
        ∃! e : D.LeviCover b ≃ₜ* (ReductivePoints F M × rootsOfUnity 2 ℂ),
          (∀ x, (e x).1 = D.leviProjection b x) ∧
          (∀ x (y : D.SignedLift), D.leviToTorus b x = D.toCover y → (e x).2 = y.1) ∧
          (∀ z, e (D.leviInl b z) = (1,z)) ∧
          ∀ m, e (D.leviKerLift b m) = (m.val,1)) ∧
      ∀ {B : Type r} {E : Type s} [Group B] [Group E]
        [TopologicalSpace B] [TopologicalSpace E] [IsTopologicalGroup B] [IsTopologicalGroup E]
        {S : GroupExtension B E W} {N : Type u} [AddCommGroup N]
        {υ : Representation ℤ (K ≃ₐ[F] K) N} (A : DualExtension υ q S)
        (f : Representation.IntertwiningMap υ (torusAction F K T)),
        let c := adjointCocycle f t
        c = 1 ∧ ∃! J : CoveredLGroup A c ≃ₜ* E,
          (∀ y, J y = y.val) ∧ (∀ d, J (inl A c d) = S.inl d) ∧
          (∀ w, J (lift A c w) = A.splitting w) ∧
          ∀ y, S.rightHom (J y) = projection A c y)

end Langlands.Endoscopy.Cover
