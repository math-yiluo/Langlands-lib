import Langlands.Endoscopy.Cover.TitsParameter
import Langlands.Endoscopy.Cover.MatrixPosition
import Langlands.Endoscopy.TransferFactor.DualTitsCocycle

/-! # Pinned torus embeddings over the absolute Galois group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open LocalDuality TransferFactor Parameter Generic

universe u

/-- The canonical formula on the absolute Tits label and the section obtained
by removing a parameter cochain on an additional label. The ambient subgroup
`B` allows the endoscopic map to be viewed inside the larger L-group. -/
def AbsoluteEmbeddingStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus T.toGrp)
    (I : Type u) [Fintype I] (P : SplitPairing F K T I) [P.IsReduced] (b : P.Base)
    (W : Type u) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (L : MatrixLGroup W) (B : Subgroup (ComplexGL L.n × W))
    (j : SplitDual F K T →* ComplexGL L.n)
    (x : I → Multiplicative ℂ →* ComplexGL L.n) (s m : W → ComplexGL L.n),
    let τ := torusAction F K T
    let p := (MonoidHom.snd (ComplexGL L.n) W).comp B.subtype
    L.group ≤ B → IsGaloisRootPairing (characterLattice.galoisRepresentation F K T) τ P →
    IsDualSplitting L.group P b j x s → DualTits.SimpleLifts L.group b j x →
    IsLocallyConstant s → IsPinnedLift P b q L j x s m →
    ∀ (J : AnalyticDual τ →* B), Continuous J →
    (∀ z, (J z).val = (j (AnalyticDual.character τ z), 1)) →
    ∀ (t : TwoCocycle τ), HasTitsLabel P b t →
      IsLocallyConstant m ∧ (∀ m', IsPinnedLift P b q L j x s m' → m' = m) ∧
      (∃! g : weilPullback t q →ₜ* B, IsTorusLMap p J g ∧ Function.Injective g ∧
        ∀ w, coveredSection g w = m w * s w) ∧
      ∀ (tx : TwoCocycle τ) (u₀ : ParameterCochain tx q),
        ∃! h : weilPullback (t * tx) q →ₜ* B, IsTorusLMap p J h ∧ Function.Injective h ∧
          ∀ w, coveredSection h w =
            j ((AnalyticDual.character τ (u₀.val w))⁻¹) * (m w * s w)

end Langlands.Endoscopy.Cover
