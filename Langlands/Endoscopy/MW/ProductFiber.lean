import Langlands.Endoscopy.MW.RationalProducts
import Langlands.Endoscopy.MW.CentralEquivalence
import Langlands.Endoscopy.MW.SplitQuotient

/-! # Multiplicity of joint fixed parameters in a central equivalence class -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Parameter Generic Data

/-- Joint fixed translations modulo ambient central translations which
give a product equivalent to `E` by the Weil-fixed Levi center. -/
def DualSubgroup.productFiber {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} (M : DualSubgroup L) {a : W → ComplexGL L.n}
    (D : EndoscopicDatum M.model a) (z : ComplexGL L.n) (E : EndoscopicDatum L a) :
    Set (M.jointCenter ⧸ M.denominator) :=
  {q | ∃ (v : M.jointCenter) (K : EndoscopicDatum L a),
    QuotientGroup.mk v = q ∧ ProductAt D (v.val * z) K ∧
      ∃ g ∈ M.fixedCenter, E.IsEquivalence K g}

/-- Count the joint fixed representatives in each central equivalence class
of products, with the cocycle held fixed. -/
def ProductFiberStatement : Prop :=
  ∀ {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    (M : DualSubgroup L) {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
    (S : StandardLevi H Γ) (B : LeviCenterChart M S) (t : LeviTwist S),
    B.RespectsTwist t → M.model.toMatrixLGroup.IsReductiveModel →
    (∃ n : ℕ, 0 < n ∧ L.twist ^ n ∈ M.model.dual) →
    ∃ d : Module.End ℝ (S.realSpace ⧸ t.removed),
      (∀ u, d (t.removed.mkQ u) = t.removed.mkQ (u - t.rotate u)) ∧
      ∀ {a : W → ComplexGL L.n}, IsCocycle L.toMatrixLGroup a →
        ∀ (D : EndoscopicDatum M.model a) (z : ComplexGL L.n),
          z ∈ center M.model.toMatrixLGroup → ∀ w ∈ M.fixedCenter,
          ∀ E : EndoscopicDatum L a, ProductAt D (w * z) E →
            (M.productFiber D z E).Nonempty ∧ (M.productFiber D z E).Finite ∧
            (Nat.card (M.productFiber D z E) : ℝ) = |LinearMap.det d| ∧
            ∀ q ∈ M.productFiber D z E, q ∈ M.ellipticClasses D z ↔ E.IsElliptic

end Langlands.Endoscopy.MW
