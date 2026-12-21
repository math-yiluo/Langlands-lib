import Langlands.Endoscopy.Data.LocalizationOut
import Langlands.Stabilization.Conventions.TwistedGroup

/-! # Changing the representative of the twisting class -/

set_option autoImplicit false
namespace Langlands.Stabilization.Conventions

open Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic

universe u v t

/-- The secondary cocycle can be absorbed into the central choice of the endoscopic
representative locally. Global changes of prescription require only local coboundaries. -/
def TwistingCocycleStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (a : W → ComplexGL L.n), IsCocycle L.toMatrixLGroup a →
    (∀ D : EndoscopicDatum L a, ∃ z ∈ center L.toMatrixLGroup,
      ∀ y ∈ D.group, ArthurCentralizes L a (z * (D.s * L.twist⁻¹)) y) ∧
    ∀ (b : W → ComplexGL L.n), IsCocycle L.toMatrixLGroup b →
      (Cohomologous L.toMatrixLGroup a b →
        ∃ e : EndoscopicDatum L a ≃ EndoscopicDatum L b, ∀ D,
          (e D).group = D.group ∧ (e D).s = D.s ∧ (e D).cocycle = D.cocycle ∧
          ∀ E x, (e D).IsEquivalence (e E) x ↔ D.IsEquivalence E x) ∧
      ∀ {ι : Type t} {Wv : ι → Type v} [∀ i, Group (Wv i)] [∀ i, TopologicalSpace (Wv i)]
        (f : ∀ i, Wv i →ₜ* W),
        (∀ i, Cohomologous (L.toMatrixLGroup.weilPullback (f i).toMonoidHom)
          (a ∘ f i) (b ∘ f i)) →
        ∃ e : GlobalEndoscopicDatum L a f ≃ GlobalEndoscopicDatum L b f, ∀ D,
          (e D).datum.group = D.datum.group ∧ (e D).datum.s = D.datum.s ∧
          (e D).cocycle = D.cocycle ∧
          (∀ E x, (e D).IsEquivalence (e E) x ↔ D.IsEquivalence E x) ∧
          ∀ i, ((e D).localize i).group = (D.localize i).group ∧
            ((e D).localize i).s = (D.localize i).s ∧
            ∃ z ∈ center L.toMatrixLGroup, ∀ y ∈ (D.localize i).group,
              ArthurCentralizes (L.weilPullback (f i).toMonoidHom) (b ∘ f i)
                (z * (D.datum.s * L.twist⁻¹)) y

end Langlands.Stabilization.Conventions
