import Langlands.Endoscopy.Global.Setting
import Langlands.Endoscopy.Rigid.Global.Characters
import Langlands.Stabilization.Ordinary.EllipticComparison

/-! # The embeddings of algebraic closures in a global endoscopic setting -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open Stabilization.Geometric

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F k : Type} [Field F] [Field k] [Algebra F k] (b : ClosureMap F k)

theorem closureEmbedding_commutes (σ : Gal(AlgebraicClosure k/k)) (x : AlgebraicClosure F) :
    ClosureMap.fieldEmbedding b (id (α := Gal(AlgebraicClosure F/F)) (b.res σ) x) = σ (ClosureMap.fieldEmbedding b x) := by
  have he := congrArg (fun f => f.left) (b.commutes σ)
  change Spec.map (CommRingCat.ofHom (AlgEquiv.toRingEquiv σ).toRingHom) ≫ b.embed.left =
    b.embed.left ≫ Spec.map (CommRingCat.ofHom (AlgEquiv.toRingEquiv (b.res σ)).toRingHom) at he
  rw [← Spec.map_preimage b.embed.left, ← Spec.map_comp, ← Spec.map_comp] at he
  exact congrArg (fun f => CommRingCat.Hom.hom f x) (Spec.map_injective he).symm

variable [NumberField F] (S : Langlands.Endoscopy.Global.Setting F)

/-- Use the geometric localizations of the global group to select the places
over all places of the ground field. -/
def settingEmbeddings : PlaceEmbeddings F (AlgebraicClosure F) where
  infinite w := ClosureMap.fieldEmbedding (S.G.localization (.inl w)).closure
  finite w := ClosureMap.fieldEmbedding (S.G.localization (.inr w)).closure

/-- The local Weil projection in the field used by the rigid gerbe. -/
def settingProjection (v : Place F) : S.Wv v →ₜ* Gal(AlgebraicClosure (Completion v)/Completion v) :=
  match v with
  | .inl w => S.localProjection (.inl w)
  | .inr w => S.localProjection (.inr w)

theorem settingProjection_dense (v : Place F) : DenseRange (settingProjection S v) := by
  cases v with
  | inl w => exact S.localDense (.inl w)
  | inr w => exact S.localDense (.inr w)

theorem settingProjection_commutes (v : Place F) (w : S.Wv v) :
    decomp (settingEmbeddings S) v (settingProjection S v w) = S.projection (S.localization v w) := by
  rw [S.commutes]
  apply (decompositionHom_eq_iff _ _ _).mpr
  intro x
  cases v with
  | inl v => exact closureEmbedding_commutes (S.G.localization (.inl v)).closure _ x
  | inr v => exact closureEmbedding_commutes (S.G.localization (.inr v)).closure _ x

end Langlands.Endoscopy.Rigid.Global
