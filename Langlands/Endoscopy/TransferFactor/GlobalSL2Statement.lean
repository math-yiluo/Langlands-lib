import Langlands.Endoscopy.TransferFactor.AdelicFactor
import Langlands.Endoscopy.Data.SL2CorootRestriction
import Langlands.Stabilization.Elliptic.SL2.Obstruction

/-! # The adelic transfer factor for the quadratic torus of SL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Elliptic
open Langlands.Stabilization.Elliptic.SL2 Langlands.Endoscopy.EllipticSL2
open Langlands.Endoscopy.Data.SL2EllipticTorus

namespace Langlands.Endoscopy.TransferFactor.Global.Quadratic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe w

variable {F : Type} [Field F] [NumberField F] {d : F} [Fact (¬ IsSquare d)]

/-- The identity twist with the trivial lift of each discrepancy. -/
def twist (hG : IsQuasiSplit (group F)) (m : TorusModel d) :
    LiftedTwist F (group F) (group F) where
  reductive := hG.isConnectedReductive
  quasiSplit := hG
  derived := group F
  cover := group F
  derivedInclusion := 𝟙 _
  covering := 𝟙 _
  isCover := m.cover
  ψ := { toFun := fun _ => MulEquiv.refl _, naturality := by intros; rfl }
  u := fun _ => 1
  realizes := by
    intro σ x
    dsimp only [MulEquiv.refl_apply]
    rw [map_one, inv_one, one_mul, mul_one]

/-- The maximal torus of the rational matrix in the elliptic model. -/
def maximal (m : TorusModel d) : Maximal F (group F) :=
  ⟨m.choice.torus, m.inclusion, m.maximal⟩

/-- The torus character obtained from the elliptic matrix datum of the quadratic field. -/
def endoscopicPoint (m : TorusModel d) (τ : Extension d →ₐ[F] AlgebraicClosure F)
    {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* Gal(AlgebraicClosure F/F)) (hq : DenseRange q) :
    Multiplicative (m.choice.lattice (AlgebraicClosure F)) →* ℂˣ :=
  (quadraticMatchedTorus F (Extension d) (AlgebraicClosure F)
    (by apply QuadraticAlgebra.finrank_eq_two) τ q hq m.choice (Iso.refl _)).sT

/-- LS §6.1 on the whole adelic image locus. The invariant is trivial precisely
on classes with a rational representative. The pairing is the normalized sign. -/
def SignStatement : Prop :=
  ∀ (r : RealizationStatement), FirstObstructionStatement → GlobalTorusTateNakayamaStatement →
  ∀ (F : Type) [Field F] [NumberField F] (d : F) [Fact (¬ IsSquare d)]
    (τ : Extension d →ₐ[F] AlgebraicClosure F)
    {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* Gal(AlgebraicClosure F/F)) (hq : DenseRange q),
    Nonempty (TorusModel d) ∧ ∀ (m : TorusModel d) (z : Torus d), z.val.val.im ≠ 0 →
      let a := maximal m
      let p := twist (r F).1 m
      let gamma := extendSection F (group F) F (m.point z)
      (∃ t, a.point t = gamma) ∧
      ∀ t, a.point t = gamma →
        IsAdelicImageAt p a t (extendSection F (group F) (Adeles F) (m.point z)) ∧
        ∀ δ, IsAdelicImageAt p a t δ →
        (∃! y, HasMuT p a t δ y) ∧ (HasMuT p a t δ 1 ↔ MeetsRational δ) ∧
        (∀ v, HasDValueAt p a t δ (endoscopicPoint m τ q hq) v ↔
          v = if MeetsRational δ then 1 else -1) ∧
        ∀ (m₀ : TorusModel d) (z₀ : Torus d), z₀.val.val.im ≠ 0 →
          ∀ t₀, (maximal m₀).point t₀ = extendSection F (group F) F (m₀.point z₀) →
          deltaAt p a t δ (endoscopicPoint m τ q hq)
            (maximal m₀) t₀ (extendSection F (group F) F (m₀.point z₀))
            (endoscopicPoint m₀ τ q hq) = if MeetsRational δ then 1 else -1

end Langlands.Endoscopy.TransferFactor.Global.Quadratic
