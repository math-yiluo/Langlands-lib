import Langlands.Endoscopy.LocalDuality.KappaCharacter
import Langlands.Ngo.CameralLattice
import Langlands.GroupScheme.Torus.RelativeFieldComparison

/-! # Local characters for the cameral torus -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme
open Ngo Ngo.ToralTwist Ngo.ToralTwist.CameralTorus
open scoped _root_.CategoryTheory.MonObj

universe u v w z

/-- Covariant action on cocharacters from a root datum action. -/
def cocharacterAction {Γ I X Y : Type*} [Group Γ] [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum I X Y} (m : Γ →* P.Aut) : Representation ℤ Γ Y where
  toFun σ := (m σ).coweightEquiv.symm.toLinearMap
  map_one' := by
    rw [map_one, show (1 : P.Aut).coweightEquiv = LinearEquiv.refl ℤ Y from by ext; rfl]
    rfl
  map_mul' σ τ := by
    rw [map_mul, show (m σ * m τ).coweightEquiv =
      (m σ).coweightEquiv.trans (m τ).coweightEquiv from by ext; rfl]
    rfl

/-- Action on parameters induced by the change of cocharacter coordinates. -/
def changeParameter {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum I X Y} (q : P.Aut) (κ : Multiplicative Y →* ℂˣ) :
    Multiplicative Y →* ℂˣ :=
  κ.comp q.coweightEquiv.symm.toLinearMap.toAddMonoidHom.toMultiplicative

attribute [local instance] finite_weylGroup

/-- The κ-character of the cameral torus in each frame and lift, with the
parameter change for an element of the extended Weyl group. -/
def CameralCharacterStatement : Prop :=
  TorusDualityStatement.{u} → KappaCharacterStatement.{u,z} → CameralLatticeStatement.{u,v,w,z} →
  ∀ {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}
    {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)} {a : D →* P.Aut}
    {A : ToralTwist f ρ a} {W : A.Weyl}
    (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    {r : Spec (CommRingCat.of F) ⟶ S} {c : Over.mk r ⟶ A.base.bundle}
    (J : CameralTorus W c) (s : ρ.F.obj (op ((Over.map r).obj (Over.mk (algebraBaseMap F K)))))
    (x : LiftOver c (Over.mk (algebraBaseMap F K)))
    (π : (K ≃ₐ[F] K) →* P.weylGroup ⋊[weylAction a] D),
    (∀ σ : K ≃ₐ[F] K, ρ.F.map ((Over.map r).map (fieldMap σ)).op s =
      ρ.act s (LocallyConstant.const (Over.mk (algebraBaseMap F K)).left (π σ).right) ∧
      (Over.map r).map (fieldMap σ) ≫ x.val = (W.moveLift s x (π σ)).val) →
    let τ := cocharacterAction ((weylLift a).comp π)
    Nonempty (J.LatticeChart (algebraBaseMap F K) s x) ∧
    ∀ L : J.LatticeChart (algebraBaseMap F K) s x,
      (∃! e : Components τ ≃* (TorusH1 F K J.group →* ℂˣ),
        ∀ κ : fixedDual τ, IsKappaCharacter F K J.group L.cochar κ.val (e (component τ κ))) ∧
      ∀ κ : fixedDual τ, (∃! χ, IsKappaCharacter F K J.group L.cochar κ.val χ) ∧
        ∀ q : P.weylGroup ⋊[weylAction a] D,
          let C := J.LatticeChart (algebraBaseMap F K)
            (ρ.act s (LocallyConstant.const (Over.mk (algebraBaseMap F K)).left q.right))
            (W.moveLift s x q)
          Nonempty C ∧ ∀ (L' : C) χ,
            IsKappaCharacter F K J.group L'.cochar (changeParameter (weylLift a q) κ.val) χ ↔
              IsKappaCharacter F K J.group L.cochar κ.val χ

end Langlands.Endoscopy.LocalDuality
