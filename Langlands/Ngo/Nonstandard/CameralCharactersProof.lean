import Langlands.Ngo.Nonstandard.CameralCharacters
import Langlands.Ngo.CameralLatticeProof
import Langlands.Ngo.PointedMonodromyProof
import Langlands.Ngo.Nonstandard.PairedUnitsProof
import Langlands.Ngo.Nonstandard.ToralDescentProof
import Langlands.Ngo.Nonstandard.WeylComparisonProof
import Langlands.Ngo.Nonstandard.PairedPointedMonodromyProof
import Langlands.Ngo.Nonstandard.MonodromyToriProof

/-! # The Galois actions in simultaneous cameral charts -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

open ToralTwist

/-- A regular point admits simultaneous charts. In every such pair the rational
character pullback intertwines the two absolute Galois actions. -/
theorem cameralCharacters {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
    {F : Type u} [Field F] {r : Spec (CommRingCat.of F) ⟶ S} (c : Over.mk r ⟶ M.base.bundle)
    (J : CameralTorus W c) (K : CameralTorus V (c ≫ h.hom)) :
    CameralCharactersStatement ψ g h c J K := by
  intro hk hab hgh hc
  obtain ⟨h₁, h₂, _⟩ := pairedUnits ψ k k hk
  constructor
  · have sq := ((toralDescent ψ M N h₁ h₂ hab).2 g h hgh).1
    obtain ⟨⟨s⟩, ⟨x, hx⟩, _⟩ := pointedOrbit A.base W (algebraBaseMap F (SeparableClosure F) ≫ r)
      (geometricProjection r (SeparableClosure F) ≫ c) hk.2.1 (M.regular_comp hc _)
    let y : LiftOver c (Over.mk (algebraBaseMap F (SeparableClosure F))) := ⟨x, hx⟩
    obtain ⟨L⟩ := cameralLattice J (algebraBaseMap F (SeparableClosure F)) s y
    obtain ⟨L'⟩ := cameralLattice K (algebraBaseMap F (SeparableClosure F)) s
      (cameralLiftEquiv M N g h c sq _ y)
    exact ⟨pairedChartsOfLift g h sq J K s y L L'⟩
  · intro C
    obtain ⟨π, hπ, _⟩ := pointedMonodromy A.base W r c (SeparableClosure F) hk.2.1 hc
      C.point.frame C.point.lift C.first
    obtain ⟨e, he, _⟩ := weylComparison ψ
    obtain ⟨E, hE, _⟩ := (weylMonodromy ψ a b e hab he).2
    have coords : ∀ q, (E q).left = e q.left ∧ (E q).right = q.right :=
      fun q => ⟨(hE q).1, (hE q).2.1⟩
    have hπ' := pairedPointedMonodromy ψ e W V g h E h₂ he hgh coords r
      C.point.frame C.point.lift π hπ
    exact monodromyTori ψ a b e C.left.char C.right.char hab he π (E.toMonoidHom.comp π)
      (chartAt_monodromy C.left hπ) (chartAt_monodromy C.right hπ') (fun σ => coords (π σ))

end Langlands.Ngo.Nonstandard
