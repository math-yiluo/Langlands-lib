import Langlands.Ngo.Nonstandard.NeutralDescent
import Langlands.CategoryTheory.GroupoidPiProof

/-! # Local factors in the reverse product comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Endoscopy.Nonstandard Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel ToralTwist
universe u v w r i j y z
universe p q s t l m n o

/-- The twisted quotient at a place and the finite set of fixed points
of the neutral kernel used in its normalization. -/
structure PlaceFactor where
  C : Type u
  [cat : Category.{v} C]
  finite : GroupoidCardinality.IsFinite C
  fixed : Type w
  [finite_fixed : Finite fixed]

attribute [local instance] PlaceFactor.cat PlaceFactor.finite_fixed

/-- Local stable mass including the order of the fixed neutral kernel. -/
def PlaceFactor.mass (V : PlaceFactor) : ℂ := (Nat.card V.fixed : ℂ) * stableCard V.finite

section
open GroupoidCardinality

variable {I : Type r} [Fintype I] (V : I → PlaceFactor.{u,v,w})

theorem PlaceFactor.stableCard_pi :
    stableCard (IsFinite.pi fun i => (V i).finite) = ∏ i, stableCard (V i).finite := by
  let a : ∀ i, Weight (V i).C ℂ := fun _ => ⟨fun _ => 1, fun _ => rfl⟩
  have e : Weight.pi a = (⟨fun _ => 1, fun _ => rfl⟩ : Weight (∀ i, (V i).C) ℂ) := by
    simp [Weight.pi, a]
  have h := weightedCard_pi (fun i => (V i).finite) a
  rw [e] at h
  exact h

theorem PlaceFactor.prod_mass :
    ∏ i, (V i).mass = (Nat.card (∀ i, (V i).fixed) : ℂ) *
      stableCard (IsFinite.pi fun i => (V i).finite) := by
  rw [PlaceFactor.stableCard_pi, Nat.card_pi, Nat.cast_prod]
  exact Finset.prod_mul_distrib

end

namespace ReductiveLieOrbit.PicardData
attribute [local instance] fieldΩ valuationΩ algebraΩ extensionΩ actionM PicardPowers.groupC
  picardCommGroup neutralPicardGroup

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {J : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left]
  [LocallyOfFiniteType J.X.hom] {s : ReductiveLieOrbit J} {𝓙 : IntegralModel ↥𝒪[F] F J.toGrp}
  {P : PicardData s 𝓙} (X : P.Extensions)

/-- Use the actual local Picard twist groupoid, before extension of scalars. -/
def Extensions.placeFactor : PlaceFactor where
  C := TwistedGroupoid (picardAut 𝓙 P.Ω P.ρ P.hρ) P.τ P.compatM
  finite := P.finite
  fixed := FixedKernel X.powers.q (picardAut 𝓙 P.Ω P.ρ P.hρ)
  finite_fixed := X.powers.fixed_one

theorem Extensions.placeFactor_mass : X.placeFactor.mass = X.powers.mass 1 Nat.one_pos :=
  (X.powers.mass_one P.finite).symm

end ReductiveLieOrbit.PicardData

open ReductiveLieOrbit.PicardData
attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

/-- Local paired cameral data with Picard models and their neutral kernels. -/
structure PairedPlace where
  F : Type u
  [field : Field F]
  [valuation : ValuativeRel F]
  [topology : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  A : BasedDatum.{i,u,y}
  B : BasedDatum.{j,u,z}
  ψ : Isogeny A B
  k : Type u
  [baseField : Field k]
  S : Scheme.{u}
  f : S ⟶ Spec (CommRingCat.of k)
  D : Type v
  [group : Group D]
  ρ : EtaleRightTorsor S D
  a : D →* A.datum.Aut
  b : D →* B.datum.Aut
  M : ToralTwist f ρ a
  N : ToralTwist f ρ b
  W : M.Weyl
  V : N.Weyl
  g : M.space.bundle ≅ N.space.bundle
  h : M.base.bundle ≅ N.base.bundle
  r : Spec (CommRingCat.of F) ⟶ S
  c : Over.mk r ⟶ M.base.bundle
  J : CameralTorus W c
  K : CameralTorus V (c ≫ h.hom)
  s : ReductiveLieOrbit J.group
  t : ReductiveLieOrbit K.group
  𝓙 : IntegralModel ↥𝒪[F] F J.group.toGrp
  𝓚 : IntegralModel ↥𝒪[F] F K.group.toGrp
  P : ReductiveLieOrbit.PicardData.{u,p,s,l} s 𝓙
  Q : ReductiveLieOrbit.PicardData.{u,q,t,m} t 𝓚
  X : Extensions.{n,u,p,s,l} P
  Y : Extensions.{o,u,q,t,m} Q
  I : BoundedTorusModel J.group
  I' : BoundedTorusModel K.group
  hx : X.HasNeutralKernel I
  hy : Y.HasNeutralKernel I'
  good : GoodResidueCharacteristic ψ k
  together : ∀ d, ψ.ActsTogether (a d) (b d)
  paired : IsPairedTwistIso ψ M N g h
  reg : c.left ⁻¹ᵁ M.regular = ⊤

namespace PairedPlace
attribute [local instance] field valuation topology localField baseField group
variable (p : PairedPlace)

def left : PlaceFactor := p.X.placeFactor

def right : PlaceFactor := p.Y.placeFactor

/-- The stable Lie identity for all matching Haar measures at this place. -/
def Matches : Prop := MatchedLieIntegrals p.ψ p.g p.h p.J p.K p.s p.t

theorem matches_iff : p.Matches ↔ p.left.mass = p.right.mass := by
  rw [left, right, Extensions.placeFactor_mass, Extensions.placeFactor_mass]
  exact matchedLieIntegrals_iff_mass_one p.ψ p.g p.h p.J p.K p.X p.Y p.hx p.hy
    p.good p.together p.paired p.reg

end PairedPlace
end Langlands.Ngo.Nonstandard
