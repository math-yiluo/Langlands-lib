import Langlands.Ngo.Nonstandard.MatchedLieIntegrals
import Langlands.Ngo.TwistedCharacteristic
import Langlands.Ngo.TwistedRegularOrbit
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Paired groups and Lie parameters on a formal disc -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Nonstandard
open ToralTwist
universe u v i j y z

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- View the rational point of an adjoint orbit as a generic point of the
integral Lie scheme, using the differential of the model identification. -/
def ReductiveLieOrbit.modelPoint {J : CommGroupScheme (Spec (.of F))} (s : ReductiveLieOrbit J) :
    Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ s.integralLie.X :=
  Over.homMk (s.point.left ≫ (s.model.lieGenericIso s.integralLie s.lie).inv.left ≫
    Limits.pullback.fst _ _) (by
      rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc, ← Category.assoc]
      have h := (s.point ≫ (s.model.lieGenericIso s.integralLie s.lie).inv).w
      change (s.point.left ≫ _) ≫ Limits.pullback.snd _ _ = 𝟙 _ at h
      rw [h]
      exact Category.id_comp (Spec.algebraMap ↥𝒪[F] F))

/-- An integral model given by the common torsor and the action on a split
pinning. Its characteristic map is specified in every frame of that torsor. -/
structure PinnedOrbit {A : BasedDatum.{i,u,y}} {k : Type u} [Field k] [Algebra k ↥𝒪[F]]
    {D : Type v} [Group D] {ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) D} {a : D →* A.datum.Aut}
    (M : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ a) {W : M.Weyl} {c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ M.base.bundle}
    {J : CameralTorus W c} (s : ReductiveLieOrbit J.group) where
  G : GroupScheme (Spec (.of k))
  [affine : IsAffineHom G.X.hom]
  p : SplitPinning G
  e : RootPairing.Equiv p.rootDatum A.datum
  based : p.base.map e = A.base
  β : D →* p.basedRootDatumAut
  action : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (a d).weightEquiv (e.weightEquiv x)
  B : TwistedGroup ρ (((GroupScheme.baseChange (Spec.algebraMap k ↥𝒪[F])).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))
  model : B.bundle ≅ s.model.group
  V : RelativeVector G
  V' : RelativeVector ((GroupScheme.baseChange (Spec.algebraMap k ↥𝒪[F])).obj G)
  U : RelativeVector B.bundle
  differential : U.X ≅ s.integralLie.X
  natural : IsRelativeVectorIso model U s.integralLie differential
  χ : vectorScheme G ⟶ toralBase k p.rootDatum
  split : IsCharacteristicMap p χ
  characteristic : s.integralLie.X ⟶ M.base.bundle
  descent : (B.lieTwist V' U).IsTwistOf M.base
    (relativeCharacteristic V (Spec.algebraMap k ↥𝒪[F]) V' (χ ≫ (toralBaseIso k e).inv))
    (differential.hom ≫ characteristic)
  parameter : s.modelPoint ≫ characteristic = c

end

/-- Data for the nonstandard local comparison, including the integral
parameter and a pinned description of each actual ambient group model. -/
structure LocalPair where
  k : Type u
  [baseField : Field k]
  [finite : Finite k]
  F : Type u
  [field : Field F]
  [valuation : ValuativeRel F]
  [topology : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  [algebra : Algebra k ↥𝒪[F]]
  disc : Nonempty (PowerSeries k ≃ₐ[k] ↥𝒪[F])
  A : BasedDatum.{i,u,y}
  B : BasedDatum.{j,u,z}
  ψ : Isogeny A B
  good : GoodResidueCharacteristic ψ k
  D : Type v
  [group : Group D]
  ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) D
  a : D →* A.datum.Aut
  b : D →* B.datum.Aut
  together : ∀ d, ψ.ActsTogether (a d) (b d)
  M : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ a
  N : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ b
  W : M.Weyl
  V : N.Weyl
  g : M.space.bundle ≅ N.space.bundle
  h : M.base.bundle ≅ N.base.bundle
  paired : IsPairedTwistIso ψ M N g h
  section₀ : Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) ⟶ M.base.bundle
  c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ M.base.bundle
  generic : c.left = Spec.algebraMap ↥𝒪[F] F ≫ section₀.left
  reg : c.left ⁻¹ᵁ M.regular = ⊤
  J : CameralTorus W c
  K : CameralTorus V (c ≫ h.hom)
  s : ReductiveLieOrbit J.group
  t : ReductiveLieOrbit K.group
  left : PinnedOrbit (A := A) M (J := J) s
  right : PinnedOrbit (A := B) N (J := K) t

end Langlands.Ngo.Nonstandard
