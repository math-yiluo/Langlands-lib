import Langlands.Endoscopy.Weighted.MatchedLieTransport

/-! # Restriction of the matched character in geometric dual coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GeometricLie RationalLie Nonstandard Principal StableOrbit LieOrbitFactor LieTorusTwist
open LocalDuality TwistedConjugacy Multiplicative
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace ClassPairing

variable {Γ A W B : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup A]
  [MulDistribMulAction Γ A] [Group W] [TopologicalSpace W] [CommGroup B]
  {a : W →* MulAut B} {S : Subgroup B}
  (h : ∀ b, (∀ w, a w b = b) → b ∈ S) (β : S →* LocallyConstantH1 Γ A →* ℂˣ)

theorem pair_cycle {x : (Γ → A) × PUnit.{1}} {y : (W → PUnit.{1}) × B}
    (hx : (torusClasses Γ A).IsCycle x) (hy : (TorusComplex.points a).IsCycle y) :
    (pairing h β).pair x y = β (dualPoint h hy) (cohomology hx) := by
  classical
  change (if u : (torusClasses Γ A).IsCycle x then
    if v : (TorusComplex.points a).IsCycle y then β (dualPoint h v) (cohomology u)
    else 1 else 1) = _
  rw [dite_eq_left hx, dite_eq_left hy]

end ClassPairing

namespace Unramified.MatchedExpansion

universe u v w e l s

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {n : ℕ} {I₀ : Fin n → Type s} {P : InducedRegular.{u,v,w,0,e,l} F}
  {j : P.L.rows.regular} {S : SurvivingClasses P j I₀} {y : Fin n}
  {A : SCRefinement.{u,0,s} P.R.G (I₀ y)} {h : A.incl.range ≤ P.M}
  (B : MatchedExpansion S y A h)
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (D : PinnedLieTarget M X T₀)
  (τ : Transport B.E.orbit D.orbit)

/-- Read the two dual tori of the character diagram on geometric
    cocharacters. The pairing condition uses the cup product on the
    source torus and is independent of the endoscopic parameter. -/
structure DualCoordinates where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  source : OrbitTorus F (SeparableClosure F) B.E.A T
  f : T ⟶ T₀
  realizes : source.Realizes τ f
  dual : B.Nᵣ ≃* geometricDual F (SeparableClosure F) T
  lifts : ∀ σ x, ∃ w, ∀ b, dual (B.Dᵣ.act₁ w b) (ofAdd x) =
    dual b (ofAdd (torusAction F (SeparableClosure F) T σ x))
  cup : ∀ (a : B.characters.fixedDual) (t : fixedDual (torusAction F (SeparableClosure F) T)),
    t.val = dual a.val → ∀ c, HasTorusValue F (SeparableClosure F) T t
      (mapContinuousH1Hom source.points.toMonoidHom source.action c) (B.characters.β a c)
  ambient : B.Bₐ →* (Multiplicative D.D.Y →* ℂˣ)
  restriction : ∀ b x, dual (B.Dᵣ.d (B.characters.q.f₀ b)) (ofAdd x) =
    ambient b (ofAdd (D.T.f (D.image f x)))
  parameter : ambient B.characters.s = D.q.s.toMultiplicative

namespace DualCoordinates

variable {B D τ} (U : B.DualCoordinates D τ)

/-- The action in the geometric coordinates of the source torus. -/
def act : torusActions B.E.W (geometricDual F (SeparableClosure F) U.T) where
  toFun w := U.dual.symm.trans ((B.Dᵣ.act₁ w).trans U.dual)
  map_one' := by
    apply MulEquiv.ext
    intro t
    change U.dual (B.Dᵣ.act₁ 1 (U.dual.symm t)) = t
    rw [map_one, MulAut.one_apply, MulEquiv.apply_symm_apply]
  map_mul' g h := by
    apply MulEquiv.ext
    intro t
    change U.dual (B.Dᵣ.act₁ (g * h) (U.dual.symm t)) =
      U.dual (B.Dᵣ.act₁ g (U.dual.symm (U.dual (B.Dᵣ.act₁ h (U.dual.symm t)))))
    rw [map_mul, MulEquiv.symm_apply_apply]
    rfl

theorem equivariant (w : B.E.W) (b : B.Nᵣ) :
    U.dual (B.Dᵣ.act₁ w b) = U.act w (U.dual b) := by
  change _ = U.dual (B.Dᵣ.act₁ w (U.dual.symm (U.dual b)))
  rw [MulEquiv.symm_apply_apply]

theorem fixed (t : geometricDual F (SeparableClosure F) U.T)
    (ht : ∀ w, U.act w t = t) : t ∈ fixedDual (torusAction F (SeparableClosure F) U.T) := by
  obtain ⟨b, rfl⟩ := U.dual.surjective t
  intro σ x
  obtain ⟨w, hw⟩ := U.lifts σ x
  rw [← hw, U.equivariant, ht]

def proj : B.E.V' →* geometricDual F (SeparableClosure F) U.T :=
  (U.dual.toMonoidHom : B.Nᵣ →* geometricDual F (SeparableClosure F) U.T).comp B.characters.r

theorem eqv (w : B.E.W) (v : B.E.V') :
    U.proj (B.E.D.act₁ w v) = U.act w (U.proj v) := by
  change U.dual (B.characters.r (B.E.D.act₁ w v)) = U.act w (U.dual (B.characters.r v))
  rw [B.characters.eqv, U.equivariant]

theorem killed (v : B.E.U') : U.proj (B.E.D.d v) = 1 := by
  rw [proj, MonoidHom.comp_apply, B.characters.killed, map_one]

theorem natural : TorusComplex.Natural B.E.i.j.classMap
    (TorusComplex.projection (B' := geometricDual F (SeparableClosure F) U.T)
      B.E.D U.act U.proj U.eqv U.killed)
    (ClassPairing.pairing U.fixed U.source.pairing) B.E.Q := by
  intro x z hx hz
  have h₁ := (TorusComplex.projection B.E.D B.Dᵣ.act₁ B.characters.r
    B.characters.eqv B.characters.killed).cycle hz
  have h₂ := (TorusComplex.projection (B' := geometricDual F (SeparableClosure F) U.T)
    B.E.D U.act U.proj U.eqv U.killed).cycle hz
  rw [← B.characters.lie x z hx hz, ClassPairing.pair_cycle U.fixed _ hx h₂,
    ClassPairing.pair_cycle B.characters.fixed _ hx h₁]
  apply (descendedTate_eq_iff F (SeparableClosure F) U.T U.source.torus
    (ClassPairing.dualPoint U.fixed h₂)
    (mapContinuousH1Hom U.source.points.toMonoidHom U.source.action (ClassPairing.cohomology hx))
    _).mpr
  exact U.cup (ClassPairing.dualPoint B.characters.fixed h₁) _ rfl _

theorem projected (x) :
    U.proj B.E.Z.s (ofAdd x) = D.T.dualPoint D.q.s (ofAdd (D.image U.f x)) := by
  change U.dual (B.characters.r B.E.Z.s) (ofAdd x) = _
  rw [← B.characters.adjoint, U.restriction, U.parameter]
  rfl

def transport : D.CharacterTransport B.E τ where
  T := U.T
  source := U.source
  f := U.f
  realizes := U.realizes
  act := U.act
  fixed := U.fixed
  proj := U.proj
  eqv := U.eqv
  killed := U.killed
  natural := U.natural
  parameter := U.projected

include U in
theorem pulls : τ.PullsCharacter := U.transport.pulls B.characters.restriction

end DualCoordinates
end Unramified.MatchedExpansion
end Langlands.Endoscopy.Weighted
