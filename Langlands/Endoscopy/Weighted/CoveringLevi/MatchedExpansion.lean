import Langlands.Endoscopy.Weighted.CoveringLevi.PinnedLieTarget
import Langlands.Endoscopy.Weighted.RefinedFactor
import Langlands.Endoscopy.Weighted.OrbitTateTransport
import Langlands.Endoscopy.Weighted.PinnedClassDescent

/-! # Matched expansions and character transport for a covering Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CoveringLevi

open Langlands.Endoscopy.Weighted.Unramified
open Principal StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor SimultaneousTransfer
open _root_.AlgebraicGeometry GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj

universe u v w e l s a b i j k z

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} {I₀ : Fin n → Type s}
  {P : InducedRegular.{u,v,w,0,e,l} F} {j : P.L.rows.regular}
  {D : SurvivingClasses P j I₀} {y : Fin n} {A : SCRefinement.{u,0,s} P.R.G (I₀ y)}
  {h : A.incl.range ≤ P.M}

local notation "Γ" => Gal(SeparableClosure F/F)

set_option maxRecDepth 4096 in
/-- Data at one twist, including the realization of the group factor in
adjoint coordinates. No face, weight or descended row enters these data. -/
structure MatchedExpansion (D : SurvivingClasses P j I₀) (y : Fin n)
    (A : SCRefinement.{u,0,s} P.R.G (I₀ y)) (h : A.incl.range ≤ P.M) where
  R : MatchedRoots F
  E : MatchedPinning R
  Uₐ : Type
  Vₐ : Type
  Gbar : Type
  [uₐ : CommGroup Uₐ]
  [vₐ : CommGroup Vₐ]
  [gb : Group Gbar]
  Kₐ : TorusComplex Γ Uₐ Vₐ
  πₐ : E.J →* Gbar
  Ab : TorusAbelianization Kₐ P.M πₐ
  l : RationalLifts Γ E.S A.R
  Vᵣ : Type
  Rbar : Type
  [vᵣ : CommGroup Vᵣ]
  [rb : Group Rbar]
  [ar : MulDistribMulAction Γ Rbar]
  Kᵣ : TorusComplex Γ E.A Vᵣ
  N : AbelianLift E.orbit l Kᵣ Rbar
  Bₐ : Type
  Nₐ : Type
  Bᵣ : Type
  Nᵣ : Type
  [bₐ : CommGroup Bₐ]
  [nₐ : CommGroup Nₐ]
  [bᵣ : CommGroup Bᵣ]
  [nᵣ : CommGroup Nᵣ]
  Dₐ : TorusComplex E.W Bₐ Nₐ
  Dᵣ : TorusComplex E.W Bᵣ Nᵣ
  Pₐ : TorusComplex.Pairing Kₐ Dₐ
  Q : TorusComplex.Pairing Kᵣ Dᵣ
  characters : OrbitExpansion.CharacterDiagram E.i Ab N
    (A.incl.codRestrict P.M (fun r => h ⟨r, rfl⟩)) E.Q Pₐ Q E.Z P.L.ω
  o : P.L.X
  o' : P.L.X'
  ho : P.L.U.source.lift o = 1
  ho' : P.L.U.target.lift o' = 1
  regular : Kₐ.regular 1
  z₀ : (E.W → Bₐ) × Nₐ
  param : Ab.HasParameter P.L.U.source.char Pₐ z₀
  f : A.W → E.Y
  action : ∀ a v, f (a • v) = (l.lift a).val • f v
  η₀ : P.L.X
  e : I₀ y → P.M
  e₀ : P.M
  lift : ∀ q, P.L.incl (P.L.P.left (e q) η₀) = D.ϕ ⟨y,q⟩
  m : OrbitExpansion E.i Ab (fun q => f (A.pr (A.X q))) e e₀
  ad : Gbar →* E.J'
  proj : ∀ g, ad (πₐ g) = E.π g
  p : P.L.X → E.Y'
  left : ∀ a z, p (P.L.P.left a z) = E.B.left (ad (Ab.rat a)) (p z)
  central : ∀ s, E.π (E.i.incl s) ∈ E.B.centralizer (E.B.left (ad m.shift) (p η₀))
  base : p (P.L.P.left e₀ η₀) = E.B.left (E.t.ad E.t.ν) E.t.e
  pin : ClassDescent.ReadsPinned (P := P) (j := j) E.orbit E.t E.i E.Q E.Z E.ct R.q.factor
    (R.R.value (R.m.ε * R.m.g)) (R.q.regular R.m.regular) p

namespace MatchedExpansion

attribute [instance] uₐ vₐ gb vᵣ rb ar bₐ nₐ bᵣ nᵣ

end MatchedExpansion
end Langlands.Endoscopy.Weighted.CoveringLevi

namespace Langlands.Endoscopy.Weighted.CoveringLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GeometricLie RationalLie Nonstandard Principal StableOrbit LieOrbitFactor LieTorusTwist
open LocalDuality TwistedConjugacy Multiplicative
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (D : PinnedLieTarget M X T₀)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace PinnedLieTarget

variable {R : MatchedRoots F} (E : MatchedPinning R) (τ : Transport E.orbit D.orbit)

/-- Cocharacter of the target diagram corresponding to a source
    cocharacter by postcomposition and the splitting identification. -/
def image {T : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ T₀)
    (x : cocharacterLattice (baseChanged F (SeparableClosure F) T)) : M.datum.Y :=
  (extendIdentification T₀ D.Z.coord.split D.Z.coord.ident (SeparableClosure F)).symm
    (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map f)

/-- The stabilizer map comes from a torus morphism. Projection of the
    Weil cycle is adjoint to the kernel map and reads the diagram parameter
    on the images of geometric cocharacters. -/
structure CharacterTransport where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  source : OrbitTorus F (SeparableClosure F) E.A T
  f : T ⟶ T₀
  realizes : source.Realizes τ f
  act : torusActions E.W (geometricDual F (SeparableClosure F) T)
  fixed : ∀ b, (∀ w, act w b = b) → b ∈ fixedDual (torusAction F (SeparableClosure F) T)
  proj : E.V' →* geometricDual F (SeparableClosure F) T
  eqv : ∀ σ v, proj (E.D.act₁ σ v) = act σ (proj v)
  killed : ∀ u, proj (E.D.d u) = 1
  natural : TorusComplex.Natural E.i.j.classMap
    (TorusComplex.projection (B' := geometricDual F (SeparableClosure F) T) E.D act proj eqv killed)
    (ClassPairing.pairing fixed source.pairing) E.Q
  parameter : ∀ x, proj E.Z.s (ofAdd x) = D.T.dualPoint D.q.s (ofAdd (D.image f x))

end PinnedLieTarget
end Langlands.Endoscopy.Weighted.CoveringLevi
