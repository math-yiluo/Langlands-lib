import Langlands.Endoscopy.Weighted.MatchedPinning
import Langlands.Endoscopy.Weighted.RefinedFactor

/-! # A matched expansion on the simply connected Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified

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

variable (B : MatchedExpansion D y A h)

/-- Both lifts are evaluated at the base points in the group comparison. -/
def scalar : ℂˣ := B.E.multiplier (P.L.U.target.extension B.o')
  (P.L.U.source.extension B.o) (P.L.q j.val) (P.L.P.left B.e₀ B.η₀)

/-- Absolute normalization tests at the base points. -/
structure Normalized : Prop where
  target : P.L.q j.val ∈ (P.L.U.target.extension B.o').coset
  source : P.L.P.left B.e₀ B.η₀ ∈ (P.L.U.source.extension B.o).coset
  relative : B.E.relative = 1

theorem scalar_one (H : B.Normalized) : B.scalar = 1 := by
  apply Units.ext
  exact (B.E.multiplier_of_mem _ _ _ _ B.characters.restriction H.target H.source).trans H.relative

/-- Every refined representative is in the stable class of the Lie base. -/
theorem transporter (c : Σ x, A.orbit x) :
    ∃ g : Transporter B.E.S B.E.x,
      B.f (scOrbitPoint A.π A.pr A.X c) = g.val • B.E.x.val := by
  obtain ⟨g, hg, _⟩ := B.m.point c.1
  let a := (scOrbitTransporter A.π (A.X c.1) c.2)⁻¹
  refine ⟨translate B.N.center (B.l.lift a) g, ?_⟩
  change B.f (a • A.pr (A.X c.1)) = ((B.l.lift a).val * g.val) • B.E.x.val
  rw [B.action, hg, mul_smul]

variable {Λ : Type z} {W : Λ → LieDescentRow.{0,a,b,i,j,k} F}
  (C : ClassDescent D W) (y : Fin n) (B : MatchedExpansion D y (C.A y) (C.levi y))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
/-- A character diagram, orbit expansion and compatible realization of the
Lie rows suffice for transfer on all the faces of the twist. -/
theorem factors (hω : C.ω.comp P.M.subtype = P.L.ω) (hn : P.L.NeutralConjugacy)
    (hrow : ∀ L k, (W L).factor (C.classes y L k) =
      B.E.orbit.factor (B.f (scOrbitPoint (C.A y).π (C.A y).pr (C.A y).X k)))
    (hκ : C.κ y = B.scalar) :
    ∀ q a L, C.factor ⟨y,q⟩ * (C.ω ((C.A y).transporter q a) : ℂ) =
      (C.κ y : ℂ) * (W L).factor (C.classes y L ⟨q,a⟩) :=
  C.factors_at y B.E.orbit B.E.t B.E.i B.Ab B.N B.Pₐ B.Q B.E.Q B.E.Z B.E.ct B.characters
    B.R.q.factor (B.R.R.value (B.R.m.ε * B.R.m.g)) (B.R.q.regular B.R.m.regular)
    hω hn B.o B.o' B.ho B.ho' B.regular B.z₀ B.param B.f B.action hrow B.η₀ B.e B.e₀ B.lift
    B.m B.ad B.proj B.p B.left B.central B.base B.pin hκ

end MatchedExpansion
end Langlands.Endoscopy.Weighted.Unramified
