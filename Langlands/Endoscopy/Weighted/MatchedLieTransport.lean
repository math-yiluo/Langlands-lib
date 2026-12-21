import Langlands.Endoscopy.Weighted.PinnedLieTarget
import Langlands.Endoscopy.Weighted.OrbitTateTransport
import Langlands.Endoscopy.Weighted.PinnedClassDescent

/-! # From a matched Weil cycle to the common pinned Lie orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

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

namespace CharacterTransport

variable {D E τ} (B : D.CharacterTransport E τ)

def projected : fixedDual (torusAction F (SeparableClosure F) B.T) :=
  ⟨B.proj E.Z.s, B.fixed _ fun w => by
    have h := congrArg B.proj (E.Z.coboundary w)
    rw [B.killed, map_mul, map_inv, B.eqv] at h
    exact (inv_mul_eq_one.mp h.symm).symm⟩

theorem pullback : IsDualPullback F (SeparableClosure F) B.f B.projected D.dual := by
  intro x
  change B.proj E.Z.s (ofAdd x) = _
  rw [B.parameter, ← D.dual_apply, image, AddEquiv.apply_symm_apply]

include B in
theorem pulls (hχ : E.i.j.character E.Q E.Z.cycle = E.orbit.χ) : τ.PullsCharacter :=
  B.source.pulls_of_projection τ B.f D.Z.torus B.projected D.dual B.realizes B.pullback
    D.character E.i.j E.Q B.act B.fixed B.proj B.eqv B.killed B.natural E.Z.cycle hχ rfl

end CharacterTransport
end PinnedLieTarget

namespace Unramified.ClassDescent

universe u v w e l s z a b i j k

variable {n : ℕ} {J : Fin n → Type s} {P : InducedRegular.{u,v,w,0,e,l} F}
  {r : P.L.rows.regular} {Λ : Type z} {S : SurvivingClasses P r J}
  {W : Λ → LieDescentRow.{0,a,b,i,j,k} F} (C : ClassDescent S W)

/-- The pointwise comparison can be taken before choosing any face of
    the integral expansion. -/
theorem matched_at_point (y : Fin n) (B : MatchedExpansion S y (C.A y) (C.levi y))
    (hω : C.ω.comp P.M.subtype = P.L.ω) (hn : P.L.NeutralConjugacy)
    (x : J y) (t : (C.A y).orbit x) :
    C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x t) : ℂ) = (B.scalar : ℂ) *
      B.E.orbit.factor (B.f (scOrbitPoint (C.A y).π (C.A y).pr (C.A y).X ⟨x,t⟩)) := by
  have ref := OrbitExpansion.refinement B.E.ct B.characters B.R.q.factor
    (B.R.R.value (B.R.m.ε * B.R.m.g)) (B.R.q.regular B.R.m.regular)
    (P.L.U.target.extension B.o') (P.L.U.source.extension B.o) (P.L.q r.val) B.η₀
    B.regular B.param B.f B.action (C.A y).π (C.A y).pr (C.A y).X B.m ⟨x,t⟩
  have hγ : P.L.P.left (B.e x) B.η₀ = S.source ⟨y,x⟩ :=
    P.L.injective ((B.lift x).trans (S.incl_source _).symm)
  obtain ⟨k, hk⟩ := S.diagram_source ⟨y,x⟩
  obtain ⟨g, hg, he⟩ := B.m.pinning B.E.ct B.ad B.proj B.p B.left B.η₀ B.central B.base x
  rw [hγ] at he
  have hp := B.pin k _ hk g he
  have hδ : C.factor ⟨y,x⟩ = B.E.i.coefficient B.E.ct B.E.Q B.E.Z B.R.q.factor
      (B.R.R.value (B.R.m.ε * B.R.m.g)) (B.R.q.regular B.R.m.regular)
      (P.L.U.target.extension B.o') (P.L.U.source.extension B.o) (P.L.q r.val)
      (P.L.P.left (B.e x) B.η₀) (B.f ((C.A y).pr ((C.A y).X x))) := by
    rw [C.moved_factor hω (S.neutral_source ⟨y,x⟩ hn) k hk, hp, hγ, hg,
      B.E.i.coefficient_smul B.E.ct B.E.Q B.E.Z B.R.q.factor
        (B.R.R.value (B.R.m.ε * B.R.m.g)) (B.R.q.regular B.R.m.regular)
        (P.L.U.target.extension B.o') (P.L.U.source.extension B.o) (P.L.q r.val)
        B.characters.restriction (S.source ⟨y,x⟩) g,
      P.L.U.source.lift_eq B.ho, P.L.U.target.lift_eq B.ho', mwAbsoluteAt, mwAbsolute]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
    ring
  rw [hδ, show C.ω ((C.A y).transporter x t) =
    P.L.ω ((C.intoLevi y) (scOrbitTransporter (C.A y).π ((C.A y).X x) t)) from
      DFunLike.congr_fun hω ((C.intoLevi y) (scOrbitTransporter (C.A y).π ((C.A y).X x) t))]
  exact ref

/-- Inputs for all surviving twists with a common reading of integral
    points. Character transport is expressed on tori and Weil cycles. -/
structure MatchedFamily where
  coords : ∀ y, C.PinnedRefinement y M
  matched : ∀ y, MatchedExpansion S y (C.A y) (C.levi y)
  transport : ∀ y, Transport (matched y).E.orbit D.orbit
  character : ∀ y, D.CharacterTransport (matched y).E (transport y)
  extend_eq : ∀ y v, (extend (SeparableClosure F) M.group ((coords y).vector v)).val =
    (transport y).point ((matched y).f v)
  read : ∀ L, (W L).D.L → Space M.group
  read_embed : ∀ y L v, read L (C.embed y L v) = (coords y).vector v
  restriction : C.ω.comp P.M.subtype = P.L.ω
  neutral : P.L.NeutralConjugacy

namespace MatchedFamily

variable {D C} (B : C.MatchedFamily D)

def family : C.PinnedFamily D.orbit where
  coords := B.coords
  matched := B.matched
  transport := B.transport
  pull y := (B.character y).pulls (B.matched y).characters.restriction
  extend_eq := B.extend_eq
  read := B.read
  read_embed := B.read_embed
  restriction := B.restriction
  neutral := B.neutral

theorem expansion : B.family.descent.FactorExpansion := B.family.expansion

/-- Hyperspecial data for the twist at an arbitrary matched torus.
    The relative constant is compared to the one reference torus. -/
structure Normalization {R₀ : MatchedRoots F} (E₀ : MatchedPinning R₀) (y : Fin n) where
  roots : D.RootTransport (B.matched y).R
  pin : LieSplitting.PinningChange (B.matched y).E.p D.Z.splitting (B.transport y)
  target : P.L.q r.val ∈ (P.L.U.target.extension (B.matched y).o').coset
  source : P.L.P.left (B.matched y).e₀ (B.matched y).η₀ ∈
    (P.L.U.source.extension (B.matched y).o).coset
  relative : (B.matched y).E.relative = E₀.relative

variable {R₀ : MatchedRoots F} {E₀ : MatchedPinning R₀}

theorem scalar_one (hF : E₀.FrobeniusTest) (y : Fin n) (H : B.Normalization E₀ y) :
    B.family.descent.κ y = 1 :=
  B.family.scalar_one E₀ hF y H.target H.source H.relative
    (H.roots.base_eq (B.matched y).E (B.transport y) (B.family.pull y) H.pin)

theorem pointwise (y : Fin n) (x : J y) (t : (C.A y).orbit x) :
    C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x t) : ℂ) =
      (B.family.descent.κ y : ℂ) * D.orbit.rationalFactor ((B.coords y).point ⟨x,t⟩) := by
  obtain ⟨g, hg⟩ := (B.matched y).transporter ⟨x,t⟩
  rw [C.matched_at_point y (B.matched y) B.restriction B.neutral, rationalFactor,
    PinnedRefinement.point, B.extend_eq, hg]
  apply mul_right_cancel₀ (Units.ne_zero D.orbit.base)
  have he : B.family.descent.κ y * D.orbit.base =
      (B.matched y).scalar * (B.matched y).E.orbit.base :=
    div_mul_cancel _ _
  rw [mul_right_comm _ (D.orbit.factor _), ← Units.val_mul, he, Units.val_mul, mul_assoc,
    mul_assoc, mul_comm ((B.matched y).E.orbit.base : ℂ), (B.transport y).factor_mul
      (B.family.pull y)]

theorem normalized (hF : E₀.FrobeniusTest) (y : Fin n) (H : B.Normalization E₀ y)
    (x : J y) (t : (C.A y).orbit x) :
    C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x t) : ℂ) =
      D.orbit.rationalFactor ((B.coords y).point ⟨x,t⟩) := by
  rw [B.pointwise, B.scalar_one hF y H, Units.val_one, one_mul]

theorem groups [∀ y, Fintype (J y)] [Fintype Λ] (hq : P.Comparison) (hJ : C.IntegralExpansion)
    (hF : E₀.FrobeniusTest) (H : ∀ y, B.Normalization E₀ y) :
    LieDescentRow.Groups B.family.rows (P.transferTerm r) :=
  (classDescentStatement B.family.descent hq hJ B.expansion).2 (fun y => B.scalar_one hF y (H y))

end MatchedFamily
end Unramified.ClassDescent
end Langlands.Endoscopy.Weighted
