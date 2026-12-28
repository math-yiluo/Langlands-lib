import Langlands.Endoscopy.GeometricTransfer.KDoubleArrow
import Langlands.Endoscopy.GeometricTransfer.KCoverArrow
import Langlands.Endoscopy.GeometricTransfer.KArrowSmooth

/-! # Restriction of a relative pairing to the moving column -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open SimultaneousTransfer Principal Langlands.Weil.Archimedean LocalDuality
  Weighted TwistedConjugacy StableOrbit
local notation "Γ" => GaloisSide ℝ
variable {M N M' N' : Type} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']

namespace Arrow.Centres
variable {P : Arrow M N} {Q : Arrow M' N'} (D : P.Centres) (S : Q.Square P)

/-- Take the first projection on the dual side, then restrict along the
map of complexes used to move the column. -/
def restriction (y : Y D.source.pairs D.target.pairs) : Y M' N' :=
  S.dual.push (D.first.dual.push y)

theorem restriction_cycle {y : Y D.source.pairs D.target.pairs} (hy : D.double.dual.IsCycle y) :
    Q.dual.IsCycle (D.restriction S y) := S.dual.cycle (D.first.dual.cycle hy)

theorem move (x z : X M N) (t : X M' N') :
    D.relative (x * S.geometric.push t) z =
      D.relative x z * D.first.geometric.push (S.geometric.push t) := by
  apply Prod.ext
  · funext g
    change D.first.geometric.f₀ (x.1 g * (S.geometric.push t).1 g) / D.second.geometric.f₀ (z.1 g) =
      D.first.geometric.f₀ (x.1 g) / D.second.geometric.f₀ (z.1 g) *
        D.first.geometric.f₀ ((S.geometric.push t).1 g)
    erw [map_mul, div_mul_eq_mul_div]
  · change D.first.geometric.f₁ (x.2 * (S.geometric.push t).2) / D.second.geometric.f₁ z.2 =
      D.first.geometric.f₁ x.2 / D.second.geometric.f₁ z.2 * D.first.geometric.f₁ (S.geometric.push t).2
    erw [map_mul, div_mul_eq_mul_div]

variable {x z : X M N} {y : Y D.source.pairs D.target.pairs} {t u : X M' N'}

theorem move_cycle (h : D.double.geometric.IsCycle (D.relative x z)) (ht : Q.geometric.IsCycle t) :
    D.double.geometric.IsCycle (D.relative (x * S.geometric.push t) z) := by
  rw [D.move]
  exact geometric_mul h (D.first.geometric.cycle (S.geometric.cycle ht))

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
  [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]
  [Module.Free ℤ (Additive M')] [Module.Finite ℤ (Additive M')]
  [Module.Free ℤ (Additive N')] [Module.Finite ℤ (Additive N')]
local instance : Module.Free ℤ (Additive D.source.pairs) := D.source.lattice.1
local instance : Module.Finite ℤ (Additive D.source.pairs) := D.source.lattice.2
local instance : Module.Free ℤ (Additive D.target.pairs) := D.target.lattice.1
local instance : Module.Finite ℤ (Additive D.target.pairs) := D.target.lattice.2

/-- The base contribution is common to all columns, even when the two
individual pairs at the base have nontrivial central defects. -/
theorem pair_move (h : D.double.geometric.IsCycle (D.relative x z)) (hy : D.double.dual.IsCycle y)
    (ht : Q.geometric.IsCycle t) :
    D.double.pairing.pair (D.relative (x * S.geometric.push t) z) y =
      D.double.pairing.pair (D.relative x z) y * Q.pairing.pair t (D.restriction S y) := by
  have hp := S.geometric.cycle ht
  have hi := D.first.geometric.cycle hp
  rw [D.move, D.double.pairing.mul_left _ _ _ h hi (geometric_mul h hi) hy, restriction,
    S.natural _ _ ht (D.first.dual.cycle hy), D.first.natural _ _ hp hy]

theorem ratio (h : D.double.geometric.IsCycle (D.relative x z)) (hy : D.double.dual.IsCycle y)
    (ht : Q.geometric.IsCycle t) (hu : Q.geometric.IsCycle u) :
    D.double.pairing.pair (D.relative (x * S.geometric.push t) z) y /
      D.double.pairing.pair (D.relative (x * S.geometric.push u) z) y =
    Q.pairing.pair t (D.restriction S y) / Q.pairing.pair u (D.restriction S y) := by
  rw [D.pair_move S h hy ht, D.pair_move S h hy hu, mul_div_mul_left_eq_div]

end Arrow.Centres

namespace Presentation.LiftMap
variable {A B L : Type} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup B] [CommGroup L]
  {D : Coordinates conjugation A B} {P : Presentation D L} (F : P.LiftMap M)

/-- A map out of the presenting torus killing the presented subgroup.
Its target models the auxiliary fibre product torus. -/
structure Factor (P : Presentation D L) (N : Type) [CommGroup N] where
  target : Characters N
  q : N →* L
  equivariant : ∀ n, q (target.τ n) = P.source.τ (q n)
  killed : ∀ n, P.r (q n) = 1

namespace Factor
variable (T : Factor P N)

def arrow (F : P.LiftMap M) : Arrow M N where
  source := F.source
  target := T.target
  p := F.a.comp T.q
  equivariant n := by rw [MonoidHom.comp_apply, T.equivariant, F.equivariant]; rfl

/-- Map from the covering complex through the quotient to the single-pair complex. -/
def square (F : P.LiftMap M) : F.arrow.Square (T.arrow F) where
  a := MonoidHom.id _
  b := T.q.codRestrict P.r.ker T.killed
  source _ := rfl
  target n := Subtype.ext (T.equivariant n)
  comm _ := rfl

variable {F} {c : Cocycle Γ A} (s : F.Lift c)

theorem push_lift : (T.square F).geometric.push s.x = (s.e, s.v.comp T.q) := rfl

theorem moved (x : Arrow.X M N) : x * (T.square F).geometric.push s.x =
    (fun g => x.1 g * s.e g, x.2 * s.v.comp T.q) := rfl

end Factor
end Presentation.LiftMap
end Langlands.Endoscopy.GeometricTransfer.RealPhase
