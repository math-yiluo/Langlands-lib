import Langlands.Endoscopy.GeometricTransfer.KFiberCharacters
import Langlands.Endoscopy.GeometricTransfer.KAngularProjection

/-! # Restriction of both sides of a fibre product pairing -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference.Fiber
open SimultaneousTransfer Langlands.Weil.Archimedean
local notation "Γ" => GaloisSide ℝ
variable {A B M H N : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] [CommGroup H] [CommGroup N] {D : Coordinates conjugation A B}
  {P : Presentation D M} {X : P.Difference} (T : X.Fiber H) (F : P.LiftMap N)

/-- The two projections of a geometric point of the fibre product agree over the norm torus. -/
theorem compatible (z : H × P.r.ker →* ℂˣ) (m : X.q.ker) :
    z (T.i m, 1) = z (T.source m.val) := by rw [T.source_ker]

/-- A move on the source torus by a point of the quotient fixes the auxiliary point. -/
theorem moved_aux (z : H × P.r.ker →* ℂˣ) (v : M →* ℂˣ) (h : H) :
    (z * v.comp T.factor.q) (h, 1) = z (h, 1) := by
  change z (h, 1) * v 1 = _
  rw [map_one, mul_one]

theorem moved_source (z : H × P.r.ker →* ℂˣ) (v : M →* ℂˣ) (m : M) :
    (z * v.comp T.factor.q) (T.source m) = z (T.source m) * v (X.q m).val := rfl

theorem point_eq (z z' : H × P.r.ker →* ℂˣ) (v : M →* ℂˣ)
    (h : ∀ a, z' (a, 1) = z (a, 1))
    (g : ∀ m, z' (T.source m) = z (T.source m) * v (X.q m).val) :
    z' = z * v.comp T.factor.q := by
  let f := z.comp (MonoidHom.inl H P.r.ker)
  let k := (z * v.comp T.factor.q).comp T.source
  exact (T.unique f k z' h g).trans (T.unique f k _ (T.moved_aux z v) (fun _ => rfl)).symm

/-- The cochain of the auxiliary fibre product in dual coordinates. -/
def assemble (ζ : RealWeil → ComplexDual H) (b : Arrow.Y M M) : Arrow.Y N (H × P.r.ker) :=
  (fun w => dualMap (MonoidHom.inl _ _) (ζ w) * dualMap T.source (b.1 w), dualMap F.a b.2)

private theorem kill_aux (u : ComplexDual H) :
    dualMap (T.factor.square F).b (dualMap (MonoidHom.inl _ _) u) = 1 := by
  apply MonoidHom.ext
  intro q
  change u ((q.comp (T.factor.square F).b).comp (MonoidHom.inl H P.r.ker)) = 1
  have he : (q.comp (T.factor.square F).b).comp (MonoidHom.inl H P.r.ker) = 1 := by
    apply MonoidHom.ext
    intro h
    exact map_one q
  rw [he, map_one]

theorem project_assemble (ζ : RealWeil → ComplexDual H) (b : Arrow.Y M M) :
    (T.factor.square F).dual.push (T.assemble F ζ b) = X.project F b := by
  refine Prod.ext (funext fun w => ?_) rfl
  change dualMap (T.factor.square F).b
    (dualMap (MonoidHom.inl _ _) (ζ w) * dualMap T.source (b.1 w)) = dualMap X.q (b.1 w)
  rw [map_mul, T.kill_aux F]
  exact one_mul (dualMap X.q (b.1 w))

variable (Z : (T.factor.arrow F).Centres)

/-- The prescribed first projection of a cochain and point on the double. -/
def Projects (y : Arrow.Y Z.source.pairs Z.target.pairs) (b : Arrow.Y M M) : Prop :=
  ∃ ζ : RealWeil → ComplexDual H, Z.first.dual.push y = T.assemble F ζ b

variable {T F Z} {b : Arrow.Y M M} {y : Arrow.Y Z.source.pairs Z.target.pairs}

theorem Projects.restriction (hy : T.Projects F Z y b) :
    Z.restriction (T.factor.square F) y = X.project F b := by
  obtain ⟨ζ, h⟩ := hy
  rw [Arrow.Centres.restriction, h, T.project_assemble]

theorem Projects.cycle (hy : T.Projects F Z y b) (hc : Z.double.dual.IsCycle y) :
    F.arrow.dual.IsCycle (X.project F b) := by
  rw [← hy.restriction]
  exact Z.restriction_cycle (T.factor.square F) hc

variable [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]
  [Module.Free ℤ (Additive H)] [Module.Finite ℤ (Additive H)]
  [Module.Free ℤ (Additive P.r.ker)] [Module.Finite ℤ (Additive P.r.ker)]
private local instance : Module.Free ℤ (Additive (H × P.r.ker)) := lattice.1
private local instance : Module.Finite ℤ (Additive (H × P.r.ker)) := lattice.2
private local instance : Module.Free ℤ (Additive Z.source.pairs) := Z.source.lattice.1
private local instance : Module.Finite ℤ (Additive Z.source.pairs) := Z.source.lattice.2
private local instance : Module.Free ℤ (Additive Z.target.pairs) := Z.target.lattice.1
private local instance : Module.Finite ℤ (Additive Z.target.pairs) := Z.target.lattice.2

theorem Projects.ratio (hy : T.Projects F Z y b) (hc : Z.double.dual.IsCycle y)
    {x z : Arrow.X N (H × P.r.ker)} (h : Z.double.geometric.IsCycle (Z.relative x z))
    {v u : Arrow.X N P.r.ker} (hv : F.arrow.geometric.IsCycle v) (hu : F.arrow.geometric.IsCycle u) :
    Z.double.pairing.pair (Z.relative (x * (T.factor.square F).geometric.push v) z) y /
      Z.double.pairing.pair (Z.relative (x * (T.factor.square F).geometric.push u) z) y =
      F.arrow.pairing.pair v (X.project F b) / F.arrow.pairing.pair u (X.project F b) := by
  rw [Z.ratio (T.factor.square F) h hc hv hu, hy.restriction]

end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference.Fiber
