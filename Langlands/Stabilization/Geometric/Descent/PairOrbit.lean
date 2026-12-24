import Langlands.Stabilization.Geometric.Descent.InvariantTerm
import Langlands.Stabilization.Geometric.Descent.IntegralLevels
import Langlands.Stabilization.Geometric.Descent.BoundedLift
import Langlands.Stabilization.Geometric.Descent.PairLevels
import Langlands.Stabilization.Geometric.Descent.PureUnipotent
import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks

/-! # Rational orbital representatives of the ambient Jordan pairs -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {Z : GlobalCentralTorus G} {ζ : Z.Character}

/-- The stabilizer condition in a semisimple class holds for each of its lifts. -/
theorem GlobalCentralTorus.Character.trivial_of_mem_ss (c : ζ.SS S) {j : G.Indices S}
    {x : G.ComponentPoints S j} (hx : (⟨j, x⟩ : G.Points S) ∈ c.val)
    (z : Z.Points S) (hz : ∃ h : Z.domain S j,
      Z.embedAt S j z * x = MulAut.conj (h : G.ComponentPoints S j) x) : ζ.onPlaces S z = 1 := by
  obtain ⟨k, y, he, _, hχ⟩ := c.property
  rw [he] at hx
  obtain ⟨t, g, hy⟩ := hx
  obtain rfl : j = k := congrArg Sigma.fst hy
  obtain rfl : x = _ := eq_of_heq (Sigma.mk.inj hy).2
  obtain ⟨h, hh⟩ := hz
  rw [map_mul (MulAut.conj _), Z.conj_embedAt, ← mul_assoc, ← map_mul, mul_comm z t,
    map_mul, mul_assoc] at hh
  have hc := congrArg (MulAut.conj g.val⁻¹) (mul_left_cancel hh)
  rw [map_mul, Z.conj_embedAt, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, MulAut.one_apply] at hc
  apply hχ z
  refine ⟨g⁻¹ * h * g, ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, MulAut.mul_apply]
  exact hc

namespace Descent.InvariantTerm

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    (X : InvariantTerm.{u,v,w,r} A e) (p : RationalPair G X.i X.s)

theorem semisimple_eq_orbit : (A.semisimple e).val = q.globalKernel.orbit
    (q.globalKernel.domain S) (G.indices S X.i) (G.rationalAt S X.i X.s) := by
  rw [← X.lift]
  exact X.onSlice

theorem pair_atPlaces (v : S) : ((G.localGroup v.val).component (G.indices S X.i v)).HasSemisimplePart
    (G.rationalAt S X.i p.element v) (G.rationalAt S X.i X.s v) := by
  have hs := X.J.semisimple v
  rw [X.lift] at hs
  obtain ⟨_, u, hu, hsu, he⟩ := p.jordan
  let l := (G.localization v.val).component X.i
  refine ⟨hs, l.onPoints u, hu.localize l, hsu.map l.onPoints, ?_⟩
  rw [he]
  exact map_mul l.onPoints X.s u

variable {K : Levels (G.component X.i).G}
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K) (hs : BoundedOutside S X.s) (hp : p.Meets S K)

/-- The ambient orbital representative at the specified rational Jordan pair. -/
def pairOrbit : RationalOrbit χ S where
  arch := hS
  i := X.i
  x := p.element
  s := X.s
  jordan := p.jordan
  atPlaces := X.pair_atPlaces p
  bounded := by
    let := (G.component X.i).reductive.isAffineHom
    let := isAffine_of_isAffineHom (G.component X.i).G.X.hom
    exact (G.boundedOutside_iff X.i).mpr (hp.choose_spec.boundedOutside hS hK)
  boundedSS := (G.boundedOutside_iff X.i).mpr hs
  stabilizer := GlobalCentralTorus.Character.trivial_of_mem_ss (A.semisimple e) (by
    rw [X.semisimple_eq_orbit]
    exact q.globalKernel.mem_orbit _ _ _)

theorem pairOrbit_semisimple :
    A.semisimple (A.orbital (X.pairOrbit p hS hK hs hp).orbitalClass) = A.semisimple e := by
  rw [RationalOrbit.semisimple_orbital]
  exact Subtype.ext X.semisimple_eq_orbit.symm

end Descent.InvariantTerm
end Langlands.Stabilization.Geometric
