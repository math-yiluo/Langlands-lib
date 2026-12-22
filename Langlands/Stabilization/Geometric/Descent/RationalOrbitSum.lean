import Langlands.Stabilization.Geometric.Descent.InvariantOrbit
import Langlands.Stabilization.Geometric.Descent.StableLocalization
import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer
import Langlands.Stabilization.Geometric.CoefficientFamilies
import Langlands.GroupScheme.GeometricConnectedness

/-! # The rational component denominator and local unipotent orbit -/

noncomputable section

open Langlands.Global CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} (i : Q.Index) (s : (Q.component i).points)

theorem connected_localCentralizer (p : Q.Points S)
    (hp : p = ⟨Q.indices S i, Q.rationalAt S i s⟩)
    (hc : ConnectedSpace (fullCentralizer (Q.component i).reductive s).group.X.left) (v : S) :
    ConnectedSpace (fullCentralizer ((Q.localGroup v.val).component (p.1 v)).reductive
      (p.2 v)).group.X.left := by
  subst p
  let e := centralizerIso (Q.component i).reductive
    ((Q.localGroup v.val).component (Q.indices S i v)).reductive s
    ((Q.localization v.val).component i).iso
  exact (Scheme.homeoOfIso ((Grp.forget (Over _) ⋙ Over.forget _).mapIso e)).connectedSpace_iff.mp
    (connectedSpace_baseChange_of_smooth_affine (fullCentralizer (Q.component i).reductive s).group
      (baseMap F _))

namespace LocalDescendant

variable {Z : GlobalCentralTorus H} {ζ : Z.Character} {T : GeometricTests ζ S}
    {D : DistributionBasis ζ S T} {q : GlobalCentralExtension G Q} {j : G.Indices S}
    {x : Q.ComponentPoints S (q.indicesAt S j)} {k : H.Indices S}
    (d : LocalDescendant q x k)
    (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))

/-- The common summation rule of (1.4) and (2.8) for one rational representative,
prior to multiplication by the ellipticity and level indicator. -/
def normalizedRationalOrbit (f : D.Γ → ℂ) (a : ↥(D.ΓunipAt k)) : ℂ :=
  (Nat.card (RationalComponents (Q.component i).reductive s) : ℂ)⁻¹ * d.invariantOrbitSum h f a

theorem normalizedRationalOrbit_eq (f : D.Γ → ℂ) {a b : ↥(D.ΓunipAt k)}
    (ha : a ∈ d.invariantOrbit D b) :
    d.normalizedRationalOrbit i s h f a = d.normalizedRationalOrbit i s h f b := by
  unfold normalizedRationalOrbit
  rw [d.invariantOrbitSum_eq h f ha]

theorem normalizedRationalOrbit_of_connected
    (hx : (⟨q.indicesAt S j, x⟩ : Q.Points S) = ⟨Q.indices S i, Q.rationalAt S i s⟩)
    (hc : ConnectedSpace (fullCentralizer (Q.component i).reductive s).group.X.left)
    (f : D.Γ → ℂ) (a : ↥(D.ΓunipAt k)) : d.normalizedRationalOrbit i s h f a = f a.val := by
  have hs : Subsingleton (StableComponents (Q.component i).reductive s) :=
    (Components.model _).subsingleton_of_connected
  have hr : Subsingleton (RationalComponents (Q.component i).reductive s) :=
    (componentMap_injective _ _).subsingleton
  simp [normalizedRationalOrbit,
    d.invariantOrbitSum_of_connected h (connected_localCentralizer i s _ hx hc) f a]

/-- Apply elliptic comparison on the descendant only at the indices in the orbit. -/
theorem normalizedRationalOrbit_comparison (C : CoefficientFamilies.{u,v,w,r} D)
    (hC : C.EllipticComparison) (a : ↥(D.ΓunipAt k))
    (ha : ∀ b ∈ d.invariantOrbit D a, b.val ∈ C.ΓEell ∧ D.admissibleΓ b.val) :
    d.normalizedRationalOrbit i s h C.aEndEll a = d.normalizedRationalOrbit i s h C.aEll a := by
  unfold normalizedRationalOrbit invariantOrbitSum
  congr 1
  refine Finset.sum_congr rfl ?_
  intro b hb
  obtain ⟨he, hd⟩ := ha b (by simpa only [Set.Finite.mem_toFinset] using hb)
  exact hC.1 _ he hd

end LocalDescendant
end Langlands.Stabilization.Geometric.Descent
