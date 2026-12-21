import Langlands.Stabilization.Geometric.Descent.LocalDescendant
import Langlands.Stabilization.Geometric.Descent.DistributionAction
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates
import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer

/-! # The local orbit on unipotent invariant basis distributions -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)

namespace DistributionBasis

/-- The full unipotent basis on one tuple of components. -/
def ΓunipAt (k : H.Indices S) : Set D.Γ :=
  {a | (D.semisimple a).val = Z.orbit (Z.domain S) k 1}

theorem ΓunipAt_subset (k : H.Indices S) : D.ΓunipAt k ⊆ D.Γunip := fun _ ha => ⟨k, ha⟩

theorem mem_Γunip_iff_existsUnique (a : D.Γ) : a ∈ D.Γunip ↔ ∃! k, a ∈ D.ΓunipAt k := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, hk, ?_⟩
    intro l hl
    have hm : (⟨l, 1⟩ : H.Points S) ∈ (D.semisimple a).val := by
      rw [show (D.semisimple a).val = _ from hl]
      exact ⟨1, 1, by simp⟩
    rw [hk] at hm
    obtain ⟨_, _, he⟩ := hm
    exact congrArg Sigma.fst he
  · rintro ⟨k, hk, _⟩
    exact D.ΓunipAt_subset k hk

/-- The linear forms used by the §7 coefficients, on the specified component. -/
def invariantUnipAt (k : H.Indices S) : ↥(D.ΓunipAt k) ↪ (T.space →ₗ[ℂ] ℂ) where
  toFun a := D.invariant a.val
  inj' a b h := Subtype.ext (D.invariant_injOn_unip (D.ΓunipAt_subset k a.property)
    (D.ΓunipAt_subset k b.property) h)

end DistributionBasis

namespace Descent

variable {q : GlobalCentralExtension G Q} {j : G.Indices S}
    {x : Q.ComponentPoints S (q.indicesAt S j)} {k : H.Indices S}

/-- Connected full centralizers at all places force the stable product to be trivial. -/
theorem subsingleton_localStableComponents {i : Q.Indices S} {y : Q.ComponentPoints S i}
    (hc : ∀ v : S, ConnectedSpace (fullCentralizer
      ((Q.localGroup v.val).component (i v)).reductive (y v)).group.X.left) :
    Subsingleton (LocalStableComponents y) := by
  constructor
  intro a b
  funext v
  have := hc v
  exact (Components.model (fullCentralizer
    ((Q.localGroup v.val).component (i v)).reductive (y v)).group
    ).subsingleton_of_connected.elim _ _

theorem subsingleton_localRationalComponents {i : Q.Indices S} {y : Q.ComponentPoints S i}
    (hc : ∀ v : S, ConnectedSpace (fullCentralizer
      ((Q.localGroup v.val).component (i v)).reductive (y v)).group.X.left) :
    Subsingleton (LocalRationalComponents y) := by
  have := subsingleton_localStableComponents (y := y) hc
  exact (localComponentMap_injective y).subsingleton

namespace LocalDescendant

variable (d : LocalDescendant q x k)

/-- Record the component of a test on the kernel, using zero outside the height domain. -/
def testValues (T : GeometricTests ζ S) : T.space →ₗ[ℂ] ((localLiftProjection q x).ker → ℂ) where
  toFun f y := if h : d.pointsEquiv.symm y ∈ Z.domain S k then
    f.val ⟨k, ⟨d.pointsEquiv.symm y, h⟩⟩ else 0
  map_add' f t := by
    funext y
    simp only [Pi.add_apply, Submodule.coe_add]
    split <;> simp
  map_smul' c f := by
    funext y
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply]
    split <;> simp

theorem testValues_apply (f : T.space) (y : Z.domain S k) :
    d.testValues T f (d.pointsEquiv y.val) = f.val ⟨k, y⟩ := by
  simp [testValues, y.property]

/-- The set is specified by equality of the distributions on conjugated tests. -/
def invariantOrbit (a : ↥(D.ΓunipAt k)) : Set ↥(D.ΓunipAt k) :=
  {b | ∃ g : localLifts q x, ∀ f t, ConjugateTest (d.testValues T) g f t →
    D.invariant b.val f = D.invariant a.val t}

variable {D} (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))

include h in
theorem invariantOrbit_eq (a : ↥(D.ΓunipAt k)) : d.invariantOrbit D a = h.orbit a :=
  Set.ext fun b => (h.mem_orbit_iff a b).symm

include h in
theorem invariantOrbit_finite (a : ↥(D.ΓunipAt k)) : (d.invariantOrbit D a).Finite :=
  (d.invariantOrbit_eq h a).symm ▸ h.orbit_finite a

include h in
theorem invariantOrbit_eq_iff (a b : ↥(D.ΓunipAt k)) :
    d.invariantOrbit D a = d.invariantOrbit D b ↔ a ∈ d.invariantOrbit D b := by
  rw [d.invariantOrbit_eq h a, d.invariantOrbit_eq h b]
  let := MulAction.compHom ↥(D.ΓunipAt k) h.action
  exact MulAction.orbit_eq_iff (G := LocalRationalComponents x) (a := a) (b := b)

/-- Sum a function on the full invariant basis once per distinct unipotent label. -/
def invariantOrbitSum (f : D.Γ → ℂ) (a : ↥(D.ΓunipAt k)) : ℂ :=
  ∑ b ∈ (d.invariantOrbit_finite h a).toFinset, f b.val

theorem invariantOrbitSum_eq (f : D.Γ → ℂ) {a b : ↥(D.ΓunipAt k)}
    (ha : a ∈ d.invariantOrbit D b) :
    d.invariantOrbitSum h f a = d.invariantOrbitSum h f b := by
  have he : (d.invariantOrbit_finite h a).toFinset = (d.invariantOrbit_finite h b).toFinset := by
    ext c
    simp only [Set.Finite.mem_toFinset, (d.invariantOrbit_eq_iff h a b).mpr ha]
  unfold invariantOrbitSum
  rw [he]

include h in
theorem invariantOrbit_of_connected (hc : ∀ v : S, ConnectedSpace
    (fullCentralizer ((Q.localGroup v.val).component (q.indicesAt S j v)).reductive
      (x v)).group.X.left) (a : ↥(D.ΓunipAt k)) : d.invariantOrbit D a = {a} := by
  have hs := subsingleton_localRationalComponents (y := x) hc
  rw [d.invariantOrbit_eq h]
  ext b
  constructor
  · rintro ⟨c, rfl⟩
    simp [hs.elim c 1]
  · rintro rfl
    exact ⟨1, by simp⟩

theorem invariantOrbitSum_of_connected (hc : ∀ v : S, ConnectedSpace
    (fullCentralizer ((Q.localGroup v.val).component (q.indicesAt S j v)).reductive
      (x v)).group.X.left) (f : D.Γ → ℂ) (a : ↥(D.ΓunipAt k)) :
    d.invariantOrbitSum h f a = f a.val := by
  have he : (d.invariantOrbit_finite h a).toFinset = {a} := by
    ext b
    simp [d.invariantOrbit_of_connected h hc a]
  simp [invariantOrbitSum, he]

end LocalDescendant
end Descent
end Langlands.Stabilization.Geometric
