import Langlands.Stabilization.Geometric.Descent.IndexedLifts
import Langlands.Stabilization.Geometric.Descent.RawProjection
import Langlands.Stabilization.Geometric.UnipotentCentralProjection

/-! # The central projection on a component of the unipotent locus -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.UnipotentIndices

variable {F : Type u} [Field F] [NumberField F] {H Q : GlobalKGroup F}
    {q : GlobalCentralExtension H Q} {ζ : q.globalKernel.Character}
    {S : Finset (Place F)} {l : H.Index} {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {K : ∀ i, Levels (H.component i).G}

namespace Ratios

variable (M : Ratios D l hb hS) (a : RawInvariant ζ S)

def coefficients (b : ↥(UnipotentIndices H S l)) : ℂ := a (M.lifts.rep b) (M.measure b)

def row (b : ↥(UnipotentIndices H S l)) : InvariantRow D where
  rep := M.lifts.rep b
  measure := M.measure b
  ratio := M.ratio b
  realizes := M.realizes b
  raw := M.coefficients a b

theorem factorClass (b : ↥(UnipotentIndices H S l)) :
    (M.lifts.rep b).unipotentFactorClass = ⟨l, b.val⟩ := by
  change (⟨l, ConjClasses.mk (H.rationalAt S l (1⁻¹ * rep b))⟩ :
    Σ i, ConjClasses (H.ComponentPoints S (H.indices S i))) = _
  rw [inv_one, one_mul, mk_rep]

variable (hK : ∀ i, HyperspecialOutside S (K i))

include hK in
theorem covers_factorClass (p : RationalOrbit ζ S)
    (hp : D.orbital p.orbitalClass ∈ D.ΓunipAt (H.indices S l)) :
    ∃ b, (M.lifts.rep b).unipotentFactorClass = p.unipotentFactorClass := by
  have hi : p.i = l := H.oneToOne S hS (p.indices_eq_of_mem_unipAt hp)
  subst l
  have hu := (p.normalize_outside (hK p.i) (D.ΓunipAt_subset _ hp)).1
  exact ⟨⟨_, p.s⁻¹ * p.x, hu, rfl⟩, M.factorClass _⟩

variable [Fintype ↥(UnipotentIndices H S l)] (hu : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hm : ∀ b : ↥(UnipotentIndices H S l), ∃ g, ConjugatesOutside S (K l) (rep b) g)

/-- The representatives for a label are exactly the indexed pure rows with that label. -/
def expansion (e : ↥(D.ΓunipAt (H.indices S l))) : InvariantExpansion D e.val K where
  I := {b // D.orbital (M.lifts.rep b).orbitalClass = e.val}
  row j := M.row a j.val
  label j := j.property
  meets j := hm j.val
  unique j j' h := by
    have hh := ((hu q D K hK).1 (M.lifts.rep j.val) (M.lifts.unip j.val)).2.2.2
      (M.lifts.rep j'.val) (M.lifts.unip j'.val)
    have he := hh.mp h
    rw [M.factorClass, M.factorClass] at he
    exact Subtype.ext (Subtype.ext (eq_of_heq (Sigma.mk.inj he).2))
  covers p hp _ := by
    have hp' : D.orbital p.orbitalClass ∈ D.ΓunipAt (H.indices S l) := hp.symm ▸ e.property
    obtain ⟨b, hb'⟩ := M.covers_factorClass hK p hp'
    have hs := (((hu q D K hK).1 (M.lifts.rep b) (M.lifts.unip b)).2.2.2
      p (D.ΓunipAt_subset _ hp')).mpr hb'
    exact ⟨⟨b, (congrArg D.orbital (hs.orbitalClass_eq (a := M.lifts.rep b) (b := p))).trans hp⟩, hs⟩

variable {C : CoefficientFamilies.{u,v,w,r} D}

include hK hu hm in
theorem projectsAt (e : ↥(D.ΓunipAt (H.indices S l))) (ha : a.Projection C e.val K) :
    M.lifts.ProjectsAt C (M.coefficients a) e.val := by
  let Y := M.expansion a hK hu hm e
  have h := ha.projects Y (fun _ => rfl)
  rw [InvariantExpansion.Projects] at h
  rw [DistributionBasis.UnipotentLifts.projectsAt_iff]
  rw [h, Finset.sum_subtype _ (p := fun b => D.orbital (M.lifts.rep b).orbitalClass = e.val)
    (fun _ => by simp)]
  apply Finset.sum_congr rfl
  intro j _
  have hs := ((hu q D K hK).1 (M.lifts.rep j.val) (M.lifts.unip j.val)).2.2.1
  change (Nat.card ((M.lifts.rep j.val).pair.unitStabilizer S q.kernel
    (K (M.lifts.rep j.val).i)) : ℂ)⁻¹ * _ * _ = _
  rw [hs, Nat.cast_one, inv_one, one_mul]
  rfl

include hK hu hm in
theorem projection (hi : C.EllipticInputs)
    (hell : ∀ b, M.coefficients a b ≠ 0 → (H.component l).Elliptic 1)
    (ha : ∀ e : ↥(D.ΓunipAt (H.indices S l)), e.val ∈ D.Γell → D.admissibleΓ e.val →
      a.Projection C e.val K) : RowProjection M.lifts C (M.coefficients a) (H.indices S l) where
  inputs := hi
  elliptic := hell
  projects e he hadm := M.projectsAt a hK hu hm e (ha e he hadm)

end Ratios
end Langlands.Stabilization.Geometric.Descent.UnipotentIndices
