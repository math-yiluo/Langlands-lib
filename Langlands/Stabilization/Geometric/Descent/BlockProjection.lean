import Langlands.Stabilization.Geometric.Descent.BlockRecursion
import Langlands.Stabilization.Geometric.Descent.RawProjection

/-! # Elliptic orbital coefficients and central projection in assembled blocks -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open DistributionBasis.Block

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (L : ∀ p c, D.Block p c)

namespace CoefficientFamilies

variable (C : CoefficientFamilies.{u,v,w,r} D)

/-- On an elliptic input, the coefficient of an orbital vector is characterized
by subtracting its contribution and testing membership in the other orbital span. -/
theorem orbital_remainder_iff (h : C.EllipticInputs) (a : ζ.OrbitalClass S) (z : ℂ) :
    ((D.A (D.orbital a).1).repr.symm (C.invariant .elliptic (D.orbital a).1)).val -
      z • D.invariant (D.orbital a) ∈ D.orbitalSpan (D.orbital a).1 {b | b ≠ a} ↔
    C.aEll (D.orbital a) = z := by
  generalize he : D.orbital a = e
  rcases e with ⟨p,i⟩
  change (((D.A p).repr.symm (C.invariant .elliptic p) - z • D.A p i : D.U p).val ∈
    D.orbitalSpan p {b | b ≠ a}) ↔ C.invariant .elliptic p i = z
  rw [D.mem_orbitalSpan]
  simp only [map_sub, LinearEquiv.apply_symm_apply, map_smul, Finsupp.sub_apply,
    Finsupp.smul_apply, Module.Basis.repr_self_apply, smul_eq_mul]
  constructor
  · intro hs
    by_contra hn
    obtain ⟨b, hb, hba⟩ := hs i (by simpa using sub_ne_zero.mpr hn)
    exact hb (D.orbital.injective (hba.trans he.symm))
  · intro hz j hj
    by_cases hij : i = j
    · subst j
      simp [hz] at hj
    have hne : C.invariant .elliptic p j ≠ 0 := by simpa [hij] using hj
    obtain ⟨b, _, hb⟩ := (h.1 ⟨p,j⟩ hne).1
    refine ⟨b, fun hba => ?_, hb⟩
    subst b
    exact hij (Sigma.mk.inj_iff.mp (he.symm.trans hb)).2.eq

theorem onBlocks_aEll (h : C.EllipticInputs) (a : ζ.OrbitalClass S) :
    (C.onBlocks L).aEll ((assemble L).orbital a) = C.aEll (D.orbital a) := by
  apply ((C.onBlocks L).orbital_remainder_iff ((C.onBlocks_inputs L).mpr h) a _).mp
  rw [onBlocks_input, assemble_orbital, assemble_orbitalSpan]
  exact (C.orbital_remainder_iff h a _).mpr rfl

end CoefficientFamilies

namespace Descent

attribute [local instance] GeometricTests.partTopology

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {V : GeometricTests χ S} {A B : DistributionBasis χ S V}
    {K : ∀ i, Levels (G.component i).G} {a : χ.OrbitalClass S}
    (h : ∀ c, A.invariant (A.orbital c) = B.invariant (B.orbital c))

/-- Relabel a row when all normalized orbital forms are preserved. -/
def InvariantRow.relabel (h : ∀ c, A.invariant (A.orbital c) = B.invariant (B.orbital c))
    (y : InvariantRow A) : InvariantRow B where
  rep := y.rep
  measure := y.measure
  ratio := y.ratio
  realizes := by
    refine ⟨y.realizes.represents, y.realizes.integrable, fun f => ?_⟩
    rw [y.realizes.value_eq, h]
  raw := y.raw

/-- Preserve the rational pairs and all multiplicities of a finite expansion. -/
def InvariantExpansion.relabel (h : ∀ c, A.invariant (A.orbital c) = B.invariant (B.orbital c))
    (Y : InvariantExpansion A (A.orbital a) K) :
    InvariantExpansion B (B.orbital a) K where
  I := Y.I
  row j := (Y.row j).relabel h
  label j := congrArg B.orbital (A.orbital.injective (Y.label j))
  meets := Y.meets
  unique := Y.unique
  covers p hp := Y.covers p (congrArg A.orbital (B.orbital.injective hp))

namespace RawInvariant

variable {f : RawInvariant χ S} {C : CoefficientFamilies.{u,v,w,r} A}
    {C' : CoefficientFamilies.{u,v,w,r} B}

include h in
theorem Projection.relabel (hp : f.Projection C (A.orbital a) K)
    (he : C.aEll (A.orbital a) = C'.aEll (B.orbital a)) :
    f.Projection C' (B.orbital a) K := by
  obtain ⟨Y, hY⟩ := hp.finite
  refine ⟨⟨Y.relabel h, hY⟩, ?_, ?_⟩
  · intro y hy hm
    exact hp.support (y.relabel (fun c => (h c).symm))
      (congrArg A.orbital (B.orbital.injective hy)) hm
  · intro X hX
    exact he.symm.trans (hp.projects (X.relabel (fun c => (h c).symm)) hX)

theorem onBlocks_projection (B : ∀ p c, A.Block p c) (hc : C.EllipticInputs) :
    f.Projection (C.onBlocks B) ((assemble B).orbital a) K ↔
      f.Projection C (A.orbital a) K :=
  ⟨fun hp => hp.relabel (assemble_orbital B) (C.onBlocks_aEll B hc a),
    fun hp => hp.relabel (fun c => (assemble_orbital B c).symm) (C.onBlocks_aEll B hc a).symm⟩

end RawInvariant
end Descent
end Langlands.Stabilization.Geometric
