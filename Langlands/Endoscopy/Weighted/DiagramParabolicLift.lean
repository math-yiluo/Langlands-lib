import Langlands.Endoscopy.Weighted.DiagramParabolicDirection

/-! # Lifting an original parabolic direction to the barred cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory GroupScheme LocalDuality Nonstandard CentralProjection
open Langlands.LinearAlgebra.DominantTriangular
open DiagramActionsProof DiagramCentersProof

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g v : DiagramPinned F K} {L : DiagramLieData m a h b g}

/-- Compatibility of the pinned ambient cover, the folding data and
the positive roots inherited from the original Borel. -/
structure DiagramParabolicLift (L : DiagramLieData m a h b g) (v : DiagramPinned F K) where
  π : v.group ⟶ g.group
  e : L.E.Y ≃ₗ[ℤ] v.datum.Y
  index : v.datum.I ≃ g.datum.I
  cover : IsDiagramLieCover v.pin g.pin π (L.C.e.comp e.symm.toLinearMap) index
  based : ∀ i, i ∈ v.datum.simple ↔ index i ∈ g.datum.simple
  roots : DiagramRootCover L.C
  folding : DiagramFolding L.C
  positive : ∀ j ∈ g.datum.simple, ∃ α, L.D.datum.root α ∈ positiveCone L.D.datum L.D.base ∧
    g.datum.datum.root' j = (L.D.datum.root' α).comp L.C.g

namespace DiagramParabolicLift

section Projection

variable {G : BasedDatum.{0,0,0}}

private theorem stable (s : G.datum.Aut) {z : G.Y} (hz : z ∈ corootLattice G) :
    s.coweightEquiv.symm z ∈ corootLattice G := by
  change z ∈ Submodule.span ℤ (Set.range G.datum.coroot) at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [DiagramForwardEllipticLeviProof.coweight_symm_coroot (P := G)]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul n x _ hx => rw [map_smul]; exact Submodule.smul_mem _ n hx

/-- Remove the central part after multiplication by the Weyl group
order. All root evaluations are multiplied by the same positive integer. -/
theorem project (y : G.Y) :
    ∃ (z : G.Y) (k : ℕ), 0 < k ∧ z ∈ corootLattice G ∧
      (∀ i, G.datum.root' i z = k • G.datum.root' i y) ∧
      ∀ s : G.datum.Aut, s.coweightEquiv.symm y = y → s.coweightEquiv.symm z = z := by
  let P := G.datum.flip
  have := Langlands.Ngo.finite_weylGroup P
  let := Fintype.ofFinite P.weylGroup
  let k := Nat.card P.weylGroup
  let N := P.weylGroupRootRep.norm
  let z := k • y - N y
  have hk : 0 < k := Nat.card_pos
  have hz : z ∈ corootLattice G := sub_norm_mem_coroot G y
  have eval (i) : G.datum.root' i z = k • G.datum.root' i y := by
    unfold z
    rw [map_sub, map_nsmul, show G.datum.root' i (N y) = 0 from
      mem_centralLattice.mp (norm_mem_central G y) i, sub_zero]
  refine ⟨z, k, hk, hz, eval, fun s hs => ?_⟩
  have hc : s.coweightEquiv.symm z - z ∈ centralLattice G := by
    refine mem_centralLattice.mpr fun i => ?_
    obtain ⟨j, rfl⟩ := s.indexEquiv.surjective i
    rw [map_sub, s.root'_coweightEquiv, eval, eval]
    have he := s.root'_coweightEquiv j y
    rw [hs] at he
    rw [he, sub_self]
  have hr : s.coweightEquiv.symm z - z ∈ corootLattice G :=
    Submodule.sub_mem _ (stable (G := G) s hz) hz
  have he : (k : ℤ) • (s.coweightEquiv.symm z - z) = 0 := by
    rw [natCast_zsmul]
    exact (norm_central G _ hc).symm.trans (norm_kills_span P _ hr)
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by exact_mod_cast hk.ne'))

end Projection

/-- Centrality in the quotient detects exactly the barred endoscopic
roots that must vanish in the fixed torus. -/
theorem central_iff (y : g.datum.Y) :
    L.T.π (L.C.g y) ∈ centralLattice m.datum ↔
      ∀ i, g.datum.datum.root' (L.C.barredIndex i) y = 0 := by
  refine ⟨fun hc i => ?_, pi_g_mem_central L.C y⟩
  have hi := mem_centralLattice.mp hc (L.C.firstIndex i)
  have hsum : diagramRootSum (D := L.D) L.T.θ (L.P.d i) (L.P.ambient i) (L.C.g y) =
      (L.P.d i : ℤ) * L.D.datum.root' (L.P.ambient i) (L.C.g y) := by
    simp only [diagramRootSum, DiagramCentersProof.twist_pow_fixed (g_fixed L.C y),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hp : 0 < (L.P.row i).secondRootFactor * (L.P.row i).normFactor := by
    cases L.P.row i <;> decide
  rw [L.C.first, hsum, nsmul_eq_mul] at hi
  have he := (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hp.ne')
  rw [L.C.barred, (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (L.P.positive i).ne'),
    smul_zero]

/-- Projection to the coroot lattice preserves rationality on the
central directions, even though the ambient pinned actions may differ. -/
theorem rational {y z : g.datum.Y}
    (cy : L.T.π (L.C.g y) ∈ centralLattice m.datum)
    (cz : L.T.π (L.C.g z) ∈ centralLattice m.datum)
    (hz : ∀ s : g.datum.datum.Aut, s.coweightEquiv.symm y = y → s.coweightEquiv.symm z = z)
    (σ : K ≃ₐ[F] K)
    (hy : (pinningStar m.pin σ).val.coweightEquiv.symm (L.T.π (L.C.g y)) = L.T.π (L.C.g y)) :
    (pinningStar m.pin σ).val.coweightEquiv.symm (L.T.π (L.C.g z)) = L.T.π (L.C.g z) := by
  obtain ⟨t⟩ := L.transport σ
  have he := t.quotient (L.C.g y)
  rw [t.fixed, cw_symm_mul t.w'.val, hy, weyl_central (Q := m.datum) t.w'.property cy] at he
  have hi := (diagramTorus.{0} L.T.θ L.T.n L.T.π L.T.quotient).1
  have hf := hz _ (L.C.inj_g (hi (g_fixed L.C _) (g_fixed L.C _) he))
  have hq := t.quotient (L.C.g z)
  rw [t.fixed, hf] at hq
  exact (weyl_mul_central (Q := m.datum) t.w'.property
    (pinningStar m.pin σ).val ⟨_, cz⟩).symm.trans hq.symm

variable (q : DiagramParabolicLift L v)

/-- Lift a dominant original cocharacter with rational central image in the
quotient. The root formula also identifies the zero face of the lift. -/
theorem direction (x : L.D.Y)
    (hd : ∀ i ∈ L.D.simple, 0 ≤ L.D.datum.root' i x)
    (hf : diagramTwist (D := L.D) L.T.θ x = x)
    (hc : L.T.π x ∈ centralLattice m.datum)
    (hr : ∀ σ : K ≃ₐ[F] K, (pinningStar m.pin σ).val.coweightEquiv.symm (L.T.π x) = L.T.π x) :
    ∃ (d : DiagramParabolicDirection L v) (y : g.datum.Y) (k : ℕ),
      d.π = q.π ∧ d.e = q.e ∧ d.index = q.index ∧ L.C.g y = x ∧ 0 < k ∧
      ∀ j, g.datum.datum.root' j (L.C.e (d.e.symm d.ν)) = k • g.datum.datum.root' j y := by
  obtain ⟨y, rfl⟩ := (L.C.fixed x).mpr hf
  obtain ⟨z, k, hk, hz, eval, stable⟩ := project (G := g.datum) y
  have hz' : z ∈ LinearMap.range L.C.e := L.C.cover.symm ▸ hz
  obtain ⟨u, rfl⟩ := hz'
  have hface (i) : g.datum.datum.root' (L.C.barredIndex i) (L.C.e u) = 0 := by
    rw [eval, (central_iff (L := L) y).mp hc, smul_zero]
  have hdom (i) (hi : i ∈ v.datum.simple) : 0 ≤ v.datum.datum.root' i (q.e u) := by
    obtain ⟨α, hα, he⟩ := q.positive (q.index i) ((q.based i).mp hi)
    have hh : g.datum.datum.root' (q.index i) (L.C.e u) = v.datum.datum.root' i (q.e u) := by
      refine Eq.trans ?_ (q.cover.roots i (q.e u))
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      rfl
    rw [← hh, eval, he, LinearMap.comp_apply]
    exact nsmul_nonneg (DiagramParabolicDirection.nonneg (P := L.D)
      (f := L.D.datum.toLinearMap.flip (L.C.g y)) hd hα) _
  have hr' (σ : K ≃ₐ[F] K) := rational (L := L) hc
    ((central_iff (L := L) _).mpr hface) stable σ (hr σ)
  let d : DiagramParabolicDirection L v :=
    { π := q.π, e := q.e, index := q.index, cover := q.cover, based := q.based
      ν := q.e u, dominant := hdom
      rational := fun σ => by rw [LinearEquiv.symm_apply_apply, ← L.C.lift]; exact hr' σ
      face := fun i => by rw [LinearEquiv.symm_apply_apply]; exact hface i
      coroot := DiagramParabolicDirection.coroot_of_folding q.roots q.folding }
  refine ⟨d, y, k, rfl, rfl, rfl, rfl, hk, fun j => ?_⟩
  change g.datum.datum.root' j (L.C.e (q.e.symm (q.e u))) = _
  rw [LinearEquiv.symm_apply_apply, eval]

end DiagramParabolicLift
end Langlands.Endoscopy.Weighted
