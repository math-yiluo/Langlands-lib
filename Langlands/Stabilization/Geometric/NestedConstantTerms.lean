import Langlands.Stabilization.Geometric.CuspidalReduction
import Langlands.Endoscopy.SimultaneousTransfer.NestedLevi
import Langlands.Endoscopy.SimultaneousTransfer.LocalDiagram
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof

/-! # Cuspidal constant terms and their transfers away from the weighted place -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions

universe u v w t

namespace Langlands.Stabilization.Geometric

variable {H : Type t} [AddCommGroup H] [Module ℂ H] {C : Submodule ℂ H}

/-- A restriction to an orbital quotient preserving a specified cuspidality condition. -/
structure CuspidalRestriction (C : Submodule ℂ H) (A : Tests.{u,v}) (P : Submodule ℂ A.Q) where
  res : H →ₗ[ℂ] A.Q
  cusp : ∀ f ∈ C, res f ∈ P

/-- A family of direct constant terms through excluded local Levis vanishes
on the local subspace of M-cuspidal tests. -/
theorem CuspidalFamily.direct_zero {I Λ J : Type*} (D : CuspidalFamily I Λ) (i : I)
    {Y : J → Type*} [∀ p, AddCommGroup (Y p)] [∀ p, Module ℂ (Y p)]
    (a : ∀ p, D.H i →ₗ[ℂ] Y p)
    (ha : ∀ p, ∃ l : D.localLevi i, ¬D.contains i l ∧
      ∃ j : D.A i l →ₗ[ℂ] Y p, ∀ f, a p f = j (D.constantTerm i l f)) :
    ∀ f ∈ D.spaces i, ∀ p, a p f = 0 := by
  intro f hf p
  obtain ⟨l, hl, j, hj⟩ := ha p
  rw [hj, mem_cuspidal.mp hf l hl, map_zero]

namespace CuspidalRestriction

variable {A : Tests.{u,v}} {P : Submodule ℂ A.Q} (R : CuspidalRestriction C A P)

/-- Representatives with prescribed values at arbitrary linear forms on the quotient. -/
theorem lift {Γ : Type*} (d : A.Q →ₗ[ℂ] (Γ → ℂ)) (f : H) :
    ∃ y : A.Test, d (A.classOf y) = d (R.res f) ∧ (f ∈ C → A.classOf y ∈ P) := by
  obtain ⟨y, hy⟩ := A.kernel.mkQ_surjective (R.res f)
  change A.classOf y = R.res f at hy
  exact ⟨y, congrArg d hy, fun hf => hy.symm ▸ R.cusp f hf⟩

/-- The row matching criterion forces a restricted transfer to vanish on
classes with zero constant term. No transfer on the smaller group is used. -/
theorem zero_of_restricts {B D E : Tests.{u,v}} {m : Matching A B} {n : Matching D E}
    {c : A.Q →ₗ[ℂ] D.Q} {r : B.Q →ₗ[ℂ] E.Q} {T : A.Q →ₗ[ℂ] B.Q}
    (h : m.Restricts n c r) (ht : m.IsTransfer T) {x : A.Q} (hx : c x = 0) : r (T x) = 0 := by
  obtain ⟨s, sep, rows⟩ := h
  apply sep
  intro k hk
  obtain ⟨j, b, w, hr, hw, -⟩ := rows k hk
  rw [hr, ht.eval_apply, map_zero, Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply]
  have hz : ∀ i ∈ (m.coeff j).support, (m.coeff j i • A.eval i) x = 0 := by
    intro i hi
    rw [LinearMap.smul_apply, hw i hi x, hx, map_zero, smul_zero]
  rw [Finset.sum_eq_zero hz, mul_zero]

private theorem mem_cusp (D : Diagram.{u,v,w}) (x : D.source.Q) :
    x ∈ D.cuspidal ↔ ∀ p, D.constant p x = 0 := by
  simp only [Diagram.cuspidal, Submodule.mem_iInf, LinearMap.mem_ker]

section Nonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
    (Z : LocalFamily.{u,w} F) (laws : DescentLaws.{u})

/-- Transitivity of normalized constant terms. For each proper Levi in the
local diagram the direct constant term must be excluded by the source
cuspidality condition. -/
def constant (L : SourceLevi X Z.X) (direct : ∀ p, SourceLevi X (Z.M p))
    (nested : ∀ p, L.L.Nested (Z.sourceLevi p).L (direct p).L)
    (q : H →ₗ[ℂ] X.tests.Q) (vanish : ∀ f ∈ C, ∀ p, (direct p).constant laws (q f) = 0) :
    CuspidalRestriction C Z.X.tests (Z.diagram laws).cuspidal where
  res := (L.constant laws).comp q
  cusp f hf := by
    apply (mem_cusp (Z.diagram laws) _).mpr
    intro p
    exact (L.constant_nested (Z.sourceLevi p) (direct p) (nested p) laws (q f)).trans
      (vanish f hf p)

variable (R₀ : RowLaws.{u}) (hc : Z.Compatible) (top : Z.TopExists)

include hc in
theorem transfer_cuspidal (e : Z.Ell) {x : Z.X.tests.Q}
    (hx : x ∈ (Z.diagram R₀.toDescentLaws).cuspidal) :
    (Z.main e).transfer R₀.toDescentLaws (top e) x ∈
      (Z.diagram R₀.toDescentLaws).stableCuspidal e := by
  have ht := (Z.main e).isTransfer R₀.toDescentLaws (top e)
  refine ⟨(Submodule.mem_iInf _).mpr fun r => ?_, (Submodule.mem_iInf _).mpr fun r => ?_⟩
  · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (Z.proper e r)
    obtain ⟨a, ha, -⟩ := (Z.sym (Z.pair e r)).one
    obtain ⟨g, k, hk⟩ := hc.action e r p hp a ha
    have hr := (Z.main e).relevant R₀ (Z.lower p _ hp) (Z.sourceLevi p) (Z.targetLevi e r)
      a (hc.relevant e r p hp) g k hk
    have hz : (Z.sourceLevi p).constant R₀.toDescentLaws x = 0 :=
      (mem_cusp (Z.diagram R₀.toDescentLaws) x).mp hx p
    apply LinearMap.mem_ker.mpr
    apply (a.action R₀.toDescentLaws).injective
    exact (zero_of_restricts hr ht hz).trans (map_zero (a.action R₀.toDescentLaws)).symm
  · have hr := (Z.main e).irrelevant R₀ (Z.other e r) (hc.irrelevant e r)
    exact LinearMap.congr_fun (rowRestriction.2 _ _ _ _ _ hr _ ht) x

/-- Stable transfer to a top coordinate in the local diagram. -/
def stable (h : Z.Compatible) (e : Z.Ell)
    (B : CuspidalRestriction C Z.X.tests (Z.diagram R₀.toDescentLaws).cuspidal) :
    CuspidalRestriction C (Z.Y (Z.top e)).tests ((Z.diagram R₀.toDescentLaws).stableCuspidal e) where
  res := ((Z.main e).transfer R₀.toDescentLaws (top e)).comp B.res
  cusp f hf := transfer_cuspidal Z R₀ h top e (B.cusp f hf)

/-- A proper local coordinate uses transfer after a proper constant term.
On the given cuspidal subspace it vanishes, so any target cuspidality test works. -/
def lower (low : Z.LowerExists) (p : Z.Proper) (i : Z.Plus) (h : Z.label i = some p)
    (B : CuspidalRestriction C Z.X.tests (Z.diagram laws).cuspidal)
    (P' : Submodule ℂ (Z.Y i).tests.Q) : CuspidalRestriction C (Z.Y i).tests P' where
  res := ((Z.lower p i h).transfer laws (low p i h)).comp
    (((Z.sourceLevi p).constant laws).comp B.res)
  cusp f hf := by
    have hz : (Z.sourceLevi p).constant laws (B.res f) = 0 :=
      (mem_cusp (Z.diagram laws) _).mp (B.cusp f hf) p
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero]
    exact P'.zero_mem

end Nonarchimedean

end CuspidalRestriction

end Langlands.Stabilization.Geometric
