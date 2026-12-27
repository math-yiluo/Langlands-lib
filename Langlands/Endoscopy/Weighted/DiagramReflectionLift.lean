import Langlands.Endoscopy.Weighted.DiagramParabolicCover
import Langlands.Endoscopy.Weighted.DiagramDirectionUniqueness

/-! # Computing folded coroots by lifting reflections -/

noncomputable section
open CategoryTheory
open scoped Classical
namespace Langlands.Endoscopy.Weighted
open Nonstandard DiagramRootSymmetry DiagramCentersProof DiagramParameter
open Langlands.LinearAlgebra.RootDatumEllipticDescent

section Reflection

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}

/-- Actions on the original root datum inducing the reflections of the
connected centralizer on the fixed lattice. -/
structure DiagramReflectionLift (C : DiagramAmbient P H G) where
  w : G.I → D.datum.Aut
  lift : ∀ j y, (w j).coweightEquiv.symm (C.g y) = C.g (G.datum.coreflection j y)

namespace DiagramReflectionLift

variable (R : DiagramReflectionLift C) (hb : T.θ.indexEquiv '' D.simple = D.simple)

theorem restrict (j : G.I) (a : D.I) (y : G.Y) :
    diagramRestriction C ((R.w j).indexEquiv a) y =
      diagramRestriction C a (G.datum.coreflection j y) := by
  have h := (R.w j).root'_coweightEquiv a (C.g (G.datum.coreflection j y))
  rw [R.lift, RootPairing.coreflection_same] at h
  exact h

section Fibre
variable [Fintype D.I]

include hb in
theorem column_two (o : DiagramRootOrbit C) (h : ¬o.Multipliable) : C.column o.α = 2 := by
  have ha : o.α ∈ C.fibre o.α := C.mem_fibre.mpr rfl
  rw [DiagramAmbient.column, ← Finset.add_sum_erase _ _ ha, D.datum.pairing_same]
  suffices ∀ c ∈ (C.fibre o.α).erase o.α, D.datum.pairing c o.α = 0 by
    rw [Finset.sum_eq_zero this, add_zero]
  intro c hc
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hc
  have e := C.mem_fibre.mp hm
  have h₁ := C.fibre_pairing_ge hb e hne
  have h₂ := C.fibre_pairing_nonpos hb e hne
  by_contra hn
  have hp : D.datum.pairing c o.α = -1 := by omega
  apply h
  refine ⟨D.datum.reflectionPerm o.α c, fun y => ?_⟩
  change D.datum.toLinearMap (D.datum.root _) (C.g y) = _
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, hp,
    neg_one_smul, sub_neg_eq_add, map_add, LinearMap.add_apply]
  change diagramRestriction C c y + diagramRestriction C o.α y = _
  rw [e, two_mul]

include hb in
theorem norm_value (o : DiagramRootOrbit C) :
    ∃ y, C.g y = o.normCoroot ∧ diagramRestriction C o.α y = C.column o.α := by
  let r : Roots C := ⟨_, o.α, o.indivisible, rfl⟩
  have ho : diagramRestriction C o.α = r.val := rfl
  obtain ⟨y, hy⟩ := (C.fixed _).mpr (show diagramTwist (D := D) T.θ o.normCoroot =
    o.normCoroot from orbitSum_fixed T.θ o.α)
  refine ⟨y, hy, ?_⟩
  have hh := o.norm.on_fixed C y
  rw [hy, DiagramRootOrbit.normCoroot, pi_diagramNorm T.quotient, map_nsmul, nsmul_eq_mul] at hh
  have hχ : D'.datum.toLinearMap o.χ (T.π (D.datum.coroot o.α)) = C.column o.α := by
    rw [← C.rootNorm_apply hb ho o.norm, C.rootNorm_val, C.lifts_eq ho, map_sum,
      LinearMap.sum_apply]
    rfl
  rw [hχ] at hh
  exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr o.length_pos.ne') hh.symm

include hb in
theorem neg_norm (o : DiagramRootOrbit C) (j : G.I)
    (he : ∀ y, diagramRestriction C o.α (G.datum.coreflection j y) = -diagramRestriction C o.α y) :
    (R.w j).coweightEquiv.symm o.normCoroot = -o.normCoroot := by
  let := D.datum.indexNeg
  let r : Roots C := ⟨_, o.α, o.indivisible, rfl⟩
  have ho : diagramRestriction C o.α = r.val := rfl
  rw [← C.corootNorm_eq hb ho, C.corootNorm_val, C.lifts_eq ho, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_equiv ((R.w j).indexEquiv.trans (Equiv.neg _)) ?_ ?_
  · intro i
    have h (x : G.Y) : diagramRestriction C (-(R.w j).indexEquiv i) x =
        -diagramRestriction C i (G.datum.coreflection j x) := by
      rw [← R.restrict]
      change D.datum.toLinearMap (D.datum.root (D.datum.reflectionPerm _ _)) (C.g x) = _
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
        map_neg, LinearMap.neg_apply]
      rfl
    rw [C.mem_fibre, C.mem_fibre]
    constructor
    · intro e
      exact LinearMap.ext fun x => by rw [Equiv.trans_apply, Equiv.neg_apply, h, e, he, neg_neg]
    · intro e
      exact LinearMap.ext fun x => by
        have hx := DFunLike.congr_fun e (G.datum.coreflection j x)
        rw [Equiv.trans_apply, Equiv.neg_apply, h, RootPairing.coreflection_same, he] at hx
        exact neg_injective hx
  · intro i _
    rw [Equiv.trans_apply, Equiv.neg_apply, RootPairing.indexNeg_neg, RootPairing.coroot_reflectionPerm,
      RootPairing.coreflection_apply_self, neg_neg, coroot_indexEquiv]

include hb R in
theorem coroot_formula (o : DiagramRootOrbit C) (j : G.I) (n : ℤ) (hn : n ≠ 0)
    (hr : ∀ y, G.datum.root' j y = n * diagramRestriction C o.α y) :
    (n * C.column o.α) • C.g (G.datum.coroot j) = (2 : ℤ) • o.normCoroot := by
  have h (y) : diagramRestriction C o.α (G.datum.coreflection j y) =
      -diagramRestriction C o.α y := by
    apply mul_left_cancel₀ hn
    rw [mul_neg, ← hr, ← hr, RootPairing.coreflection_apply, map_sub, map_zsmul,
      G.datum.root_coroot_two, smul_eq_mul]
    ring
  obtain ⟨y, hy, he⟩ := norm_value hb o
  have e := R.lift j y
  rw [hy, R.neg_norm hb o j h, RootPairing.coreflection_apply, hr, he, map_sub,
    map_zsmul, hy] at e
  rw [eq_sub_iff_add_eq, neg_add_eq_sub, sub_eq_iff_eq_add] at e
  rw [e, two_smul]

end Fibre

include hb R in
/-- The orbit sum is reversed by the lifted reflection. Its Cartan
column sum then determines the normalization of the coroot. -/
theorem folding {K : Type} [Field K] {ε : D'.X →+ Additive Kˣ}
    (hc : HasDiagramCentralizerRoots C ε) : DiagramFolding C := by
  let := Fintype.ofFinite D.I
  constructor
  · intro o β h
    exact C.period_eq hb (LinearMap.ext h).symm
  · intro o j h
    have e := R.coroot_formula hb o j 1 one_ne_zero (by simpa only [one_mul] using h)
    rw [one_mul] at e
    split
    · next hm =>
      obtain ⟨β, hβ⟩ := hm
      rw [(C.double_column hb hβ).1, one_smul, two_smul] at e
      rw [e, two_smul]
    · next hm =>
      rw [column_two hb o hm] at e
      rw [one_smul]
      exact smul_right_injective D.Y (show (2 : ℤ) ≠ 0 from by decide) e
  · intro o j h
    have e := R.coroot_formula hb o j 2 (by decide) h
    have hj : G.datum.root' j ∈ Set.range G.datum.root' := ⟨_, rfl⟩
    rw [hc] at hj
    obtain ⟨β, _, hβ⟩ := hj
    have hβ : ∀ y, diagramRestriction C β y = 2 * diagramRestriction C o.α y :=
      fun y => (DFunLike.congr_fun (show diagramRestriction C β = G.datum.root' j from hβ)
        y).trans (h y)
    rw [(C.double_column hb hβ).1, mul_one] at e
    exact smul_right_injective D.Y (show (2 : ℤ) ≠ 0 from by decide) e

end DiagramReflectionLift
end Reflection

open Langlands.LinearAlgebra.DominantTriangular

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {s a h b g v : DiagramPinned F K} {L : DiagramLieData s a h b g}

/-- Construct the parabolic cover using actions of lifted reflections and
the centralizer roots in place of separate folding formulas. -/
def DiagramParabolicCover.ofReflections
    (π : v.group ⟶ g.group) (κ : RootPairing.Equiv L.E.datum v.datum.datum)
    (index : v.datum.I ≃ g.datum.I)
    (cover : IsDiagramLieCover v.pin g.pin π (L.C.e.comp κ.coweightEquiv.toLinearMap) index)
    (based : ∀ i, i ∈ v.datum.simple ↔ index i ∈ g.datum.simple)
    (positive : ∀ j ∈ g.datum.simple, ∃ α, L.D.datum.root α ∈ positiveCone L.D.datum L.D.base ∧
      g.datum.datum.root' j = (L.D.datum.root' α).comp L.C.g)
    (twist : L.T.θ.indexEquiv '' L.D.simple = L.D.simple)
    (indivisible : ∀ i, ¬DiagramHasHalfRoot L.C (L.P.ambient i))
    (period : ∀ i, Function.minimalPeriod L.T.θ.indexEquiv (L.P.ambient i) = L.P.d i)
    (R : DiagramReflectionLift L.C) {ε : s.datum.X →+ Additive Kˣ}
    (hc : HasDiagramCentralizerRoots L.C ε) : DiagramParabolicCover L v :=
  ⟨π, κ, index, cover, based, R.folding twist hc, positive, twist, indivisible, period⟩

end Langlands.Endoscopy.Weighted
