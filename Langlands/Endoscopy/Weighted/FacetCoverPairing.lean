import Langlands.Endoscopy.Weighted.FacetCoverGraph
import Langlands.Endoscopy.Weighted.FacetTransporterMulProof

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.CoverComparison

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {I : Type i} [Finite I]
  {β : Module.Basis I ℤ (Chart.corootModule R)} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {J : GroupScheme (Spec (CommRingCat.of F))} {p : J ⟶ C.G}
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'} {E : Chart R Q}
  {J' : GroupScheme (Spec (CommRingCat.of L))} {p' : J' ⟶ E.G}
  (S : C.CoverGenerators p β) (T : E.CoverGenerators p' β)

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L
local notation "Ψ" => C.p.toSplitPinning.rootDatum
local notation "ι" => C.p.toSplitPinning.rootIndex
local notation "Γ" => Gal(K/F)
local notation "Γ'" => Gal(K'/L)

variable {S T} (h : Signs S T) (m : Link S T)

private def Aligned (C : Chart R P) (E : Chart R Q) (p : J ⟶ C.G) (p' : J' ⟶ E.G)
    (g : Points K J) (g' : Points K' J') : Prop :=
  C.PairedWords E (g ≫ p.hom.hom) (g' ≫ p'.hom.hom)

private theorem Aligned.mul {g x : Points K J} {g' x' : Points K' J'}
    (hg : Aligned C E p p' g g') (hx : Aligned C E p p' x x') :
    Aligned C E p p' (g * x) (g' * x') := by
  unfold Aligned
  rw [MonObj.mul_comp, MonObj.mul_comp]
  exact Chart.PairedWords.mul hg hx

private theorem tori_one : C.TamePairedTori E 1 1 := by
  intro χ
  refine ⟨1, 1, ?_, ?_, SameGradedTerm.one⟩ <;>
    (rw [Lie.characterValue, MonObj.one_comp, map_one]; rfl)

private theorem aligned_one : Aligned C E p p' 1 1 := by
  refine ⟨1, 1, [], fun _ => 1, fun _ => 1, ?_, ?_, by simp, tori_one⟩ <;>
    simp [Chart.point, MonObj.one_comp]

variable (S T)

omit [Finite I] in
private theorem aligned_cor (a : R) (u : B.tameFieldˣ) (v : B'.tameFieldˣ)
    (hu : SameGradedTerm P.graded Q.graded u.val v.val) :
    Aligned C E p p' (S.cor a (tame B u)) (T.cor a (tame B' v)) := by
  obtain ⟨s, es, hs⟩ := S.projects a (tame B u)
  obtain ⟨t, et, ht⟩ := T.projects a (tame B' v)
  refine ⟨s, t, [], fun _ => 1, fun _ => 1, by simpa using es, by simpa using et, by simp, ?_⟩
  intro χ
  refine ⟨_, _, ?_, ?_, SameGradedTerm.zpow hu (D.datum.coroot' a χ)⟩
  · rw [hs, Units.val_zpow_eq_zpow_val]
    exact (Chart.tame_coe_zpow u.val _).symm
  · rw [ht, Units.val_zpow_eq_zpow_val]
    exact (Chart.tame_coe_zpow v.val _).symm

private theorem aligned_tor (x : I → B.tameFieldˣ) :
    Aligned C E p p' (tor S x) (transfer P T x) := by
  refine column_induction β (p := fun z => Aligned C E p p' (tor S z) (transfer P T z))
    ?_ ?_ ?_ x
  · rw [map_one, map_one]
    exact aligned_one
  · intro u v hu hv
    rw [map_mul, map_mul]
    exact hu.mul hv
  · intro a u
    rw [tor, transfer, eval_column, eval_column]
    exact aligned_cor S T a u _ (P.sameGradedTerm_leadingTransfer Q u)

include S in
private theorem aligned_principal (x : I → B'.principalUnits) :
    Aligned C E p p' 1 (principal T x) := by
  refine column_induction β (p := fun z => Aligned C E p p' 1 (principal T z)) ?_ ?_ ?_ x
  · rw [map_one]
    exact aligned_one
  · intro u v hu hv
    rw [map_mul]
    simpa only [one_mul] using hu.mul hv
  · intro a v
    have ht := (Q.mem_principalUnits_iff v.val).mp v.property
    have h1 : SameGradedTerm P.graded Q.graded 1 1 := SameGradedTerm.one
    have hv : SameGradedTerm P.graded Q.graded 1 v.val.val := by
      refine ⟨h1.1.trans ht.1.symm, fun r hx hy => ?_⟩
      have hy1 := (Q.graded.mem_piece r 1).mpr (by rw [← ht.1]; exact (Q.graded.mem_piece r _).mp hy)
      exact (h1.2 r hx hy1).trans (ht.2 r hy hy1).symm
    rw [principal, eval_column]
    have e := aligned_cor S T a 1 v.val hv
    rw [map_one, map_one] at e
    exact e

omit [Finite I] in
private theorem aligned_lift (a : R) : Aligned C E p p' (S.lift a) (T.lift a) := by
  refine ⟨1, 1, [a], fun j => S.lift j ≫ p.hom.hom, fun j => T.lift j ≫ p'.hom.hom,
    ?_, ?_, ?_, tori_one⟩
  · simp [Chart.point, MonObj.one_comp]
  · simp [Chart.point, MonObj.one_comp]
  · exact fun j _ => ⟨1, 1, 1, 1, S.root j, T.root j, rfl, rfl, SameGradedTerm.one⟩

variable {S T}

include h in
private theorem aligned_link (x : m.M) :
    Aligned C E p p' x.val (m.φ x) ∧ Aligned C E p p' x.val⁻¹ (m.φ x)⁻¹ := by
  have hi (z : I → B.tameFieldˣ) : Aligned C E p p' (tor S z)⁻¹ (transfer P T z)⁻¹ := by
    rw [← map_inv, ← map_inv]
    exact aligned_tor S T _
  refine m.induction (p := fun g g' _ => Aligned C E p p' g g' ∧ Aligned C E p p' g⁻¹ g'⁻¹)
    (fun a => ⟨aligned_tor S T a, hi a⟩) ?_ ?_ ?_ x
  · intro i
    have hl := aligned_lift S T (C.L.index i)
    refine ⟨hl, ?_⟩
    obtain ⟨z, hz⟩ := graph_square h i
    have hs := hi z
    rw [show tor S z = S.lift (C.L.index i) * S.lift (C.L.index i) from congrArg Prod.fst hz,
      show transfer P T z = T.lift (C.L.index i) * T.lift (C.L.index i) from congrArg Prod.snd hz] at hs
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] using hs.mul hl
  · intro g a w g' a' w' hg hg'
    rw [mul_inv_rev, mul_inv_rev]
    exact ⟨hg.1.mul hg'.1, hg'.2.mul hg.2⟩
  · intro g a w hg
    rw [inv_inv, inv_inv]
    exact ⟨hg.2, hg.1⟩

include h in
/-- Multiplying the image by a principal torus point preserves the matching of
projected words, also for the inverse pair. -/
theorem paired_link (x : m.M) (b : Points K' J') (hb : b ∈ (principal T).range) :
    let z := x.val ≫ p.hom.hom
    let z' := (m.φ x * b) ≫ p'.hom.hom
    C.PairedWords E z z' ∧ C.PairedWords E z⁻¹ z'⁻¹ := by
  have hp (y : Points K' J') (hy : y ∈ (principal T).range) : Aligned C E p p' 1 y := by
    obtain ⟨u, rfl⟩ := hy
    exact aligned_principal S T u
  obtain ⟨hx, hxi⟩ := aligned_link h m x
  have hf := hx.mul (hp b hb)
  have hi := (hp b⁻¹ ((principal T).range.inv_mem hb)).mul hxi
  rw [mul_one] at hf
  rw [one_mul, ← mul_inv_rev] at hi
  unfold Aligned at hi
  rw [GrpObj.inv_comp, GrpObj.inv_comp] at hi
  exact ⟨hf, hi⟩

end Langlands.Endoscopy.Weighted.Facet.CoverComparison
