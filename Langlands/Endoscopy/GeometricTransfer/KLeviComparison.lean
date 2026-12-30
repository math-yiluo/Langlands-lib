import Langlands.Endoscopy.GeometricTransfer.KLeviEmbedding
import Langlands.Endoscopy.Transfer.ArchimedeanAuxiliaryParabolic

/-! # Real and complex stabilizer measures in a twisted parabolic chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {α : G ≅ G} {β : M ≅ M}

/-- A twisted algebraic Levi and an archimedean parabolic chart with the same inclusions. -/
structure ArchLevi (α : G ≅ G) (β : M ≅ M) where
  L : LeviEmbedding α β
  P : Transfer.Archimedean.ParabolicChart (rationalTwist α) (rationalTwist β)
  points : ∀ m, P.i m = rationalPoints.map L.i m
  origin : ∀ m, P.j m = L.point m

namespace ArchLevi
variable (A : ArchLevi α β) {p : Regular β} {q : Regular α}

/-- At a common regular point the chart identifies the full stabilizers as topological groups. -/
def stabilizer (h : A.P.j p.val = q.val) :
    (rationalTwist β).centralizer p.val ≃ₜ* (rationalTwist α).centralizer q.val := by
  let B := (rationalTwist β).centralizer p.val
  let C := (rationalTwist α).centralizer q.val
  have he : B.map A.P.i.toMonoidHom = C := by
    have hi : A.P.i.toMonoidHom = rationalPoints.map A.L.i := MonoidHom.ext A.points
    rw [hi]
    exact A.L.centralizer_map q.property.some p.property.some ((A.origin _).symm.trans h)
  let g := (A.P.i.toMonoidHom.comp B.subtype).codRestrict C
    (fun x => he ▸ Subgroup.mem_map.mpr ⟨x.val, x.property, rfl⟩)
  have hg : Function.Bijective g := by
    refine ⟨fun x y e => Subtype.ext (A.P.inj (congrArg Subtype.val e)), ?_⟩
    rintro ⟨y, hy⟩
    rw [← he] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let e := MulEquiv.ofBijective g hg
  refine { e with
    continuous_toFun := (A.P.i.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ?_ }
  have hi (y : C) : A.P.i (e.symm y).val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  have hj (y : C) : A.P.j (e.symm y).val = y.val * A.L.z := by
    rw [A.origin, LeviEmbedding.point, ← A.points, hi]
  have hc : Continuous fun y : C => ((e.symm y).val, (1 : A.P.U)) := by
    apply A.P.product.isEmbedding.continuous_iff.mpr
    change Continuous (fun y : C => (rationalTwist α).right (A.P.j (e.symm y).val) 1)
    simp only [TwistedSpace.right_one, hj]
    exact continuous_subtype_val.mul continuous_const
  exact (continuous_fst.comp hc).subtype_mk _

omit [LocallyOfFiniteType M.X.hom] in
theorem stabilizer_val (h : A.P.j p.val = q.val) (x : (rationalTwist β).centralizer p.val) :
    (A.stabilizer h x).val = A.P.i x.val := rfl

variable (D : SourceData α) (E : SourceData β)

/-- Iwasawa normalization, character restriction and triviality on the radical. -/
structure Compatible : Prop where
  iwasawa : A.P.Iwasawa D.dg E.dg
  character : E.ω = D.ω.comp A.P.i.toMonoidHom
  radical : A.P.U ≤ D.ω.ker

/-- Pointwise conditions on stabilizer measures and the radical change of variables.
The discriminants are the full moving determinants. -/
def Common (q : Regular α) (p : Regular β) : Prop :=
  ∃ h : A.P.j p.val = q.val,
    MeasurePreserving (A.stabilizer h) (E.orbit p).dh (D.orbit q).dh ∧
    ∃ a : ℝ≥0, A.P.Jacobian p.val a ∧
      targetRoot q = targetRoot p * (A.P.root p.val : ℝ) * (a : ℝ)

variable {A D E} (N : ArchIntegrals.Neutral D) (R : ArchIntegrals.Neutral E)

/-- Restore the rational component corrections in the comparison of discriminants. -/
theorem Common.comparison (h : A.Common D E q p) :
    OrbitComparison A.P D.toMeasures E.toMeasures q p
      ((targetRoot q : ℂ) * ArchIntegrals.index D N q)
      ((targetRoot p : ℂ) * ArchIntegrals.index E R p) := by
  obtain ⟨hj, hm, a, ha, hd⟩ := h
  refine ⟨hj, ⟨A.stabilizer hj, A.stabilizer_val hj, hm⟩, a, ha, ?_⟩
  have hi : ArchIntegrals.index D N q = ArchIntegrals.index E R p :=
    A.L.index_eq (N.model q) (R.model p) ((A.origin _).symm.trans hj)
  rw [hi, hd]
  push_cast
  ring

open Langlands.Analysis
variable [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints M)]

/-- For tests related by the normalized constant term, the common regular evaluations
agree in the neutral centralizer normalization. -/
theorem Common.evaluation (h : A.Common D E q p) (hc : A.Compatible D E)
    (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{u})
    (d : ArchIntegrals.SourceConverges D V) (e : ArchIntegrals.SourceConverges E W)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
    (g : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)) (hg : g.val = A.P.constant D.ω f.val) :
    ArchIntegrals.source E R W e p g = ArchIntegrals.source D N V d q f := by
  let : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  let : T2Space (rationalPoints M) := rationalPoint_t2Space F M
  let : LocallyCompactSpace (rationalPoints M) := rationalPoint_locallyCompactSpace F M
  obtain ⟨y, hy⟩ := q
  obtain ⟨hj, ⟨u, hu, hm⟩, a, ha, hd⟩ := h.comparison N R
  change A.P.j p.val = y at hj
  subst y
  let q : Regular α := ⟨A.P.j p.val, hy⟩
  rw [ArchIntegrals.source_apply, ArchIntegrals.source_apply]
  change _ * orbital (rationalTwist β) p.val le_rfl (E.orbit p) E.ω g.val =
    _ * orbital (rationalTwist α) q.val le_rfl (D.orbit q) D.ω f.val
  rw [hg, hc.character]
  exact orbit _ _ A.P D.dg E.dg hc.iwasawa p.val _ _ (E.orbit p) (D.orbit q) u hu hm
    le_rfl le_rfl a _ _ ha hd D.ω D.continuous hc.radical f.val f.property.1.continuous (d q f)

end ArchLevi
end Langlands.Endoscopy.GeometricTransfer
