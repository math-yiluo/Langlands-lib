import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketPairing
import Langlands.GroupScheme.Rational.PointContainmentFromDensity

/-! # Conjugacy of semistandard Levis on rational points and on every test scheme -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The range of `f ≫ Int(g)` is the preimage of the range of `f` under `Int(g)⁻¹`. -/
theorem range_comp_innerIso_hom {K : GroupScheme (Spec (CommRingCat.of F))} (f : K ⟶ G)
    (g : GroupScheme.rationalPoints G) :
    SubgroupFunctor.range (f ≫ (G.innerIso g).hom) =
      (SubgroupFunctor.range f).comap (G.innerIso g).inv := by
  ext T x
  rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    rw [Grp.comp_hom_hom, Category.assoc, Category.assoc,
      ← Grp.comp_hom_hom (G.innerIso g).hom (G.innerIso g).inv,
      (G.innerIso g).hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, hy, Category.assoc, ← Grp.comp_hom_hom,
      (G.innerIso g).inv_hom_id, Grp.id_hom_hom, Category.comp_id]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- An inner automorphism is a closed subgroup embedding. -/
theorem isClosedSubgroup_innerIso_hom (g : GroupScheme.rationalPoints G) :
    IsClosedSubgroup (G.innerIso g).hom := by
  have : IsIso (G.innerIso g).hom.hom.hom :=
    (inferInstance : IsIso ((Grp.forget (Over (Spec (CommRingCat.of F)))).mapIso
      (G.innerIso g)).hom)
  have : IsIso (G.innerIso g).hom.hom.hom.left :=
    (inferInstance : IsIso ((Over.forget _).map (G.innerIso g).hom.hom.hom))
  change IsClosedImmersion (G.innerIso g).hom.hom.hom.left
  infer_instance

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The Levi of an index is the range of a closed subgroup embedding whose
source is reduced and has dense rational points. -/
theorem exists_closed_dense_levi (p : SemistandardSpectralIndex i) :
    ∃ (K : GroupScheme (Spec (CommRingCat.of F))) (l : K ⟶ G),
      IsClosedSubgroup l ∧ IsReduced K.X.left ∧ HasDenseRationalPoints F K.X ∧
        SubgroupFunctor.range l = p.levi := by
  obtain ⟨H, K, R, j, l, r, hP, hj, hl, hK, hlev, _⟩ := p.isParabolicWithLeviAndRadical
  have := hK.smooth
  have := hK.isAffineHom
  have := hK.connectedSpace
  exact ⟨K, l ≫ j, hl.comp hj.isClosedSubgroup,
    AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F K.X.left K.X.hom,
    hasDenseRationalPoints_of_localField F K, hlev⟩

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Conjugacy of the rational points of two semistandard Levis by a rational
point `g` is conjugacy by `g` on every test scheme, by density of rational points. -/
theorem isRationallyConjugate_of_levisConjugate {p q : SemistandardSpectralIndex i}
    (h : LevisConjugate p q) : p.levi.IsRationallyConjugate q.levi := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨K, l, hl, _, hKd, hKr⟩ := exists_closed_dense_levi p
  obtain ⟨K', l', hl', _, hK'd, hK'r⟩ := exists_closed_dense_levi q
  refine ⟨g, ?_⟩
  have hcomap : q.levi.comap (G.innerIso g).hom =
      SubgroupFunctor.range (l' ≫ (G.innerIso g⁻¹).hom) := by
    rw [range_comp_innerIso_hom, ← innerIso_inv_hom, inv_inv, hK'r]
  have hl'g : IsClosedSubgroup (l' ≫ (G.innerIso g⁻¹).hom) :=
    hl'.comp (isClosedSubgroup_innerIso_hom g⁻¹)
  have hpts : (q.levi.comap (G.innerIso g).hom).rationalPoints = p.levi.rationalPoints := by
    rw [SubgroupFunctor.rationalPoints_comap_innerIso_hom_eq_map]
    rw [show q.levi.rationalPoints = (p.levi.rationalPoints).map (MulAut.conj g).toMonoidHom
      from hg.symm, Subgroup.map_map]
    ext x
    simp only [Subgroup.mem_map, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [mul_assoc] using hy
    · intro hx
      exact ⟨x, hx, by group⟩
  rw [hcomap] at hpts ⊢
  rw [← hKr] at hpts ⊢
  apply le_antisymm
  · exact SubgroupFunctor.range_le_of_dense_rationalPoints hKd hl'g (le_of_eq hpts.symm)
  · exact SubgroupFunctor.range_le_of_dense_rationalPoints hK'd hl (le_of_eq hpts)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
