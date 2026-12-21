import Langlands.Endoscopy.SimultaneousTransfer.NestedLevi
import Langlands.Endoscopy.SimultaneousTransfer.RationalNormalizer
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.GroupScheme.ImageGenerationNoetherian
import Langlands.GroupScheme.RelativeLevi.SplitCentralizerComparison

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
universe u

variable {F : Type u} [Field F]

/-- The cocharacter criterion for ellipticity. Every rational cocharacter
fixed by the twisted point is central in its group. -/
def EllipticAt {M : GroupScheme (Spec (CommRingCat.of F))} (β : M ≅ M)
    (y : rationalPoints M) : Prop :=
  ∀ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M,
    ψ ≫ (adjointAt β y).hom = ψ → IsCentral ψ

namespace LeviCoordinates
variable [TopologicalSpace F] {G M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
  {α : G ≅ G} {β : M ≅ M} {δ : N ≅ N}
  (L : LeviCoordinates α β) (W : LeviCoordinates α δ)

/-- Every cocharacter fixed by the ambient row centralizes the entire Levi
if the original row is elliptic in it. -/
theorem le_centralizer_of_elliptic (q : L.regular) (hq : EllipticAt β q.val.val)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hχ : χ ≫ (adjointAt α (L.ambient q).val).hom = χ) :
    SubgroupFunctor.range (L.levi ≫ L.incl) ≤ Dynamic.centralizer χ := by
  let i := L.levi ≫ L.incl
  have : Mono i := (Grp.forget _).mono_of_mono_map L.leviClosed.mono_overHom
  have rep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨L.leviClosed.mono_overHom, rfl⟩
  have le : SubgroupFunctor.range χ ≤ SubgroupFunctor.range i :=
    ((range_le_endomorphismFixedSubgroup_iff _ _).mpr hχ).trans (L.fixed_le_levi _ q.property)
  obtain ⟨a, ha⟩ : ∃ a, a ≫ i = χ := ⟨_, rep.liftOfLE_comp _ le⟩
  have hs : a ≫ (adjointAt β q.val.val).hom = a := by
    apply (cancel_mono i).mp
    rw [Category.assoc, L.leviSquare q.val.val, ← Category.assoc, ha]
    exact hχ
  have hz := Dynamic.centralizer_eq_top_of_isCentral a (hq _ hs)
  rw [← ha]
  intro T x hx
  obtain ⟨m, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  exact Dynamic.centralizer_le_comap a i T (show m ∈ (Dynamic.centralizer a).carrier T by
    rw [hz]; exact Subgroup.mem_top _)

/-- If a conjugate lies in another twisted Levi then conjugation on the
underlying groups takes the elliptic row's Levi into that other Levi. -/
theorem factor_of_elliptic (q : L.regular) (hq : EllipticAt β q.val.val)
    (s : rationalPoints N) (g : rationalPoints G)
    (hg : (rationalTwist α).conj g (L.ambient q).val = W.chart.j s) :
    ∃ a : M ⟶ N, a ≫ W.levi ≫ W.incl =
      (L.levi ≫ L.incl) ≫ (G.innerIso g).inv := by
  obtain ⟨ψ, hc, he, hp⟩ := W.exists_invariantCocharacter
  let χ := ψ ≫ W.levi ≫ W.incl
  have hs : χ ≫ (adjointAt α (W.chart.j s)).hom = χ := by
    have hs' : ψ ≫ (adjointAt δ s).hom = ψ := by
      rw [adjointAt, Iso.trans_hom, ← Category.assoc, he, hc.comp_innerIso_hom]
    unfold χ
    rw [Category.assoc, ← W.leviSquare s, ← Category.assoc, hs']
  have hf : (χ ≫ (G.innerIso g).hom) ≫ (adjointAt α (L.ambient q).val).hom =
      χ ≫ (G.innerIso g).hom := by
    rw [Category.assoc, ← adjointAt_conj, hg, ← Category.assoc, hs]
  have hle := L.le_centralizer_of_elliptic q hq _ hf
  have rep := W.leviRepresents ψ hp
  refine ⟨_, rep.liftOfLE_comp _ ?_⟩
  intro T x hx
  obtain ⟨m, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [Grp.comp_hom_hom, ← Category.assoc]
  have hm := hle T (SubgroupFunctor.mem_range.mpr ⟨m, rfl⟩)
  have h := Dynamic.centralizer_le_comap _ (G.innerIso g).inv T hm
  rw [Dynamic.comp_hom_comp_inv] at h
  exact h

end LeviCoordinates

namespace SourceLevi
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {X M : SourceSpace F} (L : SourceLevi X M)

private theorem preserves_of_factor (x y : rationalPoints M.G) (g : rationalPoints X.G)
    (hg : (rationalTwist X.α).conj g (L.L.chart.j x) = L.L.chart.j y)
    (a : M.G ⟶ M.G) (ha : a ≫ L.L.levi ≫ L.L.incl =
      (L.L.levi ≫ L.L.incl) ≫ (X.G.innerIso g).inv) : L.preserves g := by
  have hmap (m : rationalPoints M.G) :
      L.L.chart.i (rationalPoints.map a m) = g⁻¹ * L.L.chart.i m * g := by
    rw [L.L.points, L.L.points, rationalPoints.map_apply, rationalPoints.map_apply,
      rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, ha, ← innerIso_inv_hom,
      Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self, inv_inv]
  intro z
  refine ⟨rationalPoints.map a (z * x⁻¹) * y, ?_⟩
  rw [L.L.origin, map_mul, mul_assoc, ← L.L.origin, ← hg, hmap, L.L.origin, L.L.origin,
    map_mul, map_inv]
  change _ * (g⁻¹ * _ * _) = g⁻¹ * _ * _
  group

/-- An ambient rational conjugation back into the same twisted Levi must
normalize that Levi if the initial common regular row is elliptic. -/
theorem mem_normalizer_of_elliptic (q : L.L.regular) (hq : EllipticAt M.α q.val.val)
    (s : rationalPoints M.G) (g : rationalPoints X.G)
    (hg : (rationalTwist X.α).conj g (L.L.ambient q).val = L.L.chart.j s) :
    g ∈ L.rationalNormalizer := by
  obtain ⟨a, ha⟩ := L.L.factor_of_elliptic L.L q hq s g hg
  have hc : IsClosedSubgroup a := IsClosedSubgroup.of_comp L.L.leviClosed (by
    rw [ha]
    exact L.L.leviClosed.comp (IsClosedSubgroup.of_iso (X.G.innerIso g).symm))
  have : IsLocallyNoetherian M.G.X.left := LocallyOfFiniteType.isLocallyNoetherian M.G.X.hom
  have : IsClosedImmersion a.hom.hom.left := hc
  have : IsIso ((Over.forget (Spec (CommRingCat.of F))).map a.hom.hom) :=
    ImageGeneration.isIso_of_isClosedImmersion_endo a.hom.hom.left
  have : IsIso a.hom.hom := isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso ((Mon.forget _).map a.hom) := ‹IsIso a.hom.hom›
  have : IsIso a.hom := isIso_of_reflects_iso _ (Mon.forget _)
  have : IsIso ((Grp.forget₂Mon _).map a) := ‹IsIso a.hom›
  have : IsIso a := isIso_of_reflects_iso a (Grp.forget₂Mon _)
  refine ⟨L.preserves_of_factor q.val.val s g hg a ha,
    L.preserves_of_factor s q.val.val g⁻¹ ?_ (inv a) ?_⟩
  · rw [← hg, ParabolicChart.conj_inv_conj]
    rfl
  · rw [← innerIso_inv_hom, inv_inv, ← cancel_epi a, IsIso.hom_inv_id_assoc,
      ← Category.assoc, ha, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end SourceLevi
end Langlands.Endoscopy.SimultaneousTransfer
