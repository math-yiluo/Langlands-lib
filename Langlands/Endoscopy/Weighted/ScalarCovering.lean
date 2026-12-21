import Langlands.Endoscopy.Weighted.ScalarParabolics
import Langlands.Endoscopy.Weighted.LocalVerticesProof
import Langlands.GroupScheme.IntegralModel.TorusCocharacterProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Dynamic.LeviCocharacterCombination

/-! # Iwasawa coverings from a maximal torus of the integral model -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj Pointwise

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} {j : T.toGrp ⟶ M}

/-- A maximal torus of the ambient group contained in the Levi, with an integral
model mapping to the ambient model. -/
structure IntegralLeviTorus (B : IntegralModel ↥𝒪[F] F G) (i : M ⟶ G) (j : T.toGrp ⟶ M) where
  N : IntegralModel ↥𝒪[F] F T.toGrp
  torus : RelativeTorus.IsTorus N.group
  incl : N.Hom B (j ≫ i)
  maximal : IsMaximalTorus (T := T) (j ≫ i)

namespace IntegralLeviTorus

variable (D : IntegralLeviTorus B i j)

include D in
/-- A cocharacter with centralizer the given Levi extends to the integral model. -/
theorem lift (hG : IsConnectedReductive G) (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hχ : (Dynamic.centralizer χ).IsRepresentedBy i) :
    ∃ χ₀ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ B.group,
      Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ₀ ≫ B.genericIso.hom = χ := by
  have hcent := maximalTorusCentralizer F G hG T (j ≫ i) D.maximal
  have hle : SubgroupFunctor.range χ ≤ torusCentralizer (T := T) (j ≫ i) := by
    intro U g hg
    obtain ⟨t', rfl⟩ := SubgroupFunctor.mem_range.1 hg
    rw [mem_torusCentralizer]
    intro V a t
    have hc : t ≫ (j ≫ i).hom.hom ∈ (Dynamic.centralizer χ).carrier V := by
      rw [← hχ.2, Grp.comp_hom_hom, ← Category.assoc]
      exact SubgroupFunctor.mem_range.2 ⟨_, rfl⟩
    simpa only [Category.assoc] using
      (Dynamic.commute_cocharacter_of_mem_centralizer χ hc (a ≫ t')).symm
  rw [hcent] at hle
  have hrep : (SubgroupFunctor.range (j ≫ i)).IsRepresentedBy (j ≫ i) := by
    have : IsClosedImmersion (j ≫ i).hom.hom.left := D.maximal.2.1
    exact ⟨Over.mono_of_mono_left _, rfl⟩
  obtain ⟨ψ, hψ⟩ := hrep.exists_comp_eq χ hle
  obtain ⟨χ₀, hχ₀⟩ := IntegralModel.torusModelCocharacter F _ D.N D.torus ψ
  refine ⟨χ₀ ≫ D.incl.hom, ?_⟩
  rw [Dynamic.baseChangeCocharacter_comp, Category.assoc, D.incl.generic_comm,
    ← Category.assoc, hχ₀, hψ]

include D in
/-- Iwasawa decomposition for every rational parabolic with the prescribed Levi. -/
theorem covering (hG : IsConnectedReductive G)
    (hs : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj B.group))
    (P : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ G) (l : M ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l) (hi : l ≫ p = i) :
    Set.range (rationalPoints.map p) * (B.integralPoints : Set (rationalPoints G)) = Set.univ := by
  obtain ⟨_, a, ha⟩ := (splitComponentStatement F M hl.isConnectedReductive).1
  obtain ⟨ν, hpν, hiν⟩ := ScalarParabolics.presentation hG (i := i)
    (F := SubgroupFunctor.range p) ⟨P, p, l, hp, hl, hi, rfl⟩ ha
  obtain ⟨χ₀, hχ₀⟩ := D.lift hG _ hiν
  refine B.range_mul_integralPoints_eq_univ_of_cocharacter hG hs χ₀ p hp.isClosedSubgroup ?_
  have hr : (Dynamic.parabolic
      (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ₀ ≫ B.genericIso.hom)).IsRepresentedBy p := by
    have := hp.isClosedSubgroup.mono
    exact ⟨Over.mono_of_mono_left _, by rw [hχ₀, hpν]⟩
  exact (hr.comp_iso B.genericIso.symm).2.trans
    (Dynamic.parabolic_eq_comap_of_iso _ B.genericIso).symm

include D in
/-- Existence of all the local parabolic charts from one parabolic and an integral torus. -/
theorem charts (hG : IsConnectedReductive G)
    (hs : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj B.group))
    {H : SubgroupFunctor G} (h : IsRationalParabolicWithLevi i H) :
    Nonempty (LocalParabolics B i) := by
  have := hG.isAffineHom
  obtain ⟨P, p, l, hp, hl, hi, _⟩ := h
  exact (localVertices.{u, 0} G M B i hG ⟨P, p, l, hp, hl, hi⟩ (D.covering hG hs)).1

end IntegralLeviTorus
end Langlands.Endoscopy.Weighted
