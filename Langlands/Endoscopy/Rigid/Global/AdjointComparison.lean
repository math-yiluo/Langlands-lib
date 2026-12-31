import Langlands.Endoscopy.Rigid.Global.CoverTori
import Langlands.Endoscopy.Rigid.Global.AdjointTorusLift
import Langlands.Endoscopy.Rigid.Global.PlusDescent
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapNaturality

/-! # Conjugate torus coordinates through the adjoint quotient -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup PlusDescent
open scoped _root_.CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] {G Q H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "A" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "C" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- A change of geometric cocharacter coordinates induced by conjugation. -/
def IsGeometricComparison (s t : Choice F G) (m : s.lattice K →ₗ[ℤ] t.lattice K) : Prop :=
  ∃ (g : rationalPoints ((A).obj G)) (e : (C).obj s.torus ≅ (C).obj t.torus),
    s.IsConjugationComparison K t g e ∧ ∀ x, m x = x ≫ e.hom

namespace IsGeometricComparison

variable [CharZero F] {s t : Choice F G}
  {m : s.lattice (AlgebraicClosure F) →ₗ[ℤ] t.lattice (AlgebraicClosure F)}

theorem project_eq (hm : IsGeometricComparison s t m) (hG : IsConnectedReductive G)
    (x : s.lattice K) : project K hG s x = project K hG t (m x) := by
  obtain ⟨g, e, he, h⟩ := hm
  have hh := algebraicFundamentalGroupComparison F K G hG
  rw [h, project, project, LinearMap.comp_apply, LinearMap.comp_apply,
    ← (hh.1 s t).2.2.2.2 g e he x]
  change _ = ((t.comparison K _).comp (s.comparison K t)) (s.projection K x)
  rw [hh.2.2]
  rfl

theorem mem_corootImage (hm : IsGeometricComparison s t m) {x : s.lattice K}
    (hx : x ∈ s.corootImage K) : m x ∈ t.corootImage K := by
  have hG := s.isCover.isConnectedReductive
  rw [← project_zero_iff hG, ← hm.project_eq hG, project_zero_iff]
  exact hx

/-- A conjugacy on source tori induces a conjugacy between containing
maximal tori after mapping to another group. The factorization need only
be given on the indicated auxiliary torus. -/
theorem through_factorization (hm : IsGeometricComparison s t m) (p : G ⟶ Q)
    (d : Choice F H) (b c : Choice F Q) (f : d.torus ⟶ s.torus) (q : d.torus ⟶ b.torus)
    (r : t.torus ⟶ c.torus)
    (hf : CommGroupScheme.groupHom f ≫ s.inclusion ≫ p = CommGroupScheme.groupHom q ≫ b.inclusion)
    (hr : t.inclusion ≫ p = CommGroupScheme.groupHom r ≫ c.inclusion) :
    ∃ n : b.lattice K →ₗ[ℤ] c.lattice K, IsGeometricComparison b c n ∧
      ∀ x : d.lattice K, n (latticeMap q x) = latticeMap r (m (latticeMap f x)) := by
  obtain ⟨g, e, he, hm⟩ := hm
  let j := (A).map p
  let g' := g ≫ j.hom.hom
  have hQ := b.isCover.isConnectedReductive.baseChange_of_algebraicExtension («K» := K)
  let := hQ.smooth
  let := hQ.isAffineHom
  let := hQ.connectedSpace
  have h₁ := congrArg (A).map hf
  have h₂ := congrArg (A).map hr
  simp only [_root_.CategoryTheory.Functor.map_comp] at h₁ h₂
  have hcommon : (A).map (CommGroupScheme.groupHom q) ≫ (A).map b.inclusion ≫
      (((A).obj Q).innerIso g').hom =
      ((A).map (CommGroupScheme.groupHom f) ≫ CommGroupScheme.groupHom e.hom ≫
        (A).map (CommGroupScheme.groupHom r)) ≫ (A).map c.inclusion := by
    rw [← Category.assoc, ← h₁, Category.assoc, Category.assoc, ← innerIso_hom_comp j g,
      ← Category.assoc ((A).map s.inclusion), show (A).map s.inclusion ≫
      (((A).obj G).innerIso g).hom = _ from he, Category.assoc _ ((A).map t.inclusion), h₂]
    simp only [Category.assoc]
  obtain ⟨h, i, hi, hq, _⟩ := exists_conjugacy_of_split_torus_factorizations
    (G := (A).obj Q) («A» := (C).obj d.torus) (T := (C).obj b.torus) (T' := (C).obj c.torus)
    (d.geometric_isSplitTorus K)
    ((A).map b.inclusion ≫ (((A).obj Q).innerIso g').hom) ((A).map c.inclusion)
    ((b.geometric_isMaximalSplitTorus K).comp_iso (((A).obj Q).innerIso g'))
    (c.geometric_isMaximalSplitTorus K) ((A).map (CommGroupScheme.groupHom q))
    ((A).map (CommGroupScheme.groupHom f) ≫ CommGroupScheme.groupHom e.hom ≫
      (A).map (CommGroupScheme.groupHom r)) hcommon
  let u : (C).obj b.torus ≅ (C).obj c.torus :=
    { hom := Additive.ofMul i.hom
      inv := Additive.ofMul i.inv
      hom_inv_id := congrArg Additive.ofMul i.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul i.inv_hom_id }
  refine ⟨b.torusLatticeMap c K u.hom, ⟨h * g', u, ?_, fun _ => rfl⟩, ?_⟩
  · unfold Choice.IsConjugationComparison
    rw [innerIso_mul_hom, ← Category.assoc]
    exact hi
  · intro x
    have hq' : (C).map q ≫ u.hom = (C).map f ≫ e.hom ≫ (C).map r := congrArg Additive.ofMul hq
    rw [hm]
    change (x ≫ (C).map q) ≫ u.hom = ((x ≫ (C).map f) ≫ e.hom) ≫ (C).map r
    simp only [Category.assoc, hq']

end IsGeometricComparison

namespace CoverDiagram

variable [CharZero F] (B : CoverDiagram G) (s : Choice F G) (a : CompatibleChoices B.p)

local notation "d" => B.scTori s

/-- The comparison on adjoint tori agrees on the preimage torus with
the original conjugacy followed by the adjoint quotient. -/
theorem exists_adjointComparison (m : s.lattice K →ₗ[ℤ] a.source.lattice K)
    (hm : IsGeometricComparison (B.withCover s) a.source m) :
    ∃ n : (d).target.lattice K →ₗ[ℤ] a.target.lattice K,
      IsGeometricComparison (d).target a.target n ∧
      ∀ x : (d).source.lattice K, n (latticeMap (d).torusMap x) =
        a.adjointLattice (m ((B.withCover s).corootMap K x)) := by
  have he : (B.withCover s).scInclusion ≫ B.toGroup =
      CommGroupScheme.groupHom (B.withCover s).scToTorus ≫ s.inclusion :=
    (B.withCover s).scInclusion_comp
  have hf : CommGroupScheme.groupHom (B.withCover s).scToTorus ≫ s.inclusion ≫ B.p =
      CommGroupScheme.groupHom (d).torusMap ≫ (d).target.inclusion := by
    rw [← Category.assoc, ← he, Category.assoc]
    exact (d).comm
  exact hm.through_factorization B.p (d).source (d).target a.target
    (B.withCover s).scToTorus (d).torusMap a.torusMap hf a.comm

end CoverDiagram

end Langlands.Endoscopy.Rigid.Global
