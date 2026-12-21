import Langlands.Endoscopy.EllipticSL2.Models
import Langlands.Endoscopy.EllipticSL2.ConjugacyProof
import Langlands.Endoscopy.EllipticSL2.SchemeProof
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.GroupScheme.Absolute.BorelContaining
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.RegularMatrixProductSemisimple
import Langlands.GroupScheme.SpecialLinearGeometry
import Langlands.GroupScheme.SpecialLinearTorus
import Langlands.GroupScheme.Torus.Geometry

/-! # Centralizer models in the elliptic trace fibre of SL₂ -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj MatrixGroups

namespace Langlands.Endoscopy.EllipticSL2

open GroupScheme SimultaneousTransfer
open Matrix.SpecialLinearGroup (toGL)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {F : Type u} [Field F]

section Conjugation

local notation "A" => CommRingCat.of F
local notation "L" => GeneralLinear.groupScheme (Fin 2) A
local notation "ι" => SpecialLinear.inclusion (Fin 2) A

private theorem affine_entry (R : CommAlgCat A)
    (x : (algSpec A).obj (Opposite.op R) ⟶ (group F).X) (i j : Fin 2) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv (SpecialLinear.affinePointsEquiv (Fin 2) A R x i j) =
      x.left.appTop (SpecialLinear.entrySection (Fin 2) A i j) := by
  have h : SpecialLinear.pointsEquiv (Fin 2) A _ x =
      Matrix.SpecialLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
        (SpecialLinear.affinePointsEquiv (Fin 2) A R x) :=
    Corepresented.pointsEquiv_eq_affinePointsEquiv (SpecialLinear.functor (Fin 2) A)
      (SpecialLinear.corepresentableBy (Fin 2) A) R x
  rw [← SpecialLinear.pointsEquiv_apply_apply _ x, h]
  rfl

/-- The affine and global-section conventions give the same rational matrix. -/
theorem rationalMatrix_eq_root (p : rationalPoints (group F)) :
    rationalMatrix F p = SpecialLinear.Root.rationalMatrixEquiv F p := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).1
  have h := affine_entry (CommAlgCat.of F F)
    (GaloisPointComparison.rationalCoeffEquiv F (group F) p) i j
  refine h.trans ?_
  change _ = (Scheme.ΓSpecIso A).inv ((Scheme.ΓSpecIso A).hom
    (SpecialLinear.pointsEquiv (Fin 2) A _ p i j))
  rw [Iso.hom_inv_id_apply, SpecialLinear.pointsEquiv_apply_apply,
    GaloisPointComparison.rationalCoeffEquiv_left]
  rfl

private theorem mem_inclusion_iff {X : Over (Spec A)} (x : X ⟶ (L).X) :
    x ∈ (SubgroupFunctor.range ι).carrier X ↔
      Matrix.GeneralLinearGroup.det (GeneralLinear.pointsEquiv (Fin 2) A X x) = 1 := by
  rw [← MonoidHom.mem_ker, ← Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact ⟨_, (SpecialLinear.pointsEquiv_inclusion X y).symm⟩
  · rintro ⟨y, hy⟩
    apply SubgroupFunctor.mem_range.mpr
    refine ⟨(SpecialLinear.pointsEquiv (Fin 2) A X).symm y,
      (GeneralLinear.pointsEquiv (Fin 2) A X).injective ?_⟩
    rw [SpecialLinear.pointsEquiv_inclusion, MulEquiv.apply_symm_apply, hy]

/-- A general-linear inner automorphism restricts to the determinant kernel. -/
private theorem restrict_inner (g : rationalPoints L) :
    ∃ e : group F ≅ group F, e.hom ≫ ι = ι ≫ ((L).innerIso g).hom := by
  have hi : (SubgroupFunctor.range ι).IsRepresentedBy ι := ⟨inferInstance, rfl⟩
  have hc : (SubgroupFunctor.range ι).IsRepresentedBy (ι ≫ ((L).innerIso g).hom) := by
    refine ⟨(hi.comp_iso ((L).innerIso g)).1, ?_⟩
    ext X x
    rw [MaximalTorusParameterExistence.mem_range_comp_innerIso_iff,
      mem_inclusion_iff, mem_inclusion_iff]
    simp only [map_mul, map_inv]
    rw [mul_comm, mul_inv_cancel_left]
  exact ⟨hc.isoOfIsRepresentedBy hi, hc.isoOfIsRepresentedBy_hom_comp hi⟩

private def glMatrix (F : Type u) [Field F] :
    rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)) ≃* GL (Fin 2) F :=
  (GaloisPointComparison.rationalCoeffEquiv F _).trans
    (GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) (CommAlgCat.of F F))

private theorem glMatrix_inclusion (x : rationalPoints (group F)) :
    glMatrix F (x ≫ (ι).hom.hom) = toGL (rationalMatrix F x) := by
  change glMatrix F (rationalPoints.map ι x) = _
  rw [glMatrix, MulEquiv.trans_apply, GaloisPointComparison.rationalCoeffEquiv_map,
    affinePointsTarget_apply, SpecialLinear.affinePointsEquiv_inclusion]
  rfl

private theorem exists_transport {p q : rationalPoints (group F)} (g : GL (Fin 2) F)
    (hg : g * toGL (rationalMatrix F p) * g⁻¹ = toGL (rationalMatrix F q)) :
    ∃ e : group F ≅ group F, p ≫ e.hom.hom.hom = q := by
  obtain ⟨e, he⟩ := restrict_inner ((glMatrix F).symm g)
  refine ⟨e, (rationalMatrix F).injective (Matrix.SpecialLinearGroup.toGL_injective ?_)⟩
  rw [← glMatrix_inclusion, ← glMatrix_inclusion, Category.assoc, ← Grp.comp_hom_hom, he,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
    map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, glMatrix_inclusion]
  rwa [glMatrix_inclusion]

end Conjugation

section Models

variable {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem fixed_refl (p : rationalPoints G) :
    endomorphismFixedSubgroup (adjointAt (Iso.refl G) p).hom = G.pointCentralizer p := by
  rw [adjointAt, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
  ext X x
  rw [mem_endomorphismFixedSubgroup, comp_innerIso_hom, mul_inv_eq_iff_eq_mul,
    mem_pointCentralizer]
  exact eq_comm

/-- The geometric torus is maximal by self-centralization. A Borel through it
and the torus itself are preserved by conjugation by the given point. -/
private theorem semisimple_of_torus [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (j : T.toGrp ⟶ G) (s : rationalPoints T.toGrp) (hT : IsTorus T.toGrp)
    (hj : IsClosedSubgroup j)
    (hr : SubgroupFunctor.range j = G.pointCentralizer (s ≫ j.hom.hom)) :
    TwistedSemisimple (Iso.refl G) (s ≫ j.hom.hom) := by
  have hself : torusCentralizer j = SubgroupFunctor.range j := by
    refine le_antisymm ?_ (range_le_torusCentralizer _)
    rw [hr]
    intro X x hx
    rw [mem_pointCentralizer]
    simpa only [Category.id_comp, Category.assoc] using (hx X (𝟙 X) (toUnit X ≫ s)).eq
  let b := toAlgebraicClosure F
  let bc := GroupScheme.baseChange b
  let D := (CommGroupScheme.baseChange b).obj T
  have hm : IsMaximalTorus (T := D) (bc.map j) :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq (AlgebraicClosure F) hT hj hself
  have : IsAffineHom (bc.obj G).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
    infer_instance
  have : LocallyOfFiniteType (bc.obj G).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom b)
    infer_instance
  obtain ⟨B, i, f, hi, hf⟩ := BorelExistence.exists_isBorelSubgroup_containing (bc.map j)
    ⟨hm.2.1, hm.1.smooth, hm.1.connectedSpace, isSolvableGroupScheme_of_commutative (T := D)⟩
  let t := baseChangeSectionHom b T.toGrp s
  have ha : bc.map (adjointAt (Iso.refl G) (s ≫ j.hom.hom)).hom =
      ((bc.obj G).innerIso (t ≫ (bc.map j).hom.hom)).hom := by
    rw [adjointAt, Iso.trans_hom, Iso.refl_hom, Category.id_comp, baseChange_innerIso_hom]
    exact congrArg (fun y => ((bc.obj G).innerIso y).hom) (baseChangeSectionHom_naturality b j s)
  refine ⟨B, D, i, bc.map j, ⟨hi, hm, f, hf⟩, B.innerIso (t ≫ f.hom.hom),
    GroupScheme.innerIso D.toGrp t, ?_, ?_⟩
  · rw [Functor.mapIso_hom, ha, innerIso_hom_comp, Category.assoc, ← Grp.comp_hom_hom, hf]
  · rw [Functor.mapIso_hom, ha, innerIso_hom_comp]

private theorem neutral_eq {θ : G ≅ G} {p : rationalPoints G} (S : SemisimpleModel θ p)
    (h : IsTorus S.Z) : neutralPoints S.i = (rationalTwist θ).centralizer p := by
  have := h.connectedSpace
  rw [← (schemeCentralizer G θ p S.Z S.i S.represents).1]
  exact congrArg (fun P : SubgroupFunctor G => P.carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (SubgroupFunctor.range_iso_comp (IdentityComponent.connectedIso S.Z) S.i)

private theorem map_centralizer_refl {H : Type*} [Group H] (e : rationalPoints G ≃* H)
    (δ : H) : ((rationalTwist (Iso.refl G)).centralizer (e.symm δ)).map e.toMonoidHom =
      Subgroup.centralizer {δ} := by
  apply Subgroup.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Subgroup.mem_centralizer_singleton_iff, ← MulEquiv.apply_symm_apply e δ,
    MulEquiv.symm_apply_apply, ← map_mul, ← map_mul, e.injective.eq_iff]
  change e.toMonoidHom x ∈ _ ↔ _
  rw [Subgroup.mem_map_iff_mem e.injective]
  change x⁻¹ * e.symm δ * (x ≫ (𝟙 G.X)) = e.symm δ ↔ _
  rw [Category.comp_id, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]

/-- A torus representing the entire centralizer supplies a regular model
and identifies the full group in every semisimple model. -/
private theorem models_of_torus [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (p : rationalPoints G) (j : T.toGrp ⟶ G) (hT : IsTorus T.toGrp) (hj : IsClosedSubgroup j)
    (hr : (G.pointCentralizer p).IsRepresentedBy j) :
    Nonempty (RegularModel (Iso.refl G) p) ∧
      ∀ S : SemisimpleModel (Iso.refl G) p, IsTorus S.Z := by
  have hfix : (endomorphismFixedSubgroup (adjointAt (Iso.refl G) p).hom).IsRepresentedBy j := by
    rwa [fixed_refl]
  have hmem : p ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
    rw [hr.2, mem_pointCentralizer]
    let X := Over.mk (𝟙 (Spec (CommRingCat.of F)))
    change p * G.constantPoint p X = G.constantPoint p X * p
    rw [constantPoint_self]
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hmem
  have hss : TwistedSemisimple (Iso.refl G) p := by
    rw [← hs]
    exact semisimple_of_torus (T := T) j s hT hj (by rw [hs, hr.2])
  have := hT.smooth
  have := hj.isAffineHom
  have := hT.connectedSpace
  exact ⟨⟨{ semisimple := hss, Z := T.toGrp, i := j, represents := hfix,
            commutative := T.comm,
            torus := IsTorus.of_iso (IdentityComponent.connectedIso T.toGrp) hT }⟩,
    fun S => IsTorus.of_iso (S.represents.isoOfIsRepresentedBy hfix) hT⟩

end Models

private theorem centralizer_embed {d : F} (z : Torus d) (hz : z.val.val.im ≠ 0) :
    Subgroup.centralizer {embed d z} = (embed d).range := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · exact fun h => ((commute_embed_iff z (isUnit_iff_ne_zero.mpr hz) g).mp h).exists
  · rintro ⟨w, rfl⟩
    exact (Commute.all w z).map (embed d)

/-- The neutral centralizer gives the full denominator for every rational
representative of the regular elliptic trace fibre. -/
theorem models : ModelsStatement.{u} := by
  intro K _ _ d _ z hz δ hδ e θ p
  have hγ : rationalMatrix K (rationalSection d z) = embed d z := by
    rw [rationalMatrix_eq_root, rationalMatrixEquiv_rationalSection]
  obtain ⟨g, hg⟩ := ((conjugacy.{u,u} K d z hz).2.1 δ).mp hδ
  obtain ⟨a, ha⟩ := exists_transport (p := rationalSection d z) (q := p) g
    (by rw [hγ, show rationalMatrix K p = δ from e.apply_symm_apply δ, hg])
  obtain ⟨hj, _, hm, hr⟩ := scheme K d
  have hrep : ((group K).pointCentralizer (rationalSection d z)).IsRepresentedBy
      (schemeEmbed d) := ⟨mono_schemeEmbed d, hr z hz⟩
  have hrep' := isRepresentedBy_pointCentralizer_comp_iso hrep a
  rw [ha] at hrep'
  have : Smooth (group K).X.hom := SpecialLinear.smooth_groupScheme (Fin 2) 0 (CommRingCat.of K)
  obtain ⟨hreg, htor⟩ := models_of_torus (T := schemeTorus d) p (schemeEmbed d ≫ a.hom)
    hm.1 (hj.comp_iso a) hrep'
  refine ⟨hreg, fun S => ?_⟩
  have hn := neutral_eq S (htor S)
  have hc : (neutralPoints S.i).map e.toMonoidHom = Subgroup.centralizer {δ} := by
    rw [hn]
    exact map_centralizer_refl e δ
  exact ⟨htor S, hn, hc, fun h => hc.trans (by rw [h, centralizer_embed z hz])⟩

end Langlands.Endoscopy.EllipticSL2
