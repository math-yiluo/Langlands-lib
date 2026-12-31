import Langlands.GroupScheme.SimplyConnected.AlmostSimpleFactorDescent
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.IntegralModel.AffineWeilPoints
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Descent.GaloisConjugateDifferential
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.GaloisPointTowerBaseChange

/-! # Descending the labelled chart torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open CategoryTheory.Limits
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 50000

namespace Chart
section TestScheme

variable {B S : Scheme.{u}} (p : S ⟶ B) (a : S ⟶ S) (ha : a ≫ p = p)
  (U : Over S) (d : U ⟶ (Over.map a).obj U)

private def actOver (G : GroupScheme B) (x : U ⟶ ((GroupScheme.baseChange p).obj G).X) :
    U ⟶ ((GroupScheme.baseChange p).obj G).X :=
  d ≫ descentPoint p a ha G U x

private theorem actOver_comp {H G : GroupScheme B}
    (f : (GroupScheme.baseChange p).obj H ⟶ (GroupScheme.baseChange p).obj G)
    (x : U ⟶ ((GroupScheme.baseChange p).obj H).X) :
    actOver p a ha U d G (x ≫ (descentConjugate p a ha f).hom.hom) =
      actOver p a ha U d H x ≫ f.hom.hom := by
  unfold actOver
  rw [descentPoint_comp_descentConjugate, Category.assoc]

private theorem descent_of_points {H G : GroupScheme B}
    (f : (GroupScheme.baseChange p).obj H ⟶ (GroupScheme.baseChange p).obj G)
    (h : ∀ f' : (GroupScheme.baseChange p).obj H ⟶ (GroupScheme.baseChange p).obj G,
      (∀ x : U ⟶ ((GroupScheme.baseChange p).obj H).X,
        actOver p a ha U d G (x ≫ f'.hom.hom) = actOver p a ha U d H x ≫ f.hom.hom) →
      f' = f) :
    (GroupScheme.baseChange a).map f ≫ (descentBaseChangeIso p a ha G).hom =
      (descentBaseChangeIso p a ha H).hom ≫ f :=
  (descentConjugate_eq_iff p a ha f).mp (h _ (actOver_comp p a ha U d f))

end TestScheme

section Descent

variable {l E : Type u} [Field l] [Field E] [Algebra l E]
local notation "b" => algebraBaseMap l E
local notation "BC" => GroupScheme.baseChange b

private def testAut (σ : E ≃ₐ[l] E) :
    (algSpec (CommRingCat.of E)).obj (Opposite.op (CommAlgCat.of E E)) ⟶
      (Over.map (galoisBaseMap l E σ)).obj
        ((algSpec (CommRingCat.of E)).obj (Opposite.op (CommAlgCat.of E E))) := by
  refine Over.homMk (galoisBaseMap l E σ⁻¹) ?_
  change galoisBaseMap l E σ⁻¹ ≫ Spec.map (CommRingCat.ofHom (algebraMap E E)) ≫
    galoisBaseMap l E σ = Spec.map (CommRingCat.ofHom (algebraMap E E))
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp,
    ← galoisBaseMap_mul, inv_mul_cancel, galoisBaseMap_one]

private def actPoint (σ : E ≃ₐ[l] E) (G : GroupScheme (Spec (CommRingCat.of l)))
    (x : Lie.AffinePoints ((BC).obj G) E) : Lie.AffinePoints ((BC).obj G) E :=
  actOver b (galoisBaseMap l E σ) (galoisBaseMap_over l E σ) _ (testAut σ) G x

private theorem actPoint_eq (σ : E ≃ₐ[l] E) (G : GroupScheme (Spec (CommRingCat.of l)))
    (x : Lie.AffinePoints ((BC).obj G) E) :
    Lie.affineBaseChangeEquiv l E G E (actPoint σ G x) =
      Lie.affineMap G σ.symm.toAlgHom (Lie.affineBaseChangeEquiv l E G E x) := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, actPoint, actOver, Over.comp_left, Category.assoc,
    descentPoint_left_fst, Lie.affineMap_apply, Over.comp_left, Lie.affineBaseChangeEquiv_left]
  rfl

private theorem actPoint_character {T : CommGroupScheme (Spec (CommRingCat.of l))}
    (hT : IsSplitTorus T.toGrp) (σ : E ≃ₐ[l] E) (x : Lie.AffinePoints ((BC).obj T.toGrp) E)
    (χ : characterLattice ((CommGroupScheme.baseChange b).obj T)) :
    σ.symm (Lie.characterValue χ x : E) = (Lie.characterValue χ (actPoint σ T.toGrp x) : E) := by
    obtain ⟨χ, rfl⟩ := (hT.characterLattice_baseChange_bijective b T).surjective χ
    rw [Lie.characterValue_baseChange, Lie.characterValue_baseChange, actPoint_eq,
      CoordinateWeights.characterValue_affineMap]
    rfl

private theorem map_cancel {G : GroupScheme (Spec (CommRingCat.of l))}
    (σ : E ≃ₐ[l] E) {x y : Lie.AffinePoints G E}
    (he : Lie.affineMap G σ.symm.toAlgHom x = Lie.affineMap G σ.symm.toAlgHom y) : y = x := by
  have es : σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id l E := by
    ext t
    exact σ.apply_symm_apply t
  have hh := congrArg (Lie.affineMap G σ.toAlgHom) he
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, es,
    Lie.affineMap_id, Lie.affineMap_id] at hh
  exact hh.symm

private theorem hom_ext [Infinite E] {T G : GroupScheme (Spec (CommRingCat.of E))}
    (hT : IsSplitTorus T) [IsAffine G.X.left] {f g : T ⟶ G}
    (h : ∀ x : Lie.AffinePoints T E, x ≫ f.hom.hom = x ≫ g.hom.hom) : f = g := by
  apply Grp.hom_ext
  apply hT.hom_ext_kpoints
  intro z
  change rationalPoints.map f z = rationalPoints.map g z
  apply (AffineWeil.sectionsCoeffEquiv E _).injective
  rw [AffineWeil.sectionsCoeffEquiv_target, AffineWeil.sectionsCoeffEquiv_target]
  exact h _

theorem descendHom [IsGalois l E] [Infinite E]
    {T : CommGroupScheme (Spec (CommRingCat.of l))} (hT : IsSplitTorus T.toGrp)
    {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
    (f : (BC).obj T.toGrp ⟶ (BC).obj G)
    (hf : ∀ (σ : E ≃ₐ[l] E) (x y : Lie.AffinePoints ((BC).obj T.toGrp) E),
      (∀ χ : characterLattice ((CommGroupScheme.baseChange b).obj T),
        σ (Lie.characterValue χ x : E) = (Lie.characterValue χ y : E)) →
      Lie.affineMap G σ.toAlgHom (Lie.affineBaseChangeEquiv l E G E (x ≫ f.hom.hom)) =
        Lie.affineBaseChangeEquiv l E G E (y ≫ f.hom.hom)) :
    ∃ i : T.toGrp ⟶ G, (BC).map i = f := by
  have : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  have : IsAffineHom ((BC).obj G).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom b)
    infer_instance
  have : IsAffine ((BC).obj G).X.left := isAffine_of_isAffineHom ((BC).obj G).X.hom
  refine Descent.GaloisHom.exists_hom (k := l) (L := E) f fun σ => ?_
  let a := galoisBaseMap l E σ
  let ha := galoisBaseMap_over l E σ
  refine descent_of_points b a ha _ (testAut σ) f fun f' hc => ?_
  apply hom_ext (hT.baseChange b)
  intro x
  apply (Lie.affineBaseChangeEquiv l E G E).injective
  apply map_cancel σ
  exact (hf σ.symm x _ (actPoint_character hT σ x)).trans
    ((congrArg (Lie.affineBaseChangeEquiv l E G E) (hc x).symm).trans
      (actPoint_eq σ G _))

end Descent
end Chart
end Langlands.Endoscopy.Weighted.Facet
