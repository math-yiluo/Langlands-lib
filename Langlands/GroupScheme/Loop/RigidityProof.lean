import Langlands.GroupScheme.Loop.Rigidity
import Langlands.GroupScheme.Dynamic.Uniqueness

/-! # Equivariant maps determined by the frame -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

theorem puncture_dominant (A : CommAlgCat.{u} k) :
    IsSchemeTheoreticallyDominant (puncture A).left :=
  isSchemeTheoreticallyDominant_specMap
    (φ := CommRingCat.ofHom (algebraMap (PowerSeries A) (LaurentSeries A)))
    HahnSeries.ofPowerSeries_injective

theorem Framed.ext_of_frame (x : Framed G A) {Y : Over (discSpec A).left}
    [ModObj (discGroup G A).X Y] [IsSeparated Y.hom]
    (f g : x.P.EquivariantMap Y) (h : x.frame ≫ f.hom = x.frame ≫ g.hom) : f = g := by
  let j := (puncture A).left
  have : IsSchemeTheoreticallyDominant j := puncture_dominant A
  have : QuasiCompact j := inferInstanceAs (QuasiCompact
    (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries A) (LaurentSeries A)))))
  have : Flat x.P.X.hom := x.P.flat
  apply FppfTorsor.EquivariantMap.ext
  apply Over.OverMorphism.ext
  refine ext_of_isSchemeTheoreticallyDominant Y.hom (by rw [Over.w, Over.w])
    (pullback.snd j x.P.X.hom) ?_
  let W : Over (discSpec A).left := Over.mk (pullback.snd j x.P.X.hom ≫ x.P.X.hom)
  let p : W ⟶ Over.mk j := Over.homMk (pullback.fst j x.P.X.hom) pullback.condition
  let q : W ⟶ x.P.X := Over.homMk (pullback.snd j x.P.X.hom) rfl
  obtain ⟨a, ha, -⟩ := x.P.simplyTransitive (p ≫ x.frame) q
  have eq : q ≫ f.hom = q ≫ g.hom := by
    rw [← ha, f.equivariant, g.equivariant, Category.assoc, Category.assoc, h]
  exact congrArg (fun u : W ⟶ Y => u.left) eq

theorem rigidity : RigidityStatement.{u} := by
  intro k G hG A x y f g hf hg
  have : IsAffineHom (discGroup G A).X.hom := by
    change IsAffineHom (pullback.snd G.X.hom (discSpec A).hom)
    set_option backward.isDefEq.respectTransparency false in
      exact MorphismProperty.pullback_snd _ _ hG
  have : IsAffineHom y.P.X.hom := y.P.affine
  let a : x.P.EquivariantMap y.P.X := ⟨f.iso.hom, f.equivariant⟩
  let b : x.P.EquivariantMap y.P.X := ⟨g.iso.hom, g.equivariant⟩
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  exact congrArg FppfTorsor.EquivariantMap.hom (x.ext_of_frame a b (hf.trans hg.symm))

end Langlands.GroupScheme.Loop
