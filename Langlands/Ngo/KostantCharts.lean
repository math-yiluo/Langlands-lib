import Langlands.Ngo.ToralTwistLinearization
import Langlands.Ngo.PinnedCharacteristic
import Langlands.Ngo.ToralEquivarianceProof
import Langlands.Ngo.ToralDilationProof
import Langlands.GroupScheme.Cartier.FiniteDualSpectrum
import Langlands.GroupScheme.Rational.TorusActionPoints
import Langlands.Ngo.PrincipalIsoProof
import Langlands.GroupScheme.Reductive.PinnedAutomorphismLift
import Langlands.GroupScheme.Lie.Functoriality
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # The graded action and Kostant coordinates in outer frames -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u v w z

namespace Langlands.Ngo.ToralTwist

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} (e : RootPairing.Equiv p.rootDatum P)
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {δ : ToralDilation k P} (E : A.Dilation δ)
  (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum)

/-- Coordinates with a fixed representation in each degree. A right change of
frame applies the inverse matrix to the column of coordinates. -/
structure KostantCharts where
  R (j : KostantDegree p) : D →* Matrix.GeneralLinearGroup (Fin (kostantRank p j)) k
  coord {T : Over S} (s : ρ.F.obj (op T)) : (T ⟶ A.base.bundle) ≃ KostantTuple p Γ(T.left, ⊤)
  natural {U T : Over S} (g : U ⟶ T) (s : ρ.F.obj (op T)) (x : T ⟶ A.base.bundle)
      (j : KostantDegree p) (i : Fin (kostantRank p j)) :
    coord (ρ.F.map g.op s) (g ≫ x) j i = g.left.appTop (coord s x j i)
  change {T : Over S} (s : ρ.F.obj (op T)) (d : D) (x : T ⟶ A.base.bundle)
      (j : KostantDegree p) :
    coord (ρ.act s (LocallyConstant.const T.left d)) x j =
      ((R j d⁻¹).val.map (fun c => (T.hom ≫ f).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))).mulVec (coord s x j)
  homogeneous {T : Over S} (s : ρ.F.obj (op T)) (r : Γ(T.left, ⊤)ˣ) (x : T ⟶ A.base.bundle)
      (j : KostantDegree p) :
    coord s ((Hitchin.Dilation.ofGm E.baseAction).act r x) j =
      (r.val ^ kostantWeight p j) • coord s x j
  affine {C : Type u} [CommRing C] [Algebra k C] (b : Spec (CommRingCat.of C) ⟶ S)
      (hb : b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k C)))
      (s : ρ.F.obj (op (Over.mk b))) (v : KostantTuple p C)
      (j : KostantDegree p) (i : Fin (kostantRank p j)) :
    coord s (A.kostantChartPoint p e χ b hb s v) j i = (Scheme.ΓSpecIso (CommRingCat.of C)).inv (v j i)

namespace KostantCharts

private def conjugate (ha : PreservesPinningBase p e a) : D →* p.basedRootDatumAut where
  toFun d := ⟨(RootPairing.Equiv.symm _ _ e).comp ((a d).comp e), ha d⟩
  map_one' := by
    apply Subtype.ext
    dsimp only
    rw [map_one]
    apply RootPairing.Equiv.ext
    · exact LinearMap.ext (fun x => e.weightEquiv.symm_apply_apply x)
    · exact LinearMap.ext (fun x => e.coweightEquiv.apply_symm_apply x)
    · exact Equiv.ext (fun x => e.indexEquiv.symm_apply_apply x)
  map_mul' d d' := by
    apply Subtype.ext
    dsimp only
    rw [map_mul]
    apply RootPairing.Equiv.ext
    · ext x
      change e.weightEquiv.symm ((a d).weightEquiv ((a d').weightEquiv (e.weightEquiv x))) =
        e.weightEquiv.symm ((a d).weightEquiv (e.weightEquiv (e.weightEquiv.symm
          ((a d').weightEquiv (e.weightEquiv x)))))
      rw [LinearEquiv.apply_symm_apply]
    · ext x
      change e.coweightEquiv ((a d').coweightEquiv ((a d).coweightEquiv (e.coweightEquiv.symm x))) =
        e.coweightEquiv ((a d').coweightEquiv (e.coweightEquiv.symm (e.coweightEquiv
          ((a d).coweightEquiv (e.coweightEquiv.symm x)))))
      rw [LinearEquiv.symm_apply_apply]
    · ext x
      change e.indexEquiv.symm ((a d).indexEquiv ((a d').indexEquiv (e.indexEquiv x))) =
        e.indexEquiv.symm ((a d).indexEquiv (e.indexEquiv (e.indexEquiv.symm
          ((a d').indexEquiv (e.indexEquiv x)))))
      rw [Equiv.apply_symm_apply]

private def gradeAction (j : KostantDegree p) :
    p.basedRootDatumAut →* Module.End k (principalCentralizerGrade p j.down.val) where
  toFun d := (Lie.targetMapLinear (p.basedRootDatumAutLift d).asIso.hom k).restrict (by
    intro x hx
    constructor
    · rw [← map_principalGrade (p.isoOfBasedRootDatumAut d)]
      exact Submodule.mem_map_of_mem hx.1
    · rw [← map_principalCentralizer (p.isoOfBasedRootDatumAut d)]
      exact Submodule.mem_map_of_mem hx.2)
  map_one' := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change Lie.targetMapLinear (p.basedRootDatumAutLift 1).asIso.hom k x.val = x.val
    rw [map_one]
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [lieKernelHomLinear_val]
    exact Category.comp_id _
  map_mul' d d' := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change Lie.targetMapLinear (p.basedRootDatumAutLift (d * d')).asIso.hom k x.val =
      Lie.targetMapLinear (p.basedRootDatumAutLift d).asIso.hom k
        (Lie.targetMapLinear (p.basedRootDatumAutLift d').asIso.hom k x.val)
    rw [map_mul]
    exact DFunLike.congr_fun (Lie.targetMapLinear_comp (p.basedRootDatumAutLift d').asIso.hom
      (p.basedRootDatumAutLift d).asIso.hom k) _

private def gradeMatrix (j : KostantDegree p) :
    p.basedRootDatumAut →* Matrix.GeneralLinearGroup (Fin (kostantRank p j)) k :=
  MonoidHom.toHomUnits ((LinearMap.toMatrixAlgEquiv (kostantBasis p j)).toMonoidHom.comp
    (gradeAction p j))

private theorem matrixColumn (d : p.basedRootDatumAut) (j : KostantDegree p)
    (i : Fin (kostantRank p j)) :
    Lie.targetMapLinear (p.basedRootDatumAutLift d).asIso.hom k (kostantBasis p j i).val =
      ∑ l, (gradeMatrix p j d).val l i • (kostantBasis p j l).val := by
  have h := congrArg (principalCentralizerGrade p j.down.val).subtype
    ((kostantBasis p j).sum_repr (gradeAction p j d (kostantBasis p j i))).symm
  rw [map_sum] at h
  simp only [map_smul] at h
  change _ = ∑ l, LinearMap.toMatrix (kostantBasis p j) (kostantBasis p j)
    (gradeAction p j d) l i • (kostantBasis p j l).val
  simp only [LinearMap.toMatrix_apply]
  exact h

variable {C : Type u} [CommRing C] [Algebra k C]

private def transform (d : p.basedRootDatumAut) (v : KostantTuple p C) : KostantTuple p C :=
  fun j => ((gradeMatrix p j d).val.map (algebraMap k C)).mulVec (v j)

set_option maxHeartbeats 600000 in
private theorem vector_transform (hg : GoodCharacteristic k p.base)
    (d : p.basedRootDatumAut) (v : KostantTuple p C) :
    Lie.targetMapLinear (p.basedRootDatumAutLift d).asIso.hom C (kostantVector p v) =
      kostantVector p (transform p d v) := by
  have hm : Lie.targetMapLinear (p.basedRootDatumAutLift d).asIso.hom k
      (principalMinus p) = principalMinus p :=
    map_principalMinus (p.isoOfBasedRootDatumAut d) hg
  simp only [kostantVector, map_add, map_sum, map_smul, lieKernelHomLinear_map, hm,
    matrixColumn, map_smulₛₗ, transform, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  refine congrArg (_ + ·) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]; rfl

variable {χ}

private theorem point_transform (hg : GoodCharacteristic k p.base)
    (hχ : IsCharacteristicMap p χ) (d : p.basedRootDatumAut) (v : KostantTuple p C) :
    kostantPoint p χ (transform p d v) =
      kostantPoint p χ v ≫ (toralBaseTransport k p.rootDatum d.val).asIso.hom := by
  unfold kostantPoint
  rw [← vector_transform p hg, ← Lie.vectorPoints_vectorMap, Category.assoc, hχ.pinned,
    Category.assoc]

open Langlands.GroupScheme.Cartier.FiniteDual

variable {δ₀ : ToralDilation k p.rootDatum} (hc : IsKostantCoordinates p χ δ₀)

section Sections

variable (T : Over (Spec (CommRingCat.of k)))

/-- Evaluate the split coordinate parametrization on global functions. -/
private def split (hc : IsKostantCoordinates p χ δ₀) :
    KostantTuple p (sections T) ≃ (T ⟶ toralBase k p.rootDatum) :=
  (Equiv.ofBijective _ (hc (sections T)).1).trans
    ((toralBasePoints k p.rootDatum (sections T)).symm.trans
      (specHomEquiv T (toralInvariants k p.rootDatum)))

private theorem split_apply (v : KostantTuple p (sections T)) :
    split p T hc v = (algΓAlgSpecAdjunction (CommRingCat.of k)).unit.app T ≫
      kostantPoint p χ (A := sections T) v := by
  change specHomEquiv T (toralInvariants k p.rootDatum)
    ((toralBasePoints k p.rootDatum (sections T)).symm
    (kostantPoint p χ (A := sections T) v)) = _
  rw [specHomEquiv_apply]
  exact congrArg (_ ≫ ·) ((toralBasePoints k p.rootDatum (sections T)).apply_symm_apply _)

private theorem split_natural {T U : Over (Spec (CommRingCat.of k))} (g : U ⟶ T)
    (v : KostantTuple p (sections T)) :
    split p U hc (fun j i => sectionsMap g (v j i)) = g ≫ split p T hc v := by
  rw [split_apply, split_apply, kostantPoint_map, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) ((algΓAlgSpecAdjunction (CommRingCat.of k)).unit.naturality g).symm

private theorem split_affine (v : KostantTuple p C) :
    split p (specOver (CommRingCat.of k) C) hc
      (fun j i => (Scheme.ΓSpecIso (CommRingCat.of C)).inv (v j i)) = kostantPoint p χ v := by
  let h := (sectionsSpec (CommRingCat.of k) C).symm.toAlgHom
  rw [split_apply]
  erw [kostantPoint_map p χ h v, ← Category.assoc]
  have htri := (algΓAlgSpecAdjunction (CommRingCat.of k)).right_triangle_components
    (op (CommAlgCat.of k C))
  exact (congrArg (· ≫ kostantPoint p χ v) htri).trans (Category.id_comp _)

private theorem split_transform (hg : GoodCharacteristic k p.base)
    (hχ : IsCharacteristicMap p χ) (d : p.basedRootDatumAut) (v : KostantTuple p (sections T)) :
    split p T hc (transform p d v) =
      split p T hc v ≫ (toralBaseTransport k p.rootDatum d.val).asIso.hom := by
  rw [split_apply, split_apply, point_transform p hg hχ, Category.assoc]

private theorem unit_gm (r : (sections T)ˣ) :
    (algΓAlgSpecAdjunction (CommRingCat.of k)).unit.app T ≫
      (Gm.affinePointsEquiv (R := CommRingCat.of (sections T))
        (specOver (CommRingCat.of k) (sections T)).hom).symm r = (Gm.pointsEquiv _ T).symm r := by
  apply (Gm.pointsEquiv _ T).injective
  rw [Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply]
  apply Units.ext
  change ((algΓAlgSpecAdjunction (CommRingCat.of k)).unit.app T).left.appTop
    (Gm.pointsEquiv _ (specOver (CommRingCat.of k) (sections T))
      ((Gm.affinePointsEquiv (R := CommRingCat.of (sections T))
        (specOver (CommRingCat.of k) (sections T)).hom).symm r)).val = _
  unfold Gm.affinePointsEquiv
  erw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  exact Corepresented.unit_appTop_ΓSpecIso_inv T r.val

private theorem split_scale (r : (sections T)ˣ) (v : KostantTuple p (sections T)) :
    split p T hc (kostantScale p r v) =
      δ₀.baseAction.act ((Gm.pointsEquiv _ T).symm r) (split p T hc v) := by
  rw [split_apply, split_apply, ← (hc (sections T)).2 r v, SchemeAction.naturality, unit_gm]

end Sections

section Dilation

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

@[instance_reducible] private def transfer {U V : Over S} (b : U ≅ V)
    (α : SchemeAction (Gm S).toGrp V) :
    SchemeAction (Gm S).toGrp U := by
  letI : ModObj (Gm S).X V := α
  letI : IsMonHom (Iso.refl (Gm S).X).hom := inferInstanceAs (IsMonHom (𝟙 (Gm S).X))
  exact ModObj.ofIso (Iso.refl (Gm S).X) b.symm

private theorem transfer_act {T U V : Over S} (b : U ≅ V) (α : SchemeAction (Gm S).toGrp V)
    (t : T ⟶ (Gm S).X) (x : T ⟶ U) :
    (transfer b α).act t x = α.act t (x ≫ b.hom) ≫ b.inv := by
  change lift t x ≫ (𝟙 (Gm S).X ⊗ₘ b.hom) ≫ α.hom ≫ b.inv = _
  rw [lift_map_assoc, Category.comp_id, ← Category.assoc]
  rfl

variable (δ₀)

omit [Finite I] in
private theorem space_comp (x : toralAlgebra k X →ₐ[k] C) :
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom x).op ≫ (toralSpaceIso k e).hom =
      (algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom (x.comp (toralAlgebraEquiv k e).toAlgHom)).op :=
  ((algSpec (CommRingCat.of k)).map_comp (CommAlgCat.ofHom x).op
    (CommAlgCat.ofHom (toralAlgebraEquiv k e).toAlgHom).op).symm

private theorem base_eval (x : specOver (CommRingCat.of k) C ⟶ toralBase k P) :
    (toralBasePoints k p.rootDatum C).symm (x ≫ (toralBaseIso k e).hom)
      (rootDiscriminant k p.rootDatum) =
    (toralBasePoints k P C).symm x (rootDiscriminant k P) := by
  obtain ⟨c, rfl⟩ := (toralBasePoints k P C).surjective x
  have h : toralBasePoints k P C c ≫ (toralBaseIso k e).hom =
      toralBasePoints k p.rootDatum C (c.comp (toralInvariantsEquiv k e).toAlgHom) :=
    ((algSpec (CommRingCat.of k)).map_comp (CommAlgCat.ofHom c).op
      (CommAlgCat.ofHom (toralInvariantsEquiv k e).toAlgHom).op).symm
  rw [h, Equiv.symm_apply_apply, Equiv.symm_apply_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, (toralEquivariance k _ _ _ _ _ _ _ _ e).2.2.1]

private def transported : ToralDilation k P where
  spaceAction := transfer (toralSpaceIso k e) δ₀.spaceAction
  baseAction := transfer (toralBaseIso k e) δ₀.baseAction
  linear B _ _ t x := by
    have h : dilateToralPoint t.val (x.comp (toralAlgebraEquiv k e).toAlgHom) =
        (dilateToralPoint t.val x).comp (toralAlgebraEquiv k e).toAlgHom := by
      apply toralAlgHom_ext
      intro y
      simp
    rw [transfer_act, space_comp, δ₀.linear, h, ← space_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  equivariant t x := by
    have h := (toralEquivariance k _ _ _ _ _ _ _ _ e).1
    rw [transfer_act, transfer_act]
    apply (cancel_mono (toralBaseIso k e).hom).mp
    rw [Category.assoc, ← h, ← Category.assoc, Category.assoc _ (toralSpaceIso k e).inv,
      Iso.inv_hom_id, Category.comp_id, Category.assoc _ (toralBaseIso k e).inv,
      Iso.inv_hom_id, Category.comp_id, δ₀.equivariant, Category.assoc, h, ← Category.assoc x]
  weight B _ _ t c := by
    rw [transfer_act, ← base_eval p e (_ ≫ (toralBaseIso k e).inv),
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    obtain ⟨b, hb⟩ := (toralBasePoints k p.rootDatum B).surjective
      (toralBasePoints k P B c ≫ (toralBaseIso k e).hom)
    rw [← hb, δ₀.weight]
    have h := base_eval p e (toralBasePoints k P B c)
    rw [← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    rw [h, Nat.card_congr e.indexEquiv]

private theorem base_scale (δ : ToralDilation k P)
    {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ (Gm (Spec (CommRingCat.of k))).X)
    (x : T ⟶ toralBase k p.rootDatum) :
    δ₀.baseAction.act t x ≫ (toralBaseIso k e).inv =
      δ.baseAction.act t (x ≫ (toralBaseIso k e).inv) := by
  have h : transported p e δ₀ = δ := (toralDilation k X I Y P).2.elim _ _
  rw [← h]
  change _ = (transfer (toralBaseIso k e) δ₀.baseAction).act _ _
  rw [transfer_act, Category.assoc x, Iso.inv_hom_id, Category.comp_id]

end Dilation

section Frames

variable {T U : Over S}

private def framed (A : ToralTwist f ρ a) (hc : IsKostantCoordinates p χ δ₀)
    (s : ρ.F.obj (op T)) : KostantTuple p Γ(T.left, ⊤) ≃ (T ⟶ A.base.bundle) :=
  (split p ((Over.map f).obj T) hc).trans
    (((toralBaseIso k e).symm.homToEquiv).trans
      (((Over.mapPullbackAdj f).homEquiv _ _).trans (A.base.chart s)))

private theorem framed_apply (s : ρ.F.obj (op T)) (v : KostantTuple p Γ(T.left, ⊤)) :
    framed p e A hc s v = A.base.chart s ((Over.mapPullbackAdj f).homEquiv _ _
      (split p ((Over.map f).obj T) hc v ≫ (toralBaseIso k e).inv)) := by
  rfl

private theorem framed_natural (g : U ⟶ T) (s : ρ.F.obj (op T)) (v : KostantTuple p Γ(T.left, ⊤)) :
    framed p e A hc (ρ.F.map g.op s) (fun j i => g.left.appTop (v j i)) =
      g ≫ framed p e A hc s v := by
  have h : (fun j i => g.left.appTop (v j i)) =
      (fun j i => sectionsMap ((Over.map f).map g) (v j i)) := by
    funext j i
    rfl
  rw [h, framed_apply, framed_apply, ← A.base.naturality, ← Adjunction.homEquiv_naturality_left,
    ← Category.assoc, ← split_natural]

private theorem framed_affine (b : Spec (CommRingCat.of C) ⟶ S)
    (hb : b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k C)))
    (s : ρ.F.obj (op (Over.mk b))) (v : KostantTuple p C) :
    framed p e A hc s (fun j i => (Scheme.ΓSpecIso (CommRingCat.of C)).inv (v j i)) =
      A.kostantChartPoint p e χ b hb s v := by
  let g : (Over.map f).obj (Over.mk b) ⟶ specOver (CommRingCat.of k) C :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans hb.symm)
  have h := split_natural p hc g (fun j i => (Scheme.ΓSpecIso (CommRingCat.of C)).inv (v j i))
  rw [split_affine] at h
  have hi : (fun j i => sectionsMap g ((Scheme.ΓSpecIso (CommRingCat.of C)).inv (v j i))) =
      (fun j i => (Scheme.ΓSpecIso (CommRingCat.of C)).inv (v j i)) := by
    funext j i
    rfl
  rw [hi] at h
  rw [framed_apply, h, Category.assoc]
  rfl

private theorem framed_scale (s : ρ.F.obj (op T)) (r : Γ(T.left, ⊤)ˣ)
    (v : KostantTuple p Γ(T.left, ⊤)) :
    framed p e A hc s (fun j => (r.val ^ kostantWeight p j) • v j) =
      (Hitchin.Dilation.ofGm E.baseAction).act r (framed p e A hc s v) := by
  rw [framed_apply, framed_apply, Hitchin.Dilation.ofGm_act, E.base_chart,
    relativeAct, MulEquiv.apply_symm_apply, Equiv.symm_apply_apply]
  have h := split_scale p hc ((Over.map f).obj T) r v
  have hv : (fun j => (r.val ^ kostantWeight p j) • v j) =
      kostantScale p (A := sections ((Over.map f).obj T)) r v := by
    funext j i
    rfl
  rw [hv, ← base_scale p e δ₀ δ, ← h]

omit [Finite I] in
private theorem conjugate_base (ha : PreservesPinningBase p e a) (d : D) :
    (toralBaseTransport k p.rootDatum (conjugate p e ha d⁻¹).val).asIso.hom ≫
      (toralBaseIso k e).inv =
    (toralBaseIso k e).inv ≫ (toralBaseTransport k P (a d⁻¹)).asIso.hom := by
  have h : (toralTransport k p.rootDatum (conjugate p e ha d).val).comp
      (toralAlgebraEquiv k e).symm.toAlgHom =
      (toralAlgebraEquiv k e).symm.toAlgHom.comp (toralTransport k P (a d)) := by
    apply toralAlgHom_ext
    intro x
    change toralTransport k p.rootDatum _ (toralMap k e.weightEquiv.symm.toLinearMap
      (toralLinear k x)) = toralMap k e.weightEquiv.symm.toLinearMap
        (toralTransport k P (a d) (toralLinear k x))
    rw [toralMap_linear, toralTransport_linear, toralTransport_linear, toralMap_linear]
    change toralLinear k (e.weightEquiv.symm ((a d).weightEquiv
      (e.weightEquiv (e.weightEquiv.symm x)))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hi : (invariantTransport k p.rootDatum (conjugate p e ha d).val).comp
      (toralInvariantsEquiv k e).symm.toAlgHom =
      (toralInvariantsEquiv k e).symm.toAlgHom.comp (invariantTransport k P (a d)) := by
    refine AlgHom.ext fun x => Subtype.ext ?_
    exact DFunLike.congr_fun h x.val
  rw [toralBaseTransport_hom, toralBaseTransport_hom, map_inv (conjugate p e ha), map_inv a,
    Subgroup.coe_inv, inv_inv, inv_inv]
  change specMap (R := CommRingCat.of k)
      (invariantTransport k p.rootDatum (conjugate p e ha d).val) ≫
      specMap (R := CommRingCat.of k) (toralInvariantsEquiv k e).symm.toAlgHom =
    specMap (R := CommRingCat.of k) (toralInvariantsEquiv k e).symm.toAlgHom ≫
      specMap (R := CommRingCat.of k) (invariantTransport k P (a d))
  rw [← specMap_comp, ← specMap_comp, hi]

private theorem framed_change (hg : GoodCharacteristic k p.base)
    (ha : PreservesPinningBase p e a) (hχ : IsCharacteristicMap p χ)
    (s : ρ.F.obj (op T)) (d : D) (v : KostantTuple p Γ(T.left, ⊤)) :
    framed p e A hc (ρ.act s (LocallyConstant.const T.left d))
      (transform p (C := sections ((Over.map f).obj T)) (conjugate p e ha d⁻¹) v) =
      framed p e A hc s v := by
  have hd : (relativeBaseAction f a d).asIso.hom =
      (Over.pullback f).map (toralBaseTransport k P (a d)).asIso.hom := rfl
  rw [framed_apply, framed_apply, A.base.changeFrame, hd,
    ← Adjunction.homEquiv_naturality_right, split_transform p hc _ hg hχ,
    Category.assoc _ _ (toralBaseIso k e).inv, conjugate_base, Category.assoc, Category.assoc,
    map_inv a, map_inv (toralBaseTransport k P),
    Aut.inv_asIso, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]

end Frames

end KostantCharts

open KostantCharts in
/-- Graded coordinates in every frame, obtained by applying the split coordinates
to relative global functions and transporting the result by the chosen frame. -/
def kostantCharts {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {δ₀ : ToralDilation k p.rootDatum} (hg : GoodCharacteristic k p.base)
    (ha : PreservesPinningBase p e a) (hχ : IsCharacteristicMap p χ)
    (hc : IsKostantCoordinates p χ δ₀) : KostantCharts p e E χ where
  R j := (gradeMatrix p j).comp (conjugate p e ha)
  coord s := (framed p e A hc s).symm
  natural g s x j i := by
    obtain ⟨v, rfl⟩ := (framed p e A hc s).surjective x
    rw [← framed_natural, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change s d x j := by
    obtain ⟨v, rfl⟩ := (framed p e A hc s).surjective x
    rw [Equiv.symm_apply_apply, ← framed_change p e hc hg ha hχ s d v, Equiv.symm_apply_apply]
    rfl
  homogeneous s r x j := by
    obtain ⟨v, rfl⟩ := (framed p e A hc s).surjective x
    rw [← framed_scale, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  affine b hb s v j i := by
    rw [← framed_affine p e hc b hb s v, Equiv.symm_apply_apply]

end Langlands.Ngo.ToralTwist
