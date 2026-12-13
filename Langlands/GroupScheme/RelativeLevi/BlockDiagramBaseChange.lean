import Langlands.GroupScheme.RelativeLevi.BlockPointDiagram
import Langlands.GroupScheme.SubgroupBaseChange

/-! # Pullback and transport of block diagrams -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.BlockPointModel

variable {J : Type} {n : ℕ} {R S : CommRingCat.{u}} {G H : GroupScheme (Spec R)}
  {T : CommGroupScheme (Spec R)} {t : T.toGrp ⟶ G} {p : H ⟶ G} {δ : H ⟶ T.toGrp}
  {d : J → Fin n → ℕ} (C : BlockPointModel d G)

/-- The pullback retains the same matrix entries on tests viewed over the old base. -/
def baseChange (b : Spec S ⟶ Spec R) : BlockPointModel d ((GroupScheme.baseChange b).obj G) where
  coord V := (C.coord ((Over.map b).obj V)).comp (baseChangePointsEquiv b G V).toMonoidHom
  restrict a x := by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, baseChangePointsEquiv_naturality]
    exact C.restrict ((Over.map b).map a) _
  faithful V := (C.faithful _).comp (baseChangePointsEquiv b G V).injective
  supported V x := C.supported _ _
  lift V x hx hy := by
    obtain ⟨y,hy⟩ := C.lift ((Over.map b).obj V) x hx hy
    exact ⟨(baseChangePointsEquiv b G V).symm y, by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, hy]⟩

variable (L : Diagram J n (T := T) t p δ)

/-- All three point tests persist under pullback, including the test for the kernel
of the pulled-back torus projection. -/
def Diagram.baseChange (b : Spec S ⟶ Spec R) : Diagram J n
    (T := (CommGroupScheme.baseChange b).obj T) ((GroupScheme.baseChange b).map t)
    ((GroupScheme.baseChange b).map p) ((GroupScheme.baseChange b).map δ) where
  label := L.label
  model := L.model.baseChange b
  diagonal V x := by
    erw [SubgroupFunctor.range_baseChangeHom b t, SubgroupFunctor.mem_baseChange]
    exact L.diagonal _ _
  triangular V x := by
    rw [SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.mem_baseChange]
    exact L.triangular _ _
  unipotent V y := by
    have h := L.unipotent ((Over.map b).obj V) (baseChangePointsEquiv b H V y)
    rw [mem_range_kernelι_iff, ← baseChangePointsEquiv_comp, ← baseChangePointsEquiv_comp,
      map_eq_one_iff _ (baseChangePointsEquiv b _ V).injective] at h
    exact (mem_range_kernelι_iff ((GroupScheme.baseChange b).map δ) y).trans h

section Transport

variable {F K : GroupScheme (Spec R)} {D : CommGroupScheme (Spec R)}
  {t' : D.toGrp ⟶ F} {p' : K ⟶ F} {δ' : K ⟶ D.toGrp}

/-- Read the coordinates through an isomorphism of the underlying groups. -/
def transport (e : F ≅ G) : BlockPointModel d F where
  coord V := (C.coord V).comp {
    toFun x := x ≫ e.hom.hom.hom
    map_one' := MonObj.one_comp _
    map_mul' := fun x y => MonObj.mul_comp _ _ _ }
  restrict a x := by
    change C.coord _ ((a ≫ x) ≫ e.hom.hom.hom) = _
    rw [Category.assoc]
    exact C.restrict _ _
  faithful V := (C.faithful V).comp (((Grp.forget _).mapIso e).homToEquiv).injective
  supported V x := C.supported V _
  lift V x hx hy := by
    obtain ⟨y,h⟩ := C.lift V x hx hy
    let E : (V ⟶ F.X) ≃ (V ⟶ G.X) := ((Grp.forget _).mapIso e).homToEquiv
    obtain ⟨z,rfl⟩ := E.surjective y
    exact ⟨z,h⟩

/-- Transport diagrams with arbitrary index sets through compatible isomorphisms. -/
def Diagram.transport (e : F ≅ G) (i : K ≅ H) (j : D.toGrp ≅ T.toGrp)
    (ht : t' ≫ e.hom = j.hom ≫ t) (hp : p' ≫ e.hom = i.hom ≫ p)
    (hδ : δ' ≫ j.hom = i.hom ≫ δ) : Diagram J n (T := D) t' p' δ' where
  label := L.label
  model := L.model.transport e
  diagonal V x := by
    rw [(isPointProduct_single e).mem_range (isPointProduct_single j)
      (g := fun _ => t) (fun _ => ht), forall_const]
    exact L.diagonal V _
  triangular V x := by
    rw [(isPointProduct_single e).mem_range (isPointProduct_single i)
      (g := fun _ => p) (fun _ => hp), forall_const]
    exact L.triangular V _
  unipotent V y := by
    rw [(isPointProduct_single j).mem_kernel (ρ := fun _ => i.hom) (K := fun _ => H)
      (g := fun _ => δ) (fun _ => hδ), forall_const]
    have h := L.unipotent V (y ≫ i.hom.hom.hom)
    rw [Category.assoc, ← Grp.comp_hom_hom, ← hp, Grp.comp_hom_hom, ← Category.assoc] at h
    exact h

end Transport

section Square

variable {X Y : CommRingCat.{u}} {G H : GroupScheme (Spec X)}
  {T : CommGroupScheme (Spec X)} {t : T.toGrp ⟶ G} {p : H ⟶ G} {δ : H ⟶ T.toGrp}
  (b : Spec R ⟶ Spec X) (c : Spec S ⟶ Spec R) (a : Spec Y ⟶ Spec X) (f : Spec S ⟶ Spec Y)

/-- Compare the two iterated pullbacks around a commuting square of bases. -/
def squareIso (h : c ≫ b = f ≫ a) :
    GroupScheme.baseChange b ⋙ GroupScheme.baseChange c ≅
      GroupScheme.baseChange a ⋙ GroupScheme.baseChange f :=
  (Functor.mapGrpNatIso (Over.pullbackComp c b) ≪≫ Functor.mapGrpCompIso).symm ≪≫
    eqToIso (congrArg GroupScheme.baseChange h) ≪≫
    (Functor.mapGrpNatIso (Over.pullbackComp f a) ≪≫ Functor.mapGrpCompIso)

/-- Transfer a diagram over the first base to the iterated pullback through the second. -/
def Diagram.pullbackSquare (h : c ≫ b = f ≫ a)
    (M : Diagram J n (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map t) ((GroupScheme.baseChange b).map p)
      ((GroupScheme.baseChange b).map δ)) :
    Diagram J n (T := (CommGroupScheme.baseChange f).obj ((CommGroupScheme.baseChange a).obj T))
      ((GroupScheme.baseChange f).map ((GroupScheme.baseChange a).map t))
      ((GroupScheme.baseChange f).map ((GroupScheme.baseChange a).map p))
      ((GroupScheme.baseChange f).map ((GroupScheme.baseChange a).map δ)) := by
  let E := (squareIso b c a f h).symm
  exact (M.baseChange c).transport (E.app G) (E.app H) (E.app T.toGrp)
    (E.hom.naturality t) (E.hom.naturality p) (E.hom.naturality δ)

end Square
end Langlands.GroupScheme.BlockPointModel
