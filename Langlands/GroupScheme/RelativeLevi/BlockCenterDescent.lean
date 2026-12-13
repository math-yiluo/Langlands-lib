import Langlands.GroupScheme.RelativeLevi.BlockFactorDescent
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Adjoint.GeometricBaseChange
import Langlands.GroupScheme.Torus.UnipotentQuotientClosed
import Langlands.GroupScheme.Torus.Induced

/-! # Descent of centres from products on test schemes -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {S S' : Scheme.{u}} {G H : GroupScheme S}

namespace BlockPointModel.IsPointProduct

variable {J : Type} {F K : J → GroupScheme S}
  {π : ∀ a, G ⟶ F a} {ρ : ∀ a, H ⟶ K a}

/-- The projections identify the group of test points with a product of groups. -/
def pointsEquiv (hπ : IsPointProduct π) (V : Over S) :
    (V ⟶ G.X) ≃* (∀ a, V ⟶ (F a).X) where
  __ := Equiv.ofBijective _ (hπ V)
  map_mul' x y := by
    funext a
    exact MonObj.mul_comp x y (π a).hom.hom

theorem mem_center_iff (hπ : IsPointProduct π) (V : Over S) (x : V ⟶ G.X) :
    x ∈ (center G).carrier V ↔ ∀ a, x ≫ (π a).hom.hom ∈ (center (F a)).carrier V := by
  classical
  constructor
  · intro hx a U f y
    let v : ∀ j, U ⟶ (F j).X := Pi.mulSingle a y
    have h := (hx U f ((hπ.pointsEquiv U).symm v)).map (hπ.pointsEquiv U)
    rw [MulEquiv.apply_symm_apply] at h
    have ha := congrFun h.eq a
    simp only [Pi.mul_apply, v, Pi.mulSingle_eq_same] at ha
    rw [← Category.assoc]
    exact ha
  · intro hx U f y
    apply (commute_iff_eq _ _).mpr
    apply (hπ U).injective
    funext a
    dsimp only
    rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc]
    exact (hx a U f (y ≫ (π a).hom.hom)).eq

theorem center_represented (hπ : IsPointProduct π) (hρ : IsPointProduct ρ)
    {f : H ⟶ G} {g : ∀ a, K a ⟶ F a} (h : ∀ a, f ≫ π a = ρ a ≫ g a)
    (hg : ∀ a, (center (F a)).IsRepresentedBy (g a)) : (center G).IsRepresentedBy f := by
  refine ⟨hρ.mono h (fun a => (hg a).1), ?_⟩
  ext V x
  rw [hπ.mem_range hρ h, hπ.mem_center_iff]
  exact forall_congr' fun a => by rw [(hg a).2]

end BlockPointModel.IsPointProduct

variable (b : S' ⟶ S) [QuasiCompact b] [Flat b] [Surjective b]

/-- Monicity and equality of the range with the functorial centre descend together. -/
theorem center_represented_of_fpqc {z : H ⟶ G}
    (h : (center ((GroupScheme.baseChange b).obj G)).IsRepresentedBy
      ((GroupScheme.baseChange b).map z)) : (center G).IsRepresentedBy z := by
  have hm : Mono z.hom.hom := by
    constructor
    intro V x y he
    let U : Over S' := (Over.pullback b).obj V
    let q : (Over.map b).obj U ⟶ V := Over.homMk (pullback.fst V.hom b) pullback.condition
    have : EffectiveEpi q.left := by
      change EffectiveEpi (pullback.fst V.hom b)
      infer_instance
    have := h.1
    let e := baseChangePointsEquiv b H U
    have hxy : e.symm (q ≫ x) = e.symm (q ≫ y) := by
      apply (cancel_mono ((GroupScheme.baseChange b).map z).hom.hom).mp
      apply (baseChangePointsEquiv b G U).injective
      rw [baseChangePointsEquiv_comp, baseChangePointsEquiv_comp]
      simp only [e, MulEquiv.apply_symm_apply, Category.assoc, he]
    apply Over.OverMorphism.ext
    apply (cancel_epi q.left).mp
    exact congrArg (fun w => w.left) (e.symm.injective hxy)
  have he := h.2
  rw [SubgroupFunctor.range_baseChangeHom, center_baseChange] at he
  refine ⟨hm, le_antisymm ?_ (SubgroupFunctor.le_range_of_baseChange_le b z he.ge)⟩
  intro V x hx W a y
  let U : Over S' := (Over.pullback b).obj W
  let q : (Over.map b).obj U ⟶ W := Over.homMk (pullback.fst W.hom b) pullback.condition
  have : EffectiveEpi q.left := by
    change EffectiveEpi (pullback.fst W.hom b)
    infer_instance
  let e := baseChangePointsEquiv b G U
  have hq : q ≫ a ≫ x ∈ (center G).carrier ((Over.map b).obj U) := by
    have hh : e.symm (q ≫ a ≫ x) ∈ ((SubgroupFunctor.range z).baseChange b).carrier U := by
      rw [SubgroupFunctor.mem_baseChange]
      simp only [e, MulEquiv.apply_symm_apply]
      exact (SubgroupFunctor.range z).comp_mem q ((SubgroupFunctor.range z).comp_mem a hx)
    rw [he, SubgroupFunctor.mem_baseChange] at hh
    simpa only [e, MulEquiv.apply_symm_apply] using hh
  apply (commute_iff_eq _ _).mpr
  have eq := (commute_of_mem_center hq (q ≫ y)).eq
  rw [← MonObj.comp_mul, ← MonObj.comp_mul] at eq
  apply Over.OverMorphism.ext
  apply (cancel_epi q.left).mp
  exact congrArg (fun w => w.left) eq

theorem IsInducedTorus.center_of_represented {k : Type u} [Field k]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {A : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType A.X.hom] [IsAffineHom A.X.hom]
    {z : T.toGrp ⟶ A} (hT : IsInducedTorus T) (hz : (center A).IsRepresentedBy z) :
    IsSchemeTheoreticCenter z := by
  have := hz.1
  exact ⟨hT.isTorus.isClosedSubgroup_of_mono z, hz.2⟩

end Langlands.GroupScheme
