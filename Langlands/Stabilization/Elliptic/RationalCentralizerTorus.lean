import Langlands.Stabilization.Elliptic.RationalTransferSteps
import Langlands.Stabilization.Elliptic.StrongRepresentativeDescent
import Langlands.Stabilization.Elliptic.RegularTransferUnique
import Langlands.GroupScheme.Rational.RegularConjugateCentralizerTorus
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # The centralizer of a rational strongly regular point is a rational maximal torus -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RationalCentralizer

/-- Conjugation by a point transports a representative of the centralizer of a section to a
representative of the centralizer of the conjugate section. -/
theorem isRepresentedBy_conj {S : Scheme} {G H : GroupScheme S} {j : H ⟶ G}
    {y y' : Over.mk (𝟙 S) ⟶ G.X} (hj : (G.pointCentralizer y).IsRepresentedBy j)
    (g : Over.mk (𝟙 S) ⟶ G.X) (hg : g * y * g⁻¹ = y') :
    (G.pointCentralizer y').IsRepresentedBy (j ≫ (G.innerIso g).hom) := by
  refine ⟨(hj.comp_iso _).1, ?_⟩
  ext V w
  rw [MaximalTorusParameterExistence.mem_range_comp_innerIso_iff, hj.2, mem_pointCentralizer,
    mem_pointCentralizer, ← hg, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]
  have hcp : G.constantPoint g V = toUnit V ≫ g := by
    unfold constantPoint
    rw [toUnit_unique (Over.homMk (U := V) (V := Over.mk (𝟙 S)) V.hom (by simp)) (toUnit V)]
  rw [hcp]
  exact StrongDescent.conj_comm_aux _ _ _

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F

/-- The base change of a representative of the centralizer of a rational section represents
the centralizer of the base-changed section. -/
theorem isRepresentedBy_baseChange {G T : GroupScheme (Spec (CommRingCat.of F))} {i : T ⟶ G}
    {x : SectionPoints F G} (hi : (G.pointCentralizer x).IsRepresentedBy i) :
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
      (baseChangeSectionHom (algebraBaseMap F K) G x)).IsRepresentedBy
        ((GroupScheme.baseChange (algebraBaseMap F K)).map i) := by
  have hrep := hi.baseChange (algebraBaseMap F K)
  rw [pointCentralizer_baseChange] at hrep
  change (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
    ((baseChangeBasePointsEquiv (algebraBaseMap F K) G).symm
      (toUnit (Over.mk (algebraBaseMap F K)) ≫ x))).IsRepresentedBy _ at hrep
  rw [baseChangeBasePointsEquiv_symm_toUnit] at hrep
  exact hrep

/-- A section lies in the range of a representative of its own centralizer. -/
theorem exists_point_of_isRepresentedBy {S : Scheme} {G T : GroupScheme S} {i : T ⟶ G}
    {x : Over.mk (𝟙 S) ⟶ G.X} (hi : (G.pointCentralizer x).IsRepresentedBy i) :
    ∃ t : Over.mk (𝟙 S) ⟶ T.X, t ≫ i.hom.hom = x := by
  have hx : x ∈ (G.pointCentralizer x).carrier (Over.mk (𝟙 S)) := by
    have h1 : toUnit (Over.mk (𝟙 S)) ≫ x = x := by
      rw [show toUnit (Over.mk (𝟙 S)) = 𝟙 (Over.mk (𝟙 S)) from toUnit_unique _ _]
      exact Category.id_comp x
    rw [mem_pointCentralizer, h1]
  rw [← hi.2] at hx
  exact SubgroupFunctor.mem_range.mp hx

/-- The commutative group scheme underlying a torus. -/
def commOfTorus {k : Type} [Field k] (T : GroupScheme (Spec (CommRingCat.of k)))
    (hT : IsTorus T) : CommGroupScheme (Spec (CommRingCat.of k)) :=
  { toGrp := T, comm := hT.isCommMonObj }

/-- An isomorphism of underlying group schemes, as an isomorphism of commutative group
schemes. -/
def commIso {S : Scheme} {X Y : CommGroupScheme S} (e : X.toGrp ≅ Y.toGrp) : X ≅ Y where
  hom := Additive.ofMul e.hom
  inv := Additive.ofMul e.inv
  hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
  inv_hom_id := congrArg Additive.ofMul e.inv_hom_id

theorem groupHom_commIso_hom {S : Scheme} {X Y : CommGroupScheme S} (e : X.toGrp ≅ Y.toGrp) :
    CommGroupScheme.groupHom (commIso e).hom = e.hom := rfl

/-- If an isomorphism `e` of group schemes over `S'` satisfies `e ≫ i_{S'} = j ≫ Int(g)`,
and `g` conjugates the image of `τ` under `j` to the base change of `γ₀ = i(t')`, then `e`
takes `τ` to the base change of `t'`. -/
theorem comp_iso_eq_baseChangeSectionHom {S S' : Scheme} (b : S' ⟶ S) {G T : GroupScheme S}
    {A : GroupScheme S'} (i : T ⟶ G) (j : A ⟶ (GroupScheme.baseChange b).obj G)
    (e : A ≅ (GroupScheme.baseChange b).obj T)
    (g : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj G).X)
    (he : e.hom ≫ (GroupScheme.baseChange b).map i =
      j ≫ (((GroupScheme.baseChange b).obj G).innerIso g).hom)
    [Mono ((GroupScheme.baseChange b).map i).hom.hom]
    (τ : Over.mk (𝟙 S') ⟶ A.X) (γ₀ : Over.mk (𝟙 S) ⟶ G.X) (t' : Over.mk (𝟙 S) ⟶ T.X)
    (ht' : t' ≫ i.hom.hom = γ₀)
    (hg : g * (τ ≫ j.hom.hom) * g⁻¹ = baseChangeSectionHom b G γ₀) :
    τ ≫ e.hom.hom.hom = baseChangeSectionHom b T t' := by
  have h1 := congrArg (fun f => τ ≫ f.hom.hom) he
  simp only [Grp.comp_hom_hom] at h1
  rw [← cancel_mono ((GroupScheme.baseChange b).map i).hom.hom, Category.assoc, h1,
    ← Category.assoc, comp_innerIso_hom, constantPoint_self, hg,
    ← baseChangeSectionHom_naturality, ht']

end RationalCentralizer

open RationalCentralizer

/-- **The centralizer of a rational point conjugate to a strongly regular point of a maximal
torus is a rational maximal torus.** -/
theorem rationalCentralizerTorus : RationalCentralizerTorusStatement := by
  intro F _ _ G hG a τ hτ γ₀ g hg
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  -- the centralizer of `γ₀` is a closed subgroup over `F`
  obtain ⟨T, i, hrep, hcl⟩ := G.pointCentralizer_isClosedRepresentable γ₀
  -- it is a torus
  have hS : IsTorus ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus.toGrp) := IsTorus.baseChange a.isMaximal.1
  have hj : (((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).pointCentralizer
      ((baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) G).symm (baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) G (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion) τ)))).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion) := by
    rw [MulEquiv.symm_apply_apply]
    exact hτ
  have hg' : baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) G (g⁻¹) * (toUnit _ ≫ γ₀) * (baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) G (g⁻¹))⁻¹ =
      𝟙 _ ≫ baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) G (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion) τ) := by
    rw [Category.id_comp]
    apply (baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) G).symm.injective
    simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]
    rw [baseChangeBasePointsEquiv_symm_toUnit, ← hg]
    group
  have hT : IsTorus T :=
    isTorus_of_isRepresentedBy_pointCentralizer (E := AlgebraicClosure F) hS hj (𝟙 _) _ hg' hrep
  -- the two representatives of the centralizer of the base change of `γ₀`
  have hrepK : (((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).pointCentralizer
      (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) G γ₀)).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map i) := isRepresentedBy_baseChange hrep
  have hconj : (((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).pointCentralizer
      (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) G γ₀)).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion ≫ (((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).innerIso g).hom) := isRepresentedBy_conj hτ g hg
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus.toGrp ≅ (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj T,
      e₀.hom ≫ (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map i = (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion ≫ (((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).innerIso g).hom :=
    ⟨hconj.isoOfIsRepresentedBy hrepK,
      SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _⟩
  -- maximality
  have hmaxa : IsMaximalTorus (T := (CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion) :=
    (maximalTorusBaseChange F (AlgebraicClosure F) G a.torus a.inclusion a.isMaximal.1
      a.isMaximal.2.1).mp a.isMaximal
  have hmaxg := IsMaximalTorus.comp_iso hmaxa (((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).innerIso g)
  have hmaxi' := IsMaximalTorus.iso_comp (T' := (CommGroupScheme.baseChange
    (algebraBaseMap F (AlgebraicClosure F))).obj (commOfTorus T hT))
    (T := (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus)
    e₀.symm hmaxg
  have hBi : (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map i = e₀.symm.hom ≫ (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion ≫ (((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).innerIso g).hom := by
    rw [← he₀, Iso.symm_hom, Iso.inv_hom_id_assoc]
  have hmaxK : IsMaximalTorus (T := (CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).obj (commOfTorus T hT)) ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map i) := by
    rw [hBi]
    exact hmaxi'
  have hmax : IsMaximalTorus (T := commOfTorus T hT) i := IsMaximalTorus.of_baseChange hcl hmaxK
  let a' : Choice F G :=
    { torus := commOfTorus T hT, inclusion := i, isMaximal := hmax, derived := a.derived,
      cover := a.cover, derivedInclusion := a.derivedInclusion, covering := a.covering,
      isCover := a.isCover }
  obtain ⟨t', ht'⟩ := exists_point_of_isRepresentedBy hrep
  refine ⟨a', t', ht', hrep, commIso e₀, ?_, ?_⟩
  · change (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion ≫ (((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).innerIso g).hom = e₀.hom ≫ (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map i
    exact he₀.symm
  · have : Mono ((GroupScheme.baseChange
        (algebraBaseMap F (AlgebraicClosure F))).map i).hom.hom := hrepK.1
    exact comp_iso_eq_baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) i _ e₀ g he₀
      τ γ₀ t' ht' hg

end Langlands.Stabilization.Elliptic
