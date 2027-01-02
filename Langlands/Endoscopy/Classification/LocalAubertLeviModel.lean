import Langlands.Endoscopy.Classification.AubertLeviChambers
import Langlands.Endoscopy.Classification.AubertLeviHaar
import Langlands.Endoscopy.Classification.LocalPrincipalNormLine
import Langlands.GroupScheme.Rational.LocalFieldDensity
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Rational Levi models in the central translation calculation -/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances
universe u g r m n

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G H M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left]
    {α : G ≅ G} {β : M ≅ M}
    {U : LocalGroup.{g}} {V : LocalGroup.{r}} {θ : MulAut U.X}
    {I : LocalGroup.{m}} {τ : MulAut I.X}
    {D : Descent U θ I τ} {L : LeviCoordinates α β}
    {e : OrbitModel U θ α} {i : OrbitModel I τ β}

namespace LeviModel

private theorem embedding (D : Descent U θ I τ) : IsEmbedding D.chart.i := by
  have h := D.chart.product.isEmbedding.comp (isEmbedding_prodMkLeft (1 : D.chart.U))
  have eq : (D.chart.i : I.X → U.X) =
      (fun p : I.X × D.chart.U => (TwistedSpace.ofAut θ).right (D.chart.j p.1) p.2.val) ∘
        (fun y => (y, (1 : D.chart.U))) := by
    funext y
    change D.chart.i y = (TwistedSpace.ofAut θ).right (D.chart.j y) 1
    rw [TwistedSpace.right_one, D.inclusion]
  rw [eq]
  exact h

/-- The inverse on the Levi is continuous by restriction of the ambient chart. -/
def points (h : LeviModel L D e i) (he : Continuous e.e.symm) : I.X ≃ₜ* rationalPoints M where
  toMulEquiv := i.e
  continuous_toFun := h.continuous
  continuous_invFun := by
    refine (embedding D).continuous_iff.mpr ?_
    have eq : D.chart.i ∘ i.e.symm = e.e.symm ∘ L.chart.i := by
      funext y
      apply e.e.injective
      simp only [Function.comp_apply, h.group, MulEquiv.apply_symm_apply]
    change Continuous (D.chart.i ∘ i.e.symm)
    rw [eq]
    exact he.comp L.chart.i.continuous

/-- Reductive point structure on the actual topological Levi. -/
theorem reductive [LocallyOfFiniteType M.X.hom] (h : LeviModel L D e i)
    (he : Continuous e.e.symm) : I.ReductivePoints F :=
  .ofEquiv L.rational.isConnectedReductive (h.points he)

set_option maxHeartbeats 1000000 in
/-- Zariski density on the connected reductive Levi promotes commutation in
its local group to centrality on every test scheme. -/
theorem central (_h : LeviModel L D e i) (z : Subgroup.center I.X) :
    i.e z.val ∈ (center M).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
  have hr := L.rational.isConnectedReductive
  have := hr.smooth
  have := hr.isAffineHom
  have := hr.connectedSpace
  have : IsReduced M.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ M.X.hom
  let t : M.X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F))) := Over.homMk M.X.hom (by simp)
  have unique {S : Over (Spec (CommRingCat.of F))} (a b : S ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F)))) : a = b :=
    Over.OverMorphism.ext (by simpa using (Over.w a).trans (Over.w b).symm)
  have eq : (t ≫ i.e z.val) * 𝟙 M.X = 𝟙 M.X * (t ≫ i.e z.val) := by
    apply hom_ext_of_denseRationalPoints (hasDenseRationalPoints_of_localField F M)
    intro y
    rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, unique (y ≫ t) (𝟙 _),
      Category.id_comp, Category.comp_id]
    obtain ⟨x,rfl⟩ := i.e.surjective y
    exact (map_mul i.e _ _).symm.trans ((congrArg i.e (Subgroup.mem_center_iff.mp z.property x).symm).trans
      (map_mul i.e _ _))
  intro S a y
  have hy := congrArg (y ≫ ·) eq
  simp only [MonObj.comp_mul, Category.comp_id] at hy
  rw [unique a (y ≫ t), Category.assoc]
  exact hy

/-- The same element is central on the geometric points used in a norm line. -/
theorem geometric_central (h : LeviModel L D e i) (z : Subgroup.center I.X) :
    baseChangeBasePoint (toAlgebraicClosure F) M (i.e z.val) ∈
      Subgroup.center (rationalPoints (geometricGroup M)) := by
  let b := toAlgebraicClosure F
  let T := Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F))))
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply (baseChangePointsEquiv b M T).injective
  have he := baseChangePointsEquiv_constantPoint b M (i.e z.val) T
  rw [constantPoint_self] at he
  rw [map_mul, map_mul, he]
  exact ((h.central z) _ (Over.homMk _ (by simp)) (baseChangePointsEquiv b M T y)).symm.eq

end LeviModel

variable [CharZero F] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType M.X.hom] {K : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine K.X.left] [LocallyOfFiniteType K.X.hom]
    {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {J : LocalGroup.{n}} {D' : Descent V 1 J 1} {Q : LeviCoordinates (Iso.refl H) (Iso.refl K)}
    {j : OrbitModel J 1 (Iso.refl K)}
    [SecondCountableTopology U.X] [SecondCountableTopology V.X]
    {C : OrbitChart (Rational.group P.dg) U (rationalPoints.mapEquiv α) θ}
    {B : OrbitChart (Rational.group S.dg) V 1 1}
    {N : NormData α (Iso.refl H)} {R : Rational.MatchingData N P S} {A : CentralParameter F}
    {X : Set (rationalPoints (geometricGroup M))} {Y : Set (rationalPoints (geometricGroup K))}
    {z : Fˣ →ₜ* Subgroup.center I.X} {w : Fˣ →ₜ* Subgroup.center J.X}

set_option maxHeartbeats 1800000 in
/-- A matched cocharacter on the Levi torus and a factor comparison suffice
for central translation when the same Levi models define the chambers. -/
theorem CentralRay.ofLeviModels (motion : MeasuredMotionStatement.{u,g,r,m,n})
    (line : NormLineStatement.{u}) (t : Fˣ) (k : ℕ)
    (full : FullMeasures P) (torus : S.TorusMeasures)
    (hi : LeviModel L D C.sourceModel i) (hj : LeviModel Q D' B.targetModel j)
    (hx : L.GeometricChamber X) (hy : Q.GeometricChamber Y)
    (levi : NormData β (Iso.refl K)) (proj : ∀ y, E.project y = y)
    (gal : N.GaloisStable) (forward : LeviMatching.Forward L Q N levi)
    (compare : ∀ s, levi.chart.targetT (levi.chart.ξPoints s) * levi.chart.e' ∈ Y →
      levi.chart.sourceT s * levi.chart.e ∈ X)
    (matched : ∀ a, ∃ s,
      levi.chart.sourceT s = baseChangeBasePoint (toAlgebraicClosure F) M (i.e (z a).val) ∧
      levi.chart.targetT (levi.chart.ξPoints s) =
        baseChangeBasePoint (toAlgebraicClosure F) K (j.e (w a).val))
    (cochar : ∃ χ, L.Defines χ ∧ ∀ a,
      L.geometricGroupMap (baseChangeBasePoint (toAlgebraicClosure F) M (i.e (z a).val)) =
        rationalPoints.map (Dynamic.baseChangeCocharacter (toAlgebraicClosure F) χ)
          ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F))))).symm
            (Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom a)))
    (factor : A.OnChambers R C B D D' (i.chamber X) (j.chamber Y) z w) :
    CentralRay R C B D D' (i.chamber X) (j.chamber Y) (z t) (w t) (A.value t) k := by
  let := L.rational.isConnectedReductive.isAffineHom
  let := Q.rational.isConnectedReductive.isAffineHom
  let := (hi.reductive C.e.continuous).haar.2
  let := (hj.reductive B.e.continuous).haar.2
  refine CentralRay.ofNormLine motion t k full torus hi hj hx hy
    (fun a => hi.central (z a)) (fun a => hj.central (w a)) ?_ factor
  exact line N levi E L Q X Y _ _ (t ^ k) proj gal forward hy compare
    (fun a => hj.geometric_central (w a)) matched cochar

end Langlands.Endoscopy.Classification.PrincipalCuts
