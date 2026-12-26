import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.CentralIsogeny.Uniqueness
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Cartan.ConjugacyDensityProof
import Langlands.GroupScheme.SplitExistence.RationalProducts
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.TorusPointsPSubgroups
import Langlands.GroupScheme.Adjoint.AdjointRepresentationFinite
import Langlands.Endoscopy.Weighted.FacetSplitChart

/-! # Adjoint rigidity on the geometric points of a split chart -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet.SplitChart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
local notation "kbar" => AlgebraicClosure k

open Langlands.AlgebraicGeometry.PointTopology
section
variable {G H : GroupScheme (Spec (CommRingCat.of k))}

private theorem center_of_finite [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [ConnectedSpace G.X.left] (p : G ⟶ H) [IsFinite p.hom.hom.left]
    (g : rationalPoints G) (hg : g ≫ p.hom.hom = 1) :
    g ∈ (center G).carrier _ := by
  have hc : (G.innerIso g).hom = 𝟙 G := by
    apply finiteHom_cancel p
    rw [innerIso_hom_comp, hg, innerIso_one_hom, Category.comp_id, Category.id_comp]
  intro U a x
  have hx := G.comp_innerIso_hom g U x
  rw [hc, Grp.id_hom_hom, Category.comp_id] at hx
  have ha : a ≫ g = G.constantPoint g U := by
    unfold constantPoint
    congr 1
    exact CartesianMonoidalCategory.toUnit_unique _ _
  rw [ha]
  exact mul_inv_eq_iff_eq_mul.mp hx.symm

private def coeff (G : GroupScheme (Spec (CommRingCat.of k))) :
    rationalPoints G ≃* Lie.AffinePoints G k :=
  CocharacterSplitting.precompEquiv (ringTestSelfIso k)

private theorem coeff_comp (j : H ⟶ G) (x : rationalPoints H) :
    coeff G (x ≫ j.hom.hom) = coeff H x ≫ j.hom.hom :=
  (Category.assoc (ringTestSelfIso k).hom x j.hom.hom).symm

open scoped Matrix

private theorem representation_one [IsAffineHom G.X.hom] {d : ℕ}
    (c : Lie.FiniteCoordinates G d) (g : Lie.AffinePoints G k) (hg : adjoint G k g = 1) :
    g ≫ (Lie.adjointRepresentation c).hom.hom = 1 := by
  let A := CommAlgCat.of (CommRingCat.of k) k
  apply (GeneralLinear.affinePointsEquiv (Fin d) (CommRingCat.of k) A).injective
  rw [map_one]
  change (Lie.adjointRepresentation c).affineMatrix A g = 1
  apply Units.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  obtain ⟨X, rfl⟩ := (c.equiv A).surjective v
  change (Lie.adjointRepresentation c).affineAction A g (c.equiv A X) =
    (1 : Matrix (Fin d) (Fin d) A) *ᵥ c.equiv A X
  rw [Matrix.one_mulVec, Lie.adjointRepresentation_affineAction]
  change c.equiv A (adjoint G k g X) = _
  rw [hg]
  rfl

private theorem center_of_adjoint [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (g : rationalPoints G) (hg : adjoint G k (coeff G g) = 1) :
    g ∈ (center G).carrier _ := by
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence k G hG
  have hA := hq.isAdjoint.isSemisimple.isConnectedReductive
  let : Smooth A.X.hom := hA.smooth
  let : IsAffineHom A.X.hom := hA.isAffineHom
  let : ConnectedSpace A.X.left := hA.connectedSpace
  let c := Lie.finiteCoordinates G
  let : IsFinite (hq.adjointDesc c).hom.hom.left := hq.isFinite_adjointDesc c
  have he : (g ≫ q.hom.hom) ≫ (hq.adjointDesc c).hom.hom = 1 := by
    rw [Category.assoc, ← Grp.comp_hom_hom, hq.comp_adjointDesc]
    apply (coeff _).injective
    rw [coeff_comp, map_one]
    exact representation_one c _ hg
  have hc := center_of_finite (hq.adjointDesc c) _ he
  rw [hq.isAdjoint.center_eq_bot, SubgroupFunctor.bot_carrier, Subgroup.mem_bot] at hc
  exact (hq.mem_center_iff_comp_eq_one _ g).mpr hc

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

private theorem hom_ext_conjugates [IsAlgClosed k] (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ G) (hj : IsMaximalTorus j)
    {B : Type*} [Group B] (f g : rationalPoints G →* B)
    (h : ∀ (x : rationalPoints G) (t : rationalPoints T.toGrp),
      f (x * (t ≫ j.hom.hom) * x⁻¹) = g (x * (t ≫ j.hom.hom) * x⁻¹)) : f = g := by
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let : IrreducibleSpace G.X.left := DynamicConnected.irreducibleSpace_of_smooth G
  let : Smooth T.X.hom := hj.1.smooth
  let : Smooth (G.X ⊗ T.X).hom := smooth_tensor _ _ inferInstance inferInstance
  obtain ⟨U, ho, hd, hr⟩ := CartanConjugacyDensity.exists_isOpen_dense_subset_range_conjugation
    (hj.isCartanSubgroup_of_centralizerStatement maximalTorusCentralizer hG)
  have hu (x : rationalPoints G) (hx : x.left (IsLocalRing.closedPoint k) ∈ U) : f x = g x := by
    obtain ⟨z, hz⟩ := HomogeneousClosedImmersion.exists_rational_lift
      (BorelPointContainment.conjugation j) x (hr hx)
    rw [← hz]
    simp only [BorelPointContainment.conjugation, MonObj.comp_mul, GrpObj.comp_inv,
      ← Category.assoc]
    exact h (z ≫ fst G.X T.X) (z ≫ snd G.X T.X)
  apply MonoidHom.ext
  intro x
  obtain ⟨u, v, huv, hu', hv'⟩ := SplitExistence.exists_mul_mem_open ho hd.nonempty x
  rw [huv, map_mul, map_mul, hu u hu', hu v hv']

end

private theorem pow_center {G : GroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (j : T.toGrp ⟶ G) (hj : IsMaximalTorus j) (p : ℕ) [Fact p.Prime] [CharP k p]
    (g : rationalPoints G) (hc : g ∈ (center G).carrier _) (n : ℕ) (hg : g ^ p ^ n = 1) :
    g = 1 := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsClosedImmersion j.hom.hom.left := hj.2.1
  let : Mono j.hom.hom := Over.mono_of_mono_left _
  let : IsAffineHom T.toGrp.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  let : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have ht := center_le_torusCentralizer j _ hc
  rw [maximalTorusCentralizer k G hG T j hj] at ht
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp ht
  have ht1 : t = 1 := by
    apply (pow_prime_pow_eq_one_iff_of_isTorus p hj.1 n t).mp
    apply (cancel_mono j.hom.hom).mp
    rw [MonObj.pow_comp, MonObj.one_comp]
    exact hg
  rw [ht1, MonObj.one_comp]

local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G
local instance splitAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

variable (S : SplitChart R k)

/-- Rational points of the group after base change to the algebraic closure,
viewed as geometric points of the original group. -/
def geometricEquiv : rationalPoints (extG S.G) ≃* GeometricLie.Points kbar S.G :=
  (coeff (extG S.G)).trans (Lie.affineBaseChangeEquiv k kbar S.G kbar)

private theorem center_geometric (x : rationalPoints (extG S.G))
    (had : adjoint S.G kbar (geometricEquiv S x) = 1) :
    x ∈ (center (extG S.G)).carrier _ := by
  apply center_of_adjoint S.p.toSplitPinning.isConnectedReductive
  apply LinearMap.ext
  intro X
  apply (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).injective
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint]
  change adjoint S.G kbar (geometricEquiv S x) _ = _
  rw [had]
  rfl

/-- The kernel on geometric points of the adjoint representation has no
nontrivial elements of order a power of the characteristic. -/
theorem eq_one_of_adjoint_of_pow [Finite k] (g : GeometricLie.Points kbar S.G)
    (had : adjoint S.G kbar g = 1) (n : ℕ) (hp : g ^ (ringChar k ^ n) = 1) : g = 1 := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let : CharP kbar (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k kbar).injective (ringChar k)
  obtain ⟨x, rfl⟩ := (geometricEquiv S).surjective g
  have he : x = 1 := by
    apply pow_center S.p.toSplitPinning.isConnectedReductive S.p.toSplitPinning.inclusion
      S.p.toSplitPinning.isMaximalTorus (ringChar k) x (center_geometric S x had) n
    apply (geometricEquiv S).injective
    rwa [map_one, map_pow]
  rw [he, map_one]

private theorem commute_of_adjoint_eq (x y : GeometricLie.Points kbar S.G)
    (h : adjoint S.G kbar x = adjoint S.G kbar y) (z : GeometricLie.Points kbar S.G) :
    Commute (y⁻¹ * x) z := by
  obtain ⟨u, hu⟩ := (geometricEquiv S).surjective (y⁻¹ * x)
  obtain ⟨v, rfl⟩ := (geometricEquiv S).surjective z
  have hc : u ∈ (center (extG S.G)).carrier _ := by
    apply center_geometric S
    rw [hu, map_mul, h, ← map_mul, inv_mul_cancel, map_one]
  rw [← hu]
  exact (commute_of_mem_center hc v).map (geometricEquiv S)

/-- Homomorphisms on geometric points of a split chart agree if they agree
on the chart torus and after applying the adjoint representation. -/
theorem hom_ext_of_adjoint (f g : GeometricLie.Points kbar S.G →* GeometricLie.Points kbar S.G)
    (had : ∀ x, adjoint S.G kbar (f x) = adjoint S.G kbar (g x))
    (ht : ∀ t, f (S.point t) = g (S.point t)) : f = g := by
  let e := geometricEquiv S
  have he : f.comp e.toMonoidHom = g.comp e.toMonoidHom := by
    apply hom_ext_conjugates S.p.toSplitPinning.isConnectedReductive
      S.p.toSplitPinning.inclusion S.p.toSplitPinning.isMaximalTorus
    intro x t
    let j := S.p.toSplitPinning.inclusion
    have ht' : f (e (t ≫ j.hom.hom)) = g (e (t ≫ j.hom.hom)) := by
      simp only [e, geometricEquiv, MulEquiv.trans_apply, coeff_comp]
      exact ht _
    change f (e (x * (t ≫ j.hom.hom) * x⁻¹)) = g (e (x * (t ≫ j.hom.hom) * x⁻¹))
    simp only [map_mul, map_inv, ht']
    have hc := (commute_of_adjoint_eq S (f (e x)) (g (e x)) (had (e x))
      (g (e (t ≫ j.hom.hom)))).eq
    have hc' := congrArg (fun b => g (e x) * b * (f (e x))⁻¹) hc
    group at hc'
    simpa only [zpow_neg_one] using hc'
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun he y

end Langlands.Endoscopy.Weighted.Facet.SplitChart
