import Langlands.Stabilization.Elliptic.InnerRealizationDualProof
import Langlands.GroupScheme.Rational.PureInnerTwistTorusReduction
import Langlands.GroupScheme.Rational.GeometricPointHom
import Langlands.GroupScheme.Torus.CocharacterSublattice

/-! # A rational point of a torus whose image under an embedding has a strongly regular power -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TwistedTorusRegularPoint

/-- Multiplication by a positive integer on a torus over the algebraic closure of a field of
characteristic zero is surjective on the underlying space. -/
theorem surjective_multiplication {F : Type} [Field F] [CharZero F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) (m : ℕ)
    (hm : 0 < m) :
    Function.Surjective (multiplication ((CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).obj T).toGrp (m : ℤ)).hom.hom.left := by
  have hS := isSplitTorus_baseChange_algebraicClosure T hT
  let R := hS.realizeCocharacterSublattice ⊤ m hm (fun _ => Submodule.mem_top)
  rw [← R.reverse_hom]
  have : Surjective (CommGroupScheme.groupHom R.reverse).hom.hom.left :=
    R.reverse_isIsogeny.2.2
  have : Surjective (CommGroupScheme.groupHom R.hom).hom.hom.left := R.hom_isIsogeny.2.2
  have : Surjective ((CommGroupScheme.groupHom R.reverse ≫
      CommGroupScheme.groupHom R.hom).hom.hom.left) := by
    change Surjective ((CommGroupScheme.groupHom R.reverse).hom.hom.left ≫
      (CommGroupScheme.groupHom R.hom).hom.hom.left)
    infer_instance
  exact Scheme.Hom.surjective _

end TwistedTorusRegularPoint

open TwistedTorusRegularPoint in
/-- Let `j : A → G` be a maximal torus of a connected reductive group over a field of
characteristic zero, `T` a torus and `f : T → A` an isomorphism over the algebraic closure.
For every positive integer `m` some rational point `t` of `T` has the property that the
`m`-th power of `j(f(t))` is strongly regular: its all-test centralizer lies in `A`. -/
theorem exists_rationalPoint_pow_stronglyRegular {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {j : A.toGrp ⟶ G} (hj : IsMaximalTorus j)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj A)
    (m : ℕ) (hm : 0 < m) :
    ∃ t : rationalPoints T.toGrp,
      ∀ {Z : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}
        (c : Z ⟶ ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).X),
        c * (toUnit Z ≫ (rationalPoints.map
            ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map j)
            (rationalPoints.map (CommGroupScheme.groupHom f.hom)
              (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) T.toGrp t))) ^ m) =
          (toUnit Z ≫ (rationalPoints.map
            ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map j)
            (rationalPoints.map (CommGroupScheme.groupHom f.hom)
              (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) T.toGrp t))) ^ m) *
            c →
        ∃ s : Z ⟶ ((CommGroupScheme.baseChange
            (algebraBaseMap F (AlgebraicClosure F))).obj A).X,
          s ≫ ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map j).hom.hom =
            c := by
  let K := AlgebraicClosure F
  let b := algebraBaseMap F K
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  have hjK := (maximalTorusBaseChange F K G A j hj.1 hj.2.1).mp hj
  obtain ⟨U, hU, hUne, hUreg⟩ :=
    algClosedStronglyRegularTorusPoint K _ hG.baseChange_toAlgebraicClosure _ _ hjK
  -- the open set of points whose `m`-th power has image in `U`
  let mu := (multiplication ((CommGroupScheme.baseChange b).obj T).toGrp (m : ℤ)).hom.hom.left
  let φ := (CommGroupScheme.groupHom f.hom).hom.hom.left
  let W : Set ((CommGroupScheme.baseChange b).obj T).X.left := (mu ≫ φ) ⁻¹' U
  have hW : IsOpen W := hU.preimage (mu ≫ φ).continuous
  have hWne : W.Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    have hinv : CommGroupScheme.groupHom f.inv ≫ CommGroupScheme.groupHom f.hom = 𝟙 _ := by
      change CommGroupScheme.groupHom (f.inv ≫ f.hom) = _
      rw [f.inv_hom_id]
      rfl
    obtain ⟨x, hx⟩ := surjective_multiplication T hT m hm
      ((CommGroupScheme.groupHom f.inv).hom.hom.left u)
    refine ⟨x, ?_⟩
    change (φ (mu x)) ∈ U
    have hx' : mu x = (CommGroupScheme.groupHom f.inv).hom.hom.left u := hx
    rw [hx']
    have h2 := congrArg (fun ψ => ψ.hom.hom.left u) hinv
    simp only [Grp.comp_hom_hom, Over.comp_left] at h2
    change ((CommGroupScheme.groupHom f.inv).hom.hom.left ≫ φ) u = _ at h2
    rw [Scheme.Hom.comp_apply] at h2
    rw [h2]
    exact hu
  have hdense : HasDenseRationalPoints F T.X :=
    IsTorus.hasDenseRationalPoints_of_finiteGaloisSplitting torusFiniteGaloisSplitting hT
  obtain ⟨y, hyW, hy⟩ :=
    (dense_geometricRationalPointHom (K := K) T.toGrp hdense).inter_open_nonempty W hW hWne
  simp only [Set.mem_iUnion, Set.mem_range] at hy
  obtain ⟨p, a, rfl⟩ := hy
  refine ⟨p, ?_⟩
  intro Z c hc
  let tK : rationalPoints ((CommGroupScheme.baseChange b).obj T).toGrp :=
    baseChangeSectionHom b T.toGrp p
  let v : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ ((CommGroupScheme.baseChange b).obj A).X :=
    tK ≫ (multiplication ((CommGroupScheme.baseChange b).obj T).toGrp (m : ℤ)).hom.hom ≫
      (CommGroupScheme.groupHom f.hom).hom.hom
  have hv : Set.range v.left ⊆ U := by
    have : Subsingleton (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    rintro _ ⟨a', rfl⟩
    rw [Subsingleton.elim (α := Spec (CommRingCat.of K)) a' a]
    exact hyW
  apply hUreg v hv c
  have hvj : v ≫ ((GroupScheme.baseChange b).map j).hom.hom =
      (rationalPoints.map ((GroupScheme.baseChange b).map j)
        (rationalPoints.map (CommGroupScheme.groupHom f.hom) tK)) ^ m := by
    have h1 : tK ≫ (multiplication ((CommGroupScheme.baseChange b).obj T).toGrp
        (m : ℤ)).hom.hom = tK ^ m := by
      rw [points_multiplication, zpow_natCast]
    change (tK ≫ (multiplication ((CommGroupScheme.baseChange b).obj T).toGrp
        (m : ℤ)).hom.hom ≫ (CommGroupScheme.groupHom f.hom).hom.hom) ≫ _ = _
    rw [← Category.assoc tK, h1]
    change rationalPoints.map ((GroupScheme.baseChange b).map j)
      (rationalPoints.map (CommGroupScheme.groupHom f.hom) (tK ^ m)) = _
    rw [map_pow, map_pow]
  rw [hvj]
  exact hc

end Langlands.Stabilization.Elliptic
