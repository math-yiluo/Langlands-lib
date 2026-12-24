import Langlands.GroupScheme.Rational.TorusDerivedCentralRank
import Langlands.AbelianScheme.AlgClosedIsogenyPoints
import Langlands.GroupScheme.Rational.NormalSubgroupIntersectionProof
import Langlands.GroupScheme.Derived.MaximalTorusIntersectionReduction
import Langlands.GroupScheme.Derived.ConnectedSmoothness
import Langlands.GroupScheme.Derived.ConnectednessProof
import Langlands.GroupScheme.AffinePoints
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.RelativeRoots

/-! # The derived group and the maximal central torus of a connected reductive group

Over a field, a connected reductive group `G` with derived subgroup `d : D ⟶ G` and maximal
central torus `z : Z ⟶ G` is the image of the central isogeny `Z × D ⟶ G`. On points with
values in an algebraically closed field this gives a decomposition `g = z(ζ) d(e)`, in which
`ζ` is determined up to an element of `Z ∩ D` of order dividing a fixed `m > 0`. The derived
group of a quasi-split group is quasi-split, and a maximal torus of `G` meets `D` in a maximal
torus of `D`. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TwistedTorusDerived

/-- Let `d : D ⟶ G` be the derived subgroup of a connected reductive group over `F` and `K` an
algebraically closed field over `F`. There are a closed central subgroup `z : Z ⟶ G` (the
maximal central torus) and an integer `m > 0` such that every point of `G` with values in `K`
is `z(ζ) d(e)`, and `ζ ^ m = 1` whenever `z(ζ)` lies in the image of `d`. -/
theorem exists_centralTorus_decomposition {F : Type} [Field F] (K : Type) [Field K]
    [IsAlgClosed K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {D : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} (hd : IsDerivedSubgroup d) :
    ∃ (Z : GroupScheme (Spec (CommRingCat.of F))) (z : Z ⟶ G) (m : ℕ), 0 < m ∧
      IsCentral z ∧ IsClosedSubgroup z ∧
      (∀ g : G.affinePoints (CommAlgCat.of F K), ∃ (ζ : Z.affinePoints (CommAlgCat.of F K))
        (e : D.affinePoints (CommAlgCat.of F K)),
          g = Z.affinePointsTarget z _ ζ * D.affinePointsTarget d _ e) ∧
      ∀ (ζ : Z.affinePoints (CommAlgCat.of F K)) (e : D.affinePoints (CommAlgCat.of F K)),
        Z.affinePointsTarget z _ ζ = D.affinePointsTarget d _ e → ζ ^ m = 1 := by
  obtain ⟨Z, z, hz, hiso⟩ := hd.exists_maximalCentralRelativeTorus_product hG
  let s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F) :=
    Spec.map (CommRingCat.ofHom (algebraMap F K))
  let φ := prodHom z d (hz.2.1.commute_values d)
  have hsurj := hiso.isIsogeny.pointsHom_surjective s
  have hfin : Finite (pointsHom φ (Over.mk s)).ker := hiso.isIsogeny.finite_ker_pointsHom s
  refine ⟨Z, z, Nat.card (pointsHom φ (Over.mk s)).ker, Nat.card_pos, hz.2.1, hz.1, ?_, ?_⟩
  · intro g
    obtain ⟨p, hp⟩ := hsurj g
    refine ⟨(productPointsEquiv Z D (Over.mk s) p).1, (productPointsEquiv Z D (Over.mk s) p).2, ?_⟩
    rw [affinePointsTarget_apply, affinePointsTarget_apply, ← hp]
    exact comp_prodHom z d (hz.2.1.commute_values d) (Over.mk s) p
  · intro ζ e he
    rw [affinePointsTarget_apply, affinePointsTarget_apply] at he
    let p := (productPointsEquiv Z D (Over.mk s)).symm (ζ, e⁻¹)
    have hp : p ∈ (pointsHom φ (Over.mk s)).ker := by
      rw [MonoidHom.mem_ker]
      change p ≫ φ.hom.hom = 1
      rw [comp_prodHom]
      simp only [p, MulEquiv.apply_symm_apply]
      rw [he]
      change pointsHom d (Over.mk s) e * pointsHom d (Over.mk s) e⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]
    have h1 : (⟨p, hp⟩ : (pointsHom φ (Over.mk s)).ker) ^
        Nat.card (pointsHom φ (Over.mk s)).ker = 1 := pow_card_eq_one'
    have h2 : p ^ Nat.card (pointsHom φ (Over.mk s)).ker = 1 := congrArg Subtype.val h1
    have h3 := congrArg (fun q => (productPointsEquiv Z D (Over.mk s) q).1) h2
    simp only [map_pow, map_one, p, MulEquiv.apply_symm_apply, Prod.pow_fst, Prod.fst_one] at h3
    exact h3

/-- The derived subgroup of a quasi-split group is quasi-split: it is connected reductive,
and a field-defined geometric Borel subgroup of `G` meets it in one of `D`. -/
theorem isQuasiSplit_derived {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsQuasiSplit G)
    {D : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} (hd : IsDerivedSubgroup d) :
    IsQuasiSplit D := by
  have hGr := hG.isConnectedReductive
  let : Smooth G.X.hom := hGr.smooth
  let : IsAffineHom G.X.hom := hGr.isAffineHom
  let : ConnectedSpace G.X.left := hGr.connectedSpace
  have hDs : Smooth D.X.hom := hd.smooth_of_connected inferInstance inferInstance inferInstance
  have hDc : ConnectedSpace D.X.left := derivedSubgroupConnectedness F G D d hd inferInstance
  obtain ⟨B, i, hi⟩ := hG.exists_isGeometricBorelSubgroup
  obtain ⟨C, c, hc, -⟩ := ((normalSubgroupIntersection F G inferInstance inferInstance
    inferInstance).2 D d hd.1 hDs hDc hd.isNormal).2 B i hi
  exact ⟨hd.isConnectedReductive hGr, C, c, hc⟩

/-- A maximal torus `j` of a connected reductive group meets its derived subgroup `d` in a
maximal torus `c` of the derived subgroup: `c ≫ d` represents `range d ⊓ range j`. -/
theorem exists_derived_maximalTorus {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {D : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} (hd : IsDerivedSubgroup d)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {j : A.toGrp ⟶ G} (hj : IsMaximalTorus j) :
    ∃ (C : CommGroupScheme (Spec (CommRingCat.of F))) (c : C.toGrp ⟶ D),
      IsMaximalTorus c ∧
        SubgroupFunctor.range (c ≫ d) =
          SubgroupFunctor.range d ⊓ SubgroupFunctor.range j := by
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : ConnectedSpace G.X.left := hG.connectedSpace
  have hDs : Smooth D.X.hom := hd.smooth_of_connected inferInstance inferInstance inferInstance
  have hDc : ConnectedSpace D.X.left := derivedSubgroupConnectedness F G D d hd inferInstance
  exact (normalSubgroupIntersection F G inferInstance inferInstance inferInstance).1 A j hj D d
    hd.1 hDs hDc (fun T g x _ hx => hd.isNormal T g x (Subgroup.mem_top g) hx)

/-- If `c ≫ d` represents `range d ⊓ range j` and `d` is a closed subgroup, a point of the
base change of `D` whose image in the base change of `G` factors through the base change of
`j` factors through the base change of `c`. -/
theorem exists_factor_baseChange_of_range_eq_inf {S S' : Scheme} (b : S' ⟶ S)
    {G D C A : GroupScheme S} {d : D ⟶ G} {j : A ⟶ G} {c : C ⟶ D} (hd : IsClosedSubgroup d)
    (hc : SubgroupFunctor.range (c ≫ d) =
      SubgroupFunctor.range d ⊓ SubgroupFunctor.range j)
    {Z : Over S'} (x : Z ⟶ ((GroupScheme.baseChange b).obj D).X)
    (s : Z ⟶ ((GroupScheme.baseChange b).obj A).X)
    (hs : s ≫ ((GroupScheme.baseChange b).map j).hom.hom =
      x ≫ ((GroupScheme.baseChange b).map d).hom.hom) :
    ∃ s' : Z ⟶ ((GroupScheme.baseChange b).obj C).X,
      s' ≫ ((GroupScheme.baseChange b).map c).hom.hom = x := by
  have hcK : SubgroupFunctor.range ((GroupScheme.baseChange b).map (c ≫ d)) =
      SubgroupFunctor.range ((GroupScheme.baseChange b).map d) ⊓
        SubgroupFunctor.range ((GroupScheme.baseChange b).map j) := by
    rw [SubgroupFunctor.range_baseChangeHom, hc, SubgroupFunctor.inf_baseChange,
      SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.range_baseChangeHom]
  have hmem : x ≫ ((GroupScheme.baseChange b).map d).hom.hom ∈
      (SubgroupFunctor.range ((GroupScheme.baseChange b).map (c ≫ d))).carrier Z := by
    rw [hcK]
    exact ⟨SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩, SubgroupFunctor.mem_range.mpr ⟨s, hs⟩⟩
  obtain ⟨s', hs'⟩ := SubgroupFunctor.mem_range.mp hmem
  refine ⟨s', ?_⟩
  have : Mono ((GroupScheme.baseChange b).map d).hom.hom.left := (hd.baseChange b).mono
  have : Mono ((GroupScheme.baseChange b).map d).hom.hom := Over.mono_of_mono_left _
  rw [Functor.map_comp, Grp.comp_hom_hom, ← Category.assoc] at hs'
  exact (cancel_mono _).1 hs'

end TwistedTorusDerived

end Langlands.Stabilization.Elliptic
