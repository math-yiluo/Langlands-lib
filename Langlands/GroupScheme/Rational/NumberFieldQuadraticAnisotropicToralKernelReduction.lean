import Langlands.GroupScheme.Rational.QuadraticAnisotropicTorusLattices
import Langlands.GroupScheme.Rational.NumberFieldQuadraticAnisotropicToralKernel
import Langlands.GroupScheme.Rational.QuadraticAnisotropicCorootRankOneSubgroup
import Langlands.GroupScheme.Rational.NumberFieldInnerTypeAHasseReduction
import Langlands.GroupScheme.Rational.SimplyConnectedRealPlacesInjectivity
import Langlands.GroupScheme.Rational.SimplyConnectedHasseAlmostSimple
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.GroupScheme.Torus.CharacterIsomorphism
import Langlands.Algebra.NumberFieldReducedNormLocalityProof
import Langlands.GroupScheme.InnerCocycleDescent
import Langlands.GroupScheme.LocalGroupIsoBaseChangeRecovery
import Langlands.GroupScheme.Reductive.RootDatumExistenceIndependent
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.SplitExistence.IntegralBase
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Descent.ClosedSubgroups

/-! # Reduction of the anisotropic quadratic toral kernel to rank-one subgroups

The module proves that `QuadraticAnisotropicCorootRankOneSubgroupStatement` implies
`NumberFieldQuadraticAnisotropicToralKernelStatement`, following the componentwise argument of
Platonov–Rapinchuk, proof of Proposition 6.25, for a quadratic extension. A cocycle of the torus
is decomposed along a basis of simple coroots; each component dies in a rank-one subgroup of inner
type `A_1` by the Hasse principle for reduced norms, and the components are assembled by an
induction through inner twists of the group by the partial products.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

namespace QuadraticAnisotropicToralKernel

/-! ### The identity of a split torus through a basis of simple coroots -/

section Decomposition

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- If the simple coroots of a base of a root datum on the lattices of a split torus span its
cocharacter lattice, they form a basis, and with the dual characters `χ_s` the identity of the
torus is `∑ s, χ_s ≫ α_s^∨`. -/
theorem exists_sum_character_comp_simpleCoroot (hT : IsSplitTorus T.toGrp) {J : Type*}
    (P : RootDatum J (characterLattice T) (cocharacterLattice T))
    (B : P.Base) (hspan : P.corootSpan ℤ = ⊤) :
    ∃ χ : B.support → characterLattice T, ∑ s, χ s ≫ P.coroot s = 𝟙 T := by
  have hli : LinearIndependent ℤ (fun s : B.support => P.coroot s) := B.linearIndepOn_coroot
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range fun s : B.support => P.coroot s) := by
    have h1 : (Set.range fun s : B.support => P.coroot s) = P.coroot '' (B.support : Set J) := by
      ext y
      simp
    rw [h1, B.span_coroot_support, hspan]
  let bY : Module.Basis B.support ℤ (cocharacterLattice T) := Module.Basis.mk hli hsp
  have hbY (s : B.support) : bY s = P.coroot s := Module.Basis.mk_apply hli hsp s
  have hperf := hT.isPerfPair_latticePairing
  choose χ hχ using fun s : B.support => hperf.bijective_left.surjective (bY.coord s)
  refine ⟨χ, ?_⟩
  apply hT.hom_ext_of_characters
  intro ψ
  rw [Category.id_comp, Preadditive.sum_comp]
  have hterm (s : B.support) :
      (χ s ≫ P.coroot s) ≫ ψ = latticePairing T ψ (P.coroot s) • χ s := by
    rw [Category.assoc, eq_gmEndEquiv_zsmul k (P.coroot s ≫ ψ), Preadditive.comp_zsmul,
      Category.comp_id, latticePairing_apply]
  simp_rw [hterm]
  apply hperf.bijective_left.injective
  ext y
  rw [map_sum, LinearMap.sum_apply]
  simp_rw [map_zsmul, LinearMap.smul_apply, hχ, Module.Basis.coord_apply, smul_eq_mul]
  conv_rhs => rw [← bY.sum_repr y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, smul_eq_mul, hbY, mul_comm]

end Decomposition

/-! ### Cocycles -/

section Cocycles

variable {S : Scheme.{u}} {U : Over S}

/-- A cocycle cohomologous to a trivial cocycle is trivial. -/
theorem isTrivial_of_cohomologous {G : GroupScheme S} {ξ ζ : Cocycle G U}
    (h : ξ.Cohomologous ζ) (hζ : ζ.IsTrivial) : ξ.IsTrivial := by
  obtain ⟨f, hf⟩ := h
  exact Cocycle.IsTrivial.of_twist (f := f) (Cocycle.IsTrivial.of_toFun_eq (fun a b => (hf a b).symm) hζ)

/-- Mapping a cocycle of a commutative group scheme along a sum of homomorphisms multiplies the
values. -/
theorem map_add_toFun {T T' : CommGroupScheme S} (θ : Cocycle T.toGrp U) (f g : T ⟶ T')
    {Z : Over S} (a b : Z ⟶ U) :
    (θ.map (CommGroupScheme.groupHom (f + g))).toFun a b =
      (θ.map (CommGroupScheme.groupHom f)).toFun a b *
        (θ.map (CommGroupScheme.groupHom g)).toFun a b :=
  comp_groupHom_add _ f g

end Cocycles

/-! ### Local triviality and the rank-one case -/

section RankOne

variable {F : Type u} [Field F] [NumberField F]

/-- The real-place triviality of a cocycle, as in
`NumberFieldQuadraticAnisotropicToralKernelStatement`. -/
def RealTrivial {L : Type u} [Field L] [Algebra F L] {G : GroupScheme (Spec (CommRingCat.of F))}
    (θ : Cocycle G (GaloisCocycle.cover F L)) : Prop :=
  ∀ w : InfinitePlace F, w.IsReal →
    let b := algebraBaseMap F (Global.placeCompletion F (.inl w))
    let r := (Over.mapPullbackAdj b).counit.app (GaloisCocycle.cover F L)
    (θ.baseChange b _ r).IsTrivial

/-- Real-place triviality is preserved by homomorphisms. -/
theorem RealTrivial.map {L : Type u} [Field L] [Algebra F L]
    {G H : GroupScheme (Spec (CommRingCat.of F))} {θ : Cocycle G (GaloisCocycle.cover F L)}
    (h : RealTrivial θ) (q : G ⟶ H) : RealTrivial (θ.map q) := by
  intro w hw
  let b := algebraBaseMap F (Global.placeCompletion F (.inl w))
  obtain ⟨f, hf⟩ := (h w hw).map ((GroupScheme.baseChange b).map q)
  refine ⟨f, fun a c => ?_⟩
  rw [Cocycle.baseChange_map_toFun]
  exact hf a c

/-- For a simply connected group, a cocycle on a field cover that is trivial at the real places
is trivial at every place: compare it with the unit cocycle by
`simplyConnectedRealToAllPlacesComparison`. -/
theorem locallyTrivial_of_realTrivial {L : Type u} [Field L] [Algebra F L] [FiniteDimensional F L]
    {D : GroupScheme (Spec (CommRingCat.of F))} (hD : IsSimplyConnected D)
    (ν : Cocycle D (GaloisCocycle.cover F L)) (h : RealTrivial ν) : ν.LocallyTrivial := by
  let ζ : Cocycle D (GaloisCocycle.cover F L) := Cocycle.coboundary 1
  have hζ : ζ.IsTrivial := ⟨1, fun _ _ => rfl⟩
  have hc := simplyConnectedRealToAllPlacesComparison F D hD L ν ζ
    (fun w hw => Cocycle.IsTrivial.cohomologous (h w hw) (hζ.baseChange _ _ _))
  intro v
  exact isTrivial_of_cohomologous (hc v) (hζ.baseChange _ _ _)

/-- The rank-one case: if `π_L = χ ≫ α^∨` for a coroot `α^∨` of `(G_L, T_L)`, the image in `G`
of the cocycle `θ.map π` is trivial. The rank-one subgroup through which `π ≫ i` factors has
inner type `A_1`, and its Hasse kernel vanishes by reduced-norm locality. -/
theorem rankOne_isTrivial (hrank : QuadraticAnisotropicCorootRankOneSubgroupStatement.{u})
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hG : IsSimplyConnected G) {L : Type u} [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (hL : Module.finrank F L = 2) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    (hTL : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F L)).obj T.toGrp))
    (hTa : IsAnisotropic T.toGrp) {J : Type u}
    (P : RootDatum J
      (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)))
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F L)).map i) P)
    (j : J) (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))
    (π : T ⟶ T) (hπ : (CommGroupScheme.baseChange (algebraBaseMap F L)).map π = χ ≫ P.coroot j)
    (θ : Cocycle T.toGrp (GaloisCocycle.cover F L)) (hθ : RealTrivial θ) :
    ((θ.map (CommGroupScheme.groupHom π)).map i).IsTrivial := by
  obtain ⟨D, _, _, d, t, -, htd, hDsc, hDabs, x, hx⟩ :=
    hrank F G hG L hL T i hi hTL hTa J P hP j χ π hπ
  have hν : (θ.map t).LocallyTrivial := locallyTrivial_of_realTrivial hDsc _ (hθ.map t)
  have htriv := numberFieldInnerTypeASimplyConnectedGaloisHasseKernel_of_reducedNormLocality
    Langlands.CentralSimple.numberFieldReducedNormLocality F D x 1 hDsc hDabs hx L (θ.map t) hν
  refine Cocycle.IsTrivial.of_toFun_eq (fun a b => ?_) (htriv.map d)
  have h := congrArg (fun φ => φ.hom.hom) htd
  simp only [Grp.comp_hom_hom] at h
  change (θ.toFun a b ≫ (CommGroupScheme.groupHom π).hom.hom) ≫ i.hom.hom =
    (θ.toFun a b ≫ t.hom.hom) ≫ d.hom.hom
  rw [Category.assoc, Category.assoc, ← h]

end RankOne

/-! ### The torus inside an inner twist by a toral cocycle -/

section Twist

variable {S : Scheme.{u}} {U : Over S} {G : GroupScheme S} {T : CommGroupScheme S}
  (i : T.toGrp ⟶ G) (ζ : Cocycle T.toGrp U) (D : (ζ.map i).InnerTwist)

/-- The inclusion of the torus read through the charts of an inner twist by a cocycle with
values in the torus. -/
def torusChart : LocalGroupHom T.toGrp D.obj U where
  toFun a :=
    { toFun := fun g => (D.chart.toFun a).symm (g ≫ i.hom.hom)
      map_one' := by simp
      map_mul' := fun g h => by rw [MonObj.mul_comp, map_mul] }
  naturality t a g := by
    have h := D.chart.symm.naturality t a (g ≫ i.hom.hom)
    change (D.chart.toFun (t ≫ a)).symm ((t ≫ g) ≫ i.hom.hom) =
      t ≫ (D.chart.toFun a).symm (g ≫ i.hom.hom)
    rw [Category.assoc]
    exact h

/-- The charts at two points of the cover differ by conjugation by a value of `ζ`, which
centralizes the commutative torus, so the torus charts agree. -/
theorem torusChart_isIndependent : (torusChart i ζ D).IsIndependent := by
  intro Z a b g
  apply (D.chart.toFun b).injective
  change D.chart.toFun b ((D.chart.toFun a).symm (g ≫ i.hom.hom)) =
    D.chart.toFun b ((D.chart.toFun b).symm (g ≫ i.hom.hom))
  rw [D.transition a b, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  change (ζ.toFun a b ≫ i.hom.hom)⁻¹ * (g ≫ i.hom.hom) * (ζ.toFun a b ≫ i.hom.hom) =
    g ≫ i.hom.hom
  rw [← GrpObj.inv_comp, ← MonObj.mul_comp, ← MonObj.mul_comp]
  congr 1
  rw [mul_comm (ζ.toFun a b)⁻¹ g, mul_assoc, inv_mul_cancel, mul_one]

variable [QuasiCompact U.hom] [Flat U.hom] [Surjective U.hom]

/-- The descended inclusion of the torus into the inner twist. -/
def torusInclusion : T.toGrp ⟶ D.obj :=
  (torusChart i ζ D).descend (torusChart_isIndependent i ζ D)

/-- In every chart the descended inclusion is the original inclusion. -/
theorem chart_torusInclusion {Z : Over S} (a : Z ⟶ U) (g : Z ⟶ T.X) :
    D.chart.toFun a (g ≫ (torusInclusion i ζ D).hom.hom) = g ≫ i.hom.hom := by
  rw [torusInclusion, LocalGroupHom.comp_descend]
  have h := LocalGroupHom.comp_value (torusChart i ζ D) (torusChart_isIndependent i ζ D)
    (𝟙 Z) a g
  rw [Category.id_comp, Category.id_comp] at h
  rw [h]
  exact (D.chart.toFun a).apply_symm_apply _

/-- If `ζ' = ζ₁ ζ` pointwise, the difference of `ζ'.map i` in the inner twist by `ζ.map i` is
`ζ₁` mapped through the descended inclusion. -/
theorem difference_map_toFun (ζ₁ ζ' : Cocycle T.toGrp U)
    (h : ∀ {Z : Over S} (a b : Z ⟶ U), ζ'.toFun a b = ζ₁.toFun a b * ζ.toFun a b)
    {Z : Over S} (a b : Z ⟶ U) :
    (D.difference (ζ'.map i)).toFun a b = (ζ₁.map (torusInclusion i ζ D)).toFun a b := by
  apply (D.chart.toFun a).injective
  rw [D.chart_difference]
  change (ζ'.toFun a b ≫ i.hom.hom) * (ζ.toFun a b ≫ i.hom.hom)⁻¹ =
    D.chart.toFun a (ζ₁.toFun a b ≫ (torusInclusion i ζ D).hom.hom)
  rw [chart_torusInclusion, h, MonObj.mul_comp, mul_inv_cancel_right]

/-- Over the cover, the descended inclusion followed by the recovered isomorphism of the inner
twist with `G` is the original inclusion. -/
theorem torusInclusion_baseChange :
    (GroupScheme.baseChange U.hom).map (torusInclusion i ζ D) ≫ D.chart.toBaseChangeIso.hom =
      (GroupScheme.baseChange U.hom).map i := by
  apply hom_ext_points
  intro Z x
  apply (baseChangePointsEquiv U.hom G Z).injective
  rw [Grp.comp_hom_hom, ← Category.assoc,
    LocalGroupIso.toBaseChangeIso_hom_points, baseChangePointsEquiv_comp, chart_torusInclusion,
    ← baseChangePointsEquiv_comp]

end Twist

/-! ### Componentwise induction -/

section Induction

variable {F : Type u} [Field F] [NumberField F] {L : Type u} [Field L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

/-- The base change of an affine group scheme along a field extension is affine. -/
local instance baseChangeAffine {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

omit [NumberField F] [FiniteDimensional F L] [IsGalois F L] in
/-- Scalar extension to a field is faithful on homomorphisms of group schemes. -/
theorem baseChange_map_injective {G H : GroupScheme (Spec (CommRingCat.of F))} {f g : G ⟶ H}
    (h : (GroupScheme.baseChange (algebraBaseMap F L)).map f =
      (GroupScheme.baseChange (algebraBaseMap F L)).map g) : f = g := by
  let b := algebraBaseMap F L
  let : Surjective b := (fieldExtension_fpqc F L).1
  let : Flat b := (fieldExtension_fpqc F L).2.1
  let : QuasiCompact b := (fieldExtension_fpqc F L).2.2
  apply Grp.hom_ext
  apply (Over.pullback b).map_injective
  change ((GroupScheme.baseChange b).map f).hom.hom = ((GroupScheme.baseChange b).map g).hom.hom
  rw [h]

/-- The componentwise induction: for endomorphisms `π_k` of `T` whose base changes factor
through coroots of a fixed root datum `P`, and every simply connected `G` containing `T` as a
maximal torus with root datum `P` over `L`, the image in `G` of `θ.map (∑_{k ∈ s} π_k)` is
trivial. In the inductive step the class of `θ.map (π_a + ∑_s π_k)` is compared with the trivial
class of `θ.map (∑_s π_k)` in the inner twist of `G` by the latter, which contains the same
torus, and the rank-one case applies there. -/
theorem sum_isTrivial (hrank : QuadraticAnisotropicCorootRankOneSubgroupStatement.{u})
    (hL : Module.finrank F L = 2) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hTL : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F L)).obj T.toGrp))
    (hTa : IsAnisotropic T.toGrp) {J : Type u}
    (P : RootDatum J
      (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)))
    {K : Type u} (π : K → (T ⟶ T))
    (hπ : ∀ k, ∃ (j : J)
      (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)),
        (CommGroupScheme.baseChange (algebraBaseMap F L)).map (π k) = χ ≫ P.coroot j)
    (θ : Cocycle T.toGrp (GaloisCocycle.cover F L)) (hθ : RealTrivial θ) (s : Finset K) :
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom], IsSimplyConnected G →
      ∀ i : T.toGrp ⟶ G, IsMaximalTorus i →
        IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap F L)).map i) P →
        ((θ.map (CommGroupScheme.groupHom (∑ k ∈ s, π k))).map i).IsTrivial := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro G _ _ _ i _ _
    refine Cocycle.IsTrivial.of_toFun_eq (ξ := Cocycle.coboundary 1) (fun a b => ?_) ⟨1, fun _ _ => rfl⟩
    change (θ.toFun a b ≫ (CommGroupScheme.groupHom (∑ k ∈ (∅ : Finset K), π k)).hom.hom) ≫
      i.hom.hom = (a ≫ 1) * (b ≫ 1)⁻¹
    rw [Finset.sum_empty, comp_groupHom_zero]
    simp
  | insert a s ha ih =>
    intro G _ _ hG i hi hP
    let U := GaloisCocycle.cover F L
    let b := algebraBaseMap F L
    let ζ : Cocycle T.toGrp U := θ.map (CommGroupScheme.groupHom (∑ k ∈ s, π k))
    let ζ₁ : Cocycle T.toGrp U := θ.map (CommGroupScheme.groupHom (π a))
    let ζ' : Cocycle T.toGrp U := θ.map (CommGroupScheme.groupHom (∑ k ∈ insert a s, π k))
    have hc : (ζ.map i).IsTrivial := ih G hG i hi hP
    obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F L
    let : Surjective U.hom := hs
    let : Flat U.hom := hf
    let : QuasiCompact U.hom := hq
    let : IsAffine U.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of L)))
    have hGU : IsAffine ((GroupScheme.baseChange U.hom).obj G).X.left :=
      isAffine_of_isAffineHom ((GroupScheme.baseChange b).obj G).X.hom
    let D := (ζ.map i).innerTwist hGU hf hs
    let e : (GroupScheme.baseChange b).obj D.obj ≅ (GroupScheme.baseChange b).obj G :=
      D.chart.toBaseChangeIso
    have hGL : IsSimplyConnected ((GroupScheme.baseChange b).obj G) :=
      (isSimplyConnected_fieldExtension_iff (K := L) G).mpr hG
    have hD : IsSimplyConnected D.obj :=
      (isSimplyConnected_fieldExtension_iff (K := L) D.obj).mp
        ((isSimplyConnected_iff_of_iso e).mpr hGL)
    let : IsAffineHom D.obj.X.hom := hD.isSemisimple.isConnectedReductive.isAffineHom
    let : Smooth D.obj.X.hom := hD.isSemisimple.isConnectedReductive.smooth
    let : Smooth G.X.hom := hG.isSemisimple.isConnectedReductive.smooth
    let i' := torusInclusion i ζ D
    have hi'e : (GroupScheme.baseChange b).map i' =
        (GroupScheme.baseChange b).map i ≫ e.inv := by
      rw [Iso.eq_comp_inv]
      exact torusInclusion_baseChange i ζ D
    have hiL : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj T)
        ((GroupScheme.baseChange b).map i) :=
      (maximalTorusBaseChange F L G T i hi.1 hi.2.1).mp hi
    have hi'L : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj T)
        ((GroupScheme.baseChange b).map i') := by
      rw [hi'e]
      exact hiL.comp_iso e.symm
    have hT : IsTorus T.toGrp := hi.1
    let : IsAffine T.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
    let : IsAffine D.obj.X.left := isAffine_of_isAffineHom D.obj.X.hom
    have hcl : IsClosedSubgroup i' := IsClosedSubgroup.of_baseChange_of_isAffine b hi'L.2.1
    have hi' : IsMaximalTorus i' := IsMaximalTorus.of_baseChange hcl hi'L
    have hP' : IsRootDatumOf (T := (CommGroupScheme.baseChange b).obj T)
        ((GroupScheme.baseChange b).map i') P := by
      rw [hi'e]
      exact hP.comp_iso e.symm
    obtain ⟨j, χ, hχ⟩ := hπ a
    have h1 := rankOne_isTrivial hrank D.obj hD hL i' hi' hTL hTa P hP' j χ (π a) hχ θ hθ
    have hdiff : (D.difference (ζ'.map i)).IsTrivial := by
      refine Cocycle.IsTrivial.of_toFun_eq (fun x y => ?_) h1
      refine difference_map_toFun i ζ D ζ₁ ζ' (fun x y => ?_) x y
      change θ.toFun x y ≫ (CommGroupScheme.groupHom (∑ k ∈ insert a s, π k)).hom.hom = _
      rw [Finset.sum_insert ha]
      exact map_add_toFun θ (π a) (∑ k ∈ s, π k) x y
    exact isTrivial_of_cohomologous
      ((D.cohomologous_iff_difference_isTrivial (ζ'.map i)).mpr hdiff).symm hc

end Induction

/-! ### The reduction -/

/-- `NumberFieldQuadraticAnisotropicToralKernelStatement` follows from
`QuadraticAnisotropicCorootRankOneSubgroupStatement`. The simple coroots of a base of the root
datum of `(G_L, T_L)` form a basis of `X_*(T_L)` because `G` is simply connected; with the dual
characters `χ_s`, the identity of `T_L` is `∑ χ_s ≫ α_s^∨`, and each summand descends to an
endomorphism `π_s` of `T` because the nontrivial automorphism of `L/F` acts as `-1` on both
lattices. Then `θ = θ.map (∑ π_s)` and `sum_isTrivial` applies. -/
theorem numberFieldQuadraticAnisotropicToralKernel_of_rankOneSubgroup
    (hrank : QuadraticAnisotropicCorootRankOneSubgroupStatement.{u}) :
    NumberFieldQuadraticAnisotropicToralKernelStatement.{u} := by
  intro F _ _ G _ _ hG L _ _ _ _ hL T i hi hTL hTa θ hθ
  let b := algebraBaseMap F L
  have hGL : IsSimplyConnected ((GroupScheme.baseChange b).obj G) :=
    (isSimplyConnected_fieldExtension_iff (K := L) G).mpr hG
  let : Smooth G.X.hom := hG.isSemisimple.isConnectedReductive.smooth
  have hiL : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i) :=
    (maximalTorusBaseChange F L G T i hi.1 hi.2.1).mp hi
  have hTL' : IsSplitTorus ((CommGroupScheme.baseChange b).obj T).toGrp := hTL
  obtain ⟨J, _, P, hP, _⟩ := rootDatumExistenceIndependent L ((GroupScheme.baseChange b).obj G)
    hGL.isSemisimple.isConnectedReductive ((CommGroupScheme.baseChange b).obj T) hTL'
    ((GroupScheme.baseChange b).map i) hiL
  have hspan : P.corootSpan ℤ = ⊤ :=
    splitSimplyConnectedCorootSpan L ((GroupScheme.baseChange b).obj G) hGL
      ((CommGroupScheme.baseChange b).obj T) hTL' ((GroupScheme.baseChange b).map i) hiL J P hP
      inferInstance
  obtain ⟨B⟩ := SplitExistence.nonempty_base_int P
  obtain ⟨χ, hχ⟩ := exists_sum_character_comp_simpleCoroot hTL' P B hspan
  choose π hπ using fun s : B.support =>
    exists_descent_character_comp_cocharacter T hL hi.1 hTa hTL (χ s) (P.coroot s)
  have hsum : ∑ s, π s = 𝟙 T := by
    have h : (CommGroupScheme.baseChange b).map (∑ s, π s) =
        (CommGroupScheme.baseChange b).map (𝟙 T) := by
      rw [Functor.map_sum, CategoryTheory.Functor.map_id]
      exact (Finset.sum_congr rfl fun s _ => hπ s).trans hχ
    have h' := baseChange_map_injective (L := L) (congrArg Additive.toMul h)
    exact congrArg Additive.ofMul h'
  have key := sum_isTrivial hrank hL hTL hTa P π (fun s => ⟨s, χ s, hπ s⟩) θ hθ Finset.univ
    G hG i hi hP
  rw [hsum] at key
  refine Cocycle.IsTrivial.of_toFun_eq (fun a c => ?_) key
  rfl

end QuadraticAnisotropicToralKernel

end Langlands.GroupScheme
