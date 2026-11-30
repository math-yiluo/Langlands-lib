import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Derived.SemisimpleProof
import Langlands.GroupScheme.Rational.AnisotropicGaloisParabolicIntersectionLevi
import Langlands.GroupScheme.Rational.TypeE7ParabolicDimensions
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Reductive.StandardLeviDerivedPinning

/-! # The large reductive subgroup of anisotropic type E₇ split by a cubic field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private def e6FaceEquiv : {a : Fin 7 // a ≠ 6} ≃ Fin 6 where
  toFun a := ⟨a.val.val, by
    have hlt := a.val.isLt
    have hne := a.property
    omega⟩
  invFun a := ⟨a.castSucc, fun h => (Nat.ne_of_lt a.isLt) (congrArg Fin.val h)⟩
  left_inv a := Subtype.ext (Fin.ext rfl)
  right_inv a := Fin.ext rfl

private theorem e6Face_cartan (a b : {a : Fin 7 // a ≠ 6}) :
    CartanMatrix.E 7 a.val b.val = CartanMatrix.E 6 (e6FaceEquiv a) (e6FaceEquiv b) := by
  have h : a.val = b.val ↔ e6FaceEquiv a = e6FaceEquiv b := by
    rw [e6FaceEquiv.injective.eq_iff, Subtype.ext_iff]
  simp only [CartanMatrix.E, Matrix.of_apply, h]
  rfl

/-- Over the splitting field, the standard parabolic of type E₇ with vertex six omitted has codimension
twenty-seven. Its Levi has a simply connected split derived subgroup of type E₆. -/
theorem SplitPinning.exists_typeE6_endpointParabolic
    {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : SplitPinning G)
    (e : p.base.support ≃ Fin 7) (hsc : IsSimplyConnected G)
    (hE : ∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 7 (e a) (e b)) :
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    Lie.dimension G = 133 ∧
    ∃ ν : cocharacterLattice p.torus,
      let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
      let M := Dynamic.Affine.centralizerScheme χ
      haveI := (Dynamic.Affine.isClosedSubgroup_parabolicHom χ).isAffineHom
      haveI := (Dynamic.Affine.isClosedSubgroup_centralizerHom χ).isAffineHom
      IsParabolicSubgroup (Dynamic.Affine.parabolicHom χ) ∧
      Lie.dimension (Dynamic.Affine.parabolicScheme χ) = 106 ∧
      ∃ (D : GroupScheme (Spec (CommRingCat.of K))) (i : D ⟶ M) (hi : IsDerivedSubgroup i),
        haveI := hi.1.isAffineHom
        IsSimplyConnected D ∧ Lie.dimension D = 78 ∧
        ∃ (q : SplitPinning D) (f : q.base.support ≃ Fin 6),
          ∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.E 6 (f a) (f b) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨hdim, ν, hν, hP, hPdim⟩ := typeE7ParabolicDimensions K G p hsc e hE
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  let M := Dynamic.Affine.centralizerScheme χ
  let m := Dynamic.Affine.centralizerHom χ
  let hm := Dynamic.Affine.isRepresentedBy_centralizerHom χ
  let hc := Dynamic.Affine.isClosedSubgroup_centralizerHom χ
  let : IsAffineHom M.X.hom := hc.isAffineHom
  let : LocallyOfFiniteType M.X.hom := hc.locallyOfFiniteType
  obtain ⟨D, i, _, _, hi⟩ := derivedSubgroupRepresentability K M
  have hνnonneg (a : p.base.support) : 0 ≤ p.rootDatum.root' a.val ν := by
    rw [hν]
    split <;> decide
  obtain ⟨⟨Q⟩, hscD⟩ := p.standardLeviDerivedPinning ν hνnonneg m hm i hi
  let E : Q.pinning.base.support ≃ {a : Fin 7 // a ≠ 6} :=
    Q.vertices.trans (e.subtypeEquiv (fun a => by
      rw [hν]
      by_cases ha : e a = 6 <;> simp [ha]))
  let f := E.trans e6FaceEquiv
  have hCartan (a b : Q.pinning.base.support) :
      Q.pinning.rootDatum.pairing a.val b.val = CartanMatrix.E 6 (f a) (f b) := by
    rw [Q.cartan_eq, hE]
    exact e6Face_cartan (E a) (E b)
  let : IsAffineHom D.X.hom := hi.1.isAffineHom
  let : LocallyOfFiniteType D.X.hom := hi.1.locallyOfFiniteType
  have hscD := hscD hsc
  have hdimD := (typeE6ParabolicDimensions K D Q.pinning hscD f hCartan).1
  exact ⟨hdim, ν, hP, hPdim, D, i, hi, hscD, hdimD, Q.pinning, f, hCartan⟩

section Cubic

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [FiniteDimensional k K]
  [IsGalois k K] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

local notation "B" => GroupScheme.baseChange (algebraBaseMap k K)
local notation "G_K" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

/-- In a cubic splitting of anisotropic E₇, the rational reductive intersection
subgroup has dimension at least 52. Its derived group embeds over the cubic
field into the split simply connected E₆ derived Levi. -/
theorem IsAnisotropic.exists_typeE7_cubicSplit_largeSubgroup
    (hG : IsAnisotropic G) (hsc : IsSimplyConnected G) (hK : Module.finrank k K = 3)
    (p : SplitPinning G_K) (e : p.base.support ≃ Fin 7)
    (hE : ∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 7 (e a) (e b)) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (j : H ⟶ G) (hj : IsClosedSubgroup j),
      haveI := hj.isAffineHom
      IsConnectedReductive H ∧ 52 ≤ Lie.dimension H ∧
      ∃ (H' : GroupScheme (Spec (CommRingCat.of k))) (i : H' ⟶ H) (hi : IsDerivedSubgroup i)
        (D : GroupScheme (Spec (CommRingCat.of K))) (hDaff : IsAffineHom D.X.hom)
        (l : Functor.obj B H' ⟶ D),
        haveI := hi.1.isAffineHom
        haveI := hDaff
        IsClosedSubgroup l ∧ IsSemisimple H' ∧ IsSimplyConnected D ∧ Lie.dimension D = 78 ∧
          ∃ (q : SplitPinning D) (f : q.base.support ≃ Fin 6),
            ∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.E 6 (f a) (f b) := by
  let : LocallyOfFiniteType (G_K).X.hom := inferInstanceAs
    (LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K)))
  obtain ⟨hdim, ν, hP, hPdim, D, d, hd, hscD, hdimD, q, f, hD⟩ :=
    p.exists_typeE6_endpointParabolic e (isSimplyConnectedFieldExtension k K G hsc) hE
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  let : IsAffine (G_K).X.left := isAffine_of_isAffineHom (G_K).X.hom
  let : IsAffineHom (Dynamic.Affine.centralizerScheme χ).X.hom :=
    (Dynamic.Affine.isClosedSubgroup_centralizerHom χ).isAffineHom
  have hcodim : haveI := hP.isClosedSubgroup.isAffineHom
      Lie.dimension G_K ≤ Lie.dimension (Dynamic.Affine.parabolicScheme χ) + 27 := by
    rw [hdim, hPdim]
  obtain ⟨H, j, hj, hH, hbound, l, _, hl⟩ := hG.exists_reductive_subgroup_of_parabolic_orbit
    k K G hsc.isSemisimple χ hP 27 hcodim
  let : IsAffineHom H.X.hom := hj.isAffineHom
  let : LocallyOfFiniteType H.X.hom := hj.locallyOfFiniteType
  obtain ⟨H', i, _, _, hi⟩ := derivedSubgroupRepresentability k H
  have hiK := hi.baseChange_of_eq (algebraBaseMap k K)
    (derivedSubgroup_baseChange_eq_of_field (algebraBaseMap k K) H)
  let l₀ := l ≫ Corepresented.limitGroupHom (Dynamic.Affine.cocharacter χ)
  let l' := hiK.map hd l₀
  have hl' : IsClosedSubgroup l' := IsClosedSubgroup.of_comp hd.1 (by
    rw [hiK.map_comp hd l₀]
    exact hiK.1.comp hl)
  rw [hdim, hK] at hbound
  refine ⟨H, j, hj, hH, by omega, H', i, hi, D, hd.1.isAffineHom, l', hl', ?_, hscD, hdimD, q, f, hD⟩
  exact derivedSubgroupSemisimple k H H' i hH hi

end Cubic

/-- An anisotropic group split as type E₇ by a cubic Galois extension has a
connected reductive subgroup of dimension at least 52 whose derived group
embeds into split simply connected E₆ after extension. -/
def TypeE7CubicSplitLargeSubgroupStatement : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
      [FiniteDimensional k K] [IsGalois k K], Module.finrank k K = 3 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom], IsAnisotropic G → IsSimplyConnected G →
    let B := GroupScheme.baseChange (algebraBaseMap k K)
    ∀ (p : SplitPinning (B.obj G)) (e : p.base.support ≃ Fin 7),
      (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 7 (e a) (e b)) →
      ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (j : H ⟶ G) (hj : IsClosedSubgroup j),
        haveI := hj.isAffineHom
        IsConnectedReductive H ∧ 52 ≤ Lie.dimension H ∧
        ∃ (H' : GroupScheme (Spec (CommRingCat.of k))) (i : H' ⟶ H) (hi : IsDerivedSubgroup i)
          (D : GroupScheme (Spec (CommRingCat.of K))) (hDaff : IsAffineHom D.X.hom)
          (l : B.obj H' ⟶ D),
          haveI := hi.1.isAffineHom
          haveI := hDaff
          IsClosedSubgroup l ∧ IsSemisimple H' ∧ IsSimplyConnected D ∧ Lie.dimension D = 78 ∧
            ∃ (q : SplitPinning D) (f : q.base.support ≃ Fin 6),
              ∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.E 6 (f a) (f b)

theorem typeE7CubicSplitLargeSubgroup : TypeE7CubicSplitLargeSubgroupStatement.{u} := by
  intro k K _ _ _ _ _ _ hK G _ _ hG hsc B p e hE
  exact hG.exists_typeE7_cubicSplit_largeSubgroup hsc hK p e hE

end Langlands.GroupScheme
