import Langlands.GroupScheme.Lie.SignedDynamicDimension
import Langlands.GroupScheme.Lie.SubgroupCellDimension
import Langlands.GroupScheme.Dynamic.SplitContractingSubgroup
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Dynamic.SmoothProof
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Rational.SplitSeriesPointCount
import Langlands.GroupScheme.Rational.PointDecomposition
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.Rational.SubgroupIntersectionBaseChangeProperties
import Langlands.GroupScheme.Lie.SplitTorusCoordinates
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Torus.LatticeGalois
import Langlands.GroupScheme.Rational.ActionWeightComparisonProof

/-! # Point counts of dynamic subgroups over finite fields

For a smooth affine group `G` over a finite field `k` with `q` elements and a cocharacter `χ` of
`G`:

* the rational points of the contracting subgroup `U(χ)` number `q ^ d`, where `d` is the
  dimension of the tangent space of `U(χ)`;
* the rational points of the parabolic `P(χ)` number `#U(χ)(k) · #Z(χ)(k)`;
* if `χ` factors through a closed split torus `S` of a connected `G`, and `Z(χ)(k)` and `S(k)`
  have different numbers of points, then the tangent space of `Z(χ)` has dimension larger than
  that of `S`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Dynamic

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- Over a finite field with `q` elements, the contracting subgroup `U(χ)` of a smooth affine
group has `q ^ d` rational points, with `d` the dimension of its tangent space. -/
theorem card_unipotent_eq_pow_finrank [Finite k]
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) :
    Nat.card (RationalPoint.unipotent χ) =
      Nat.card k ^ Module.finrank k (RelativeRoot.tangentSubmodule (unipotent χ)) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hj := Affine.isRepresentedBy_unipotentHom χ
  have hc := Affine.isClosedSubgroup_unipotentHom χ
  have : IsAffineHom (Affine.unipotentScheme χ).X.hom := hc.isAffineHom
  have : Smooth (Affine.unipotentScheme χ).X.hom := (dynamicSmooth k G χ _ _).2.2 hj
  obtain ⟨n, hn⟩ := isSplitUnipotent_of_isRepresentedBy_unipotent χ hj hc
  rw [RelativeRoot.finrank_tangentSubmodule_eq_of_isRepresentedBy _ _ hj]
  change _ = Nat.card k ^ Lie.dimension _
  rw [RelativeRoot.HasSplitSeries.lieDimension_eq n _ hn,
    ← RelativeRoot.HasSplitSeries.card_rationalPoints n _ hn]
  exact (Nat.card_congr (hj.pointsEquiv _).toEquiv).symm

omit [Smooth G.X.hom] in
/-- The rational points of `P(χ)` number `#U(χ)(k) · #Z(χ)(k)`. -/
theorem card_parabolic_eq (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) :
    Nat.card (RationalPoint.parabolic χ) =
      Nat.card (RationalPoint.unipotent χ) * Nat.card (RationalPoint.levi χ) := by
  rw [← Nat.card_prod]
  refine (Nat.card_congr (RationalPoint.semidirectEquiv χ).toEquiv).symm.trans ?_
  exact Nat.card_congr
    { toFun := fun x => (x.left, x.right)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable [ConnectedSpace G.X.left]

/-- Let `S` be a closed split torus of a smooth connected affine group `G` and `ν` a cocharacter
of `S`. If `Z(ν)` and `S` have different numbers of rational points, then the tangent space of
`Z(ν)` has dimension larger than the Lie dimension of `S`. -/
theorem lieDimension_lt_finrank_centralizer
    {S : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom S.toGrp.X.hom]
    [Smooth S.toGrp.X.hom]
    (j : S.toGrp ⟶ G) (hj : IsClosedSubgroup j) (ν : cocharacterLattice S)
    (hcard : Nat.card (rationalPoints S.toGrp) ≠
      Nat.card (RationalPoint.levi (CommGroupScheme.groupHom ν ≫ j))) :
    Lie.dimension S.toGrp <
      Module.finrank k (RelativeRoot.tangentSubmodule
        (centralizer (CommGroupScheme.groupHom ν ≫ j))) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  set χ := CommGroupScheme.groupHom ν ≫ j
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have hS : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨inferInstance, rfl⟩
  have hZ := Affine.isRepresentedBy_centralizerHom χ
  have hZc := Affine.isClosedSubgroup_centralizerHom χ
  have : IsAffineHom (Affine.centralizerScheme χ).X.hom := hZc.isAffineHom
  have : Smooth (Affine.centralizerScheme χ).X.hom := (dynamicSmooth k G χ _ _).2.1 hZ
  have : ConnectedSpace (Affine.centralizerScheme χ).X.left :=
    DynamicConnected.connectedSpace_of_isRepresentedBy_centralizer G χ hZ
  have hle : SubgroupFunctor.range j ≤ (centralizer χ).comap (𝟙 G) := by
    intro T x hx
    have := range_le_centralizer_groupHom_comp j ν T hx
    exact this
  have hmono := RelativeRoot.finrank_tangentSubmodule_le_of_le_comap (𝟙 G) hle
  rw [RelativeRoot.finrank_tangentSubmodule_eq_of_isRepresentedBy _ _ hS] at hmono
  refine lt_of_le_of_ne hmono fun heq => hcard ?_
  have hiso := SubgroupFunctor.IsRepresentedBy.isIso_mapHom_of_finrank_eq hS hZ (𝟙 G) hle hj hZc
    (by change IsClosedImmersion (𝟙 G.X.left); infer_instance)
    (by rw [RelativeRoot.finrank_tangentSubmodule_eq_of_isRepresentedBy _ _ hS]; exact heq)
  rw [Nat.card_congr (rationalPoints.mapEquiv (asIso
    (SubgroupFunctor.IsRepresentedBy.mapHom hS hZ (𝟙 G) hle))).toEquiv]
  exact Nat.card_congr (hZ.pointsEquiv _).toEquiv

end Langlands.GroupScheme.Dynamic

namespace Langlands.GroupScheme

/-- Over a finite field with `q` elements, a split torus `S` has `(q - 1) ^ dim S` rational
points. -/
theorem IsSplitTorus.card_rationalPoints {k : Type u} [Field k]
    {S : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom S.X.hom] (hS : IsSplitTorus S) :
    Nat.card (rationalPoints S) = (Nat.card k - 1) ^ Lie.dimension S := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := hS
  have : IsAffineHom (splitTorus (Spec (CommRingCat.of k)) J).X.hom :=
    isAffineHom_splitTorus_spec _ J
  rw [Lie.dimension_eq_of_iso e, Lie.dimension, splitTorus.finrank_lieKernel,
    Nat.card_congr ((rationalPoints.mapEquiv e).trans ((splitTorus.pointsEquiv J _).trans
      (MulEquiv.piCongrRight fun _ => Units.mapEquiv
        (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv))).toEquiv,
    Nat.card_fun, Nat.card_units]

/-- The rank of the character lattice of a split torus is its Lie dimension. -/
theorem IsSplitTorus.finrank_characterLattice_eq_lieDimension {k : Type u} [Field k]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.toGrp.X.hom]
    (hT : IsSplitTorus T.toGrp) :
    Module.finrank ℤ (characterLattice T) = Lie.dimension T.toGrp := by
  change Module.finrank ℤ (characterLattice T) = Module.finrank k (Additive (lieKernel T.toGrp k))
  rw [hT.finrank_lieKernel_eq_cocharacter]
  obtain ⟨I, _, ⟨e⟩⟩ := hT
  let eT : T ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    CommGroupScheme.isoOfGroupIso e
  let eχ : characterLattice T ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr eT).trans (splitTorus.characterLatticeEquiv k I)).toIntLinearEquiv
  let eν : cocharacterLattice T ≃ₗ[ℤ] (I → ℤ) :=
    ((cocharacterLattice.congr eT).trans (splitTorus.cocharacterLatticeEquiv k I)).toIntLinearEquiv
  exact eχ.finrank_eq.trans eν.finrank_eq.symm

/-- Let `S` be a split torus with a homomorphism `i` to a smooth affine group `G`, and `ν` a
cocharacter of `S`. A root `α` of `S` on the Lie algebra of `G` with `⟨α, ν⟩ > 0` makes the
tangent space of the contracting subgroup `U(ν)` nonzero. -/
theorem Dynamic.finrank_unipotent_pos_of_mem_roots {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (hS : IsSplitTorus S.toGrp)
    (i : S.toGrp ⟶ G) {α : characterLattice S} (hα : α ∈ roots i) (ν : cocharacterLattice S)
    (hpos : 0 < latticePairing S α ν) :
    0 < Module.finrank k (RelativeRoot.tangentSubmodule
      (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ i))) := by
  rw [RelativeRoot.tangentSubmodule_unipotent_eq_semigroupWeightSpan hS i ν]
  have hle : weightSpace i α ≤ RelativeRoot.semigroupWeightSpan
      (AutomorphicAction.conjugation i) (RelativeRoot.positiveSemigroup ν) := by
    rw [← RelativeRoot.actionWeightSpace_conjugation]
    exact le_iSup (fun χ : RelativeRoot.positiveSemigroup ν =>
      RelativeRoot.actionWeightSpace (AutomorphicAction.conjugation i) χ.val)
      ⟨α, show α ∈ RelativeRoot.positiveSemigroup ν from hpos⟩
  refine Nat.pos_of_ne_zero fun h0 => hα.2 ?_
  rw [Submodule.finrank_eq_zero] at h0
  exact le_bot_iff.mp (h0 ▸ hle)

end Langlands.GroupScheme
