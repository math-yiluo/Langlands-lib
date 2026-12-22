import Langlands.Stabilization.Conventions.ArchOrbital
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.StableCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex
import Langlands.GroupScheme.Reductive.InnerFormStarForward
import Langlands.GroupScheme.Reductive.AffineRootLieDerivative
import Langlands.Weil.Representation.Semisimplification

/-! # Archimedean orbital normalization and the moving torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ENNReal

namespace Langlands.Stabilization.Conventions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Transfer.Archimedean
open Analysis HarmonicAnalysis QuotientIntegration Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace ArchOrbital

section Trailing

variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- When the determinant on the quotient by the fixed space is nonzero, it is the
trailing coefficient of the characteristic polynomial of `S - 1`. -/
theorem trailing_moving (S : Module.End F V) (hs : movingDet S ≠ 0) :
    (S - 1).charpoly.trailingCoeff = movingDet S := by
  let b := S - 1
  let d := LinearMap.id - S
  let K := LinearMap.ker d
  have hb : -b = d := neg_sub _ _
  have hk : ∀ x ∈ K, b x = 0 := by
    intro x hx
    have hx' : d x = 0 := LinearMap.mem_ker.mp hx
    rwa [← hb, LinearMap.neg_apply, neg_eq_zero] at hx'
  have h : K ≤ K.comap b := by
    intro x hx
    change b x ∈ K
    rw [hk x hx]
    exact K.zero_mem
  have hd : K ≤ K.comap d := by
    intro x hx
    change d x ∈ K
    rw [LinearMap.mem_ker.mp hx]
    exact K.zero_mem
  have hzero : b.restrict (p := K) (q := K) h = 0 :=
    LinearMap.ext fun x => Subtype.ext (hk x x.property)
  have hneg : -(K.mapQ K b h) = K.mapQ K d hd := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    change -(K.mkQ (b x)) = K.mkQ (d x)
    rw [← map_neg, ← LinearMap.neg_apply, hb]
  have hc : (K.mapQ K b h).charpoly.coeff 0 = movingDet S := by
    rw [Polynomial.coeff_zero_eq_eval_zero, LinearMap.eval_charpoly, map_zero, zero_sub, hneg]
    rfl
  change b.charpoly.trailingCoeff = _
  rw [FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ K b h,
    hzero, LinearMap.charpoly_zero, mul_comm, Polynomial.trailingCoeff,
    Polynomial.natTrailingDegree_mul_X_pow (LinearMap.charpoly_monic _).ne_zero,
    Polynomial.natTrailingDegree_eq_zero.mpr (.inr (hc ▸ hs)), Polynomial.coeff_mul_X_pow]
  exact hc

end Trailing

/-- At a twisted semisimple point of a twist of finite geometric outer order, the
trailing coefficient is the nonzero moving determinant. -/
theorem discriminant {F : Type u} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {θ : G ≅ G} (hθ : FiniteGeometricOuterOrder θ) {s : rationalPoints G}
    (hs : TwistedSemisimple θ s) :
    chartDiscriminant θ s = movingDet (adjointDifferential θ s) ∧
      movingDet (adjointDifferential θ s) ≠ 0 := by
  have hd := hs.movingDet_ne_zero hG hθ
  exact ⟨trailing_moving _ hd, hd⟩

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- On the character lattice the action is both based and Weyl. -/
theorem pinned_torus (P : SplitPinning G) (a : P.Iso P) (ha : IsFppfLocallyInner a.groupIso) :
    a.torusIso = Iso.refl _ := by
  have hi : P.inclusion ≫ a.groupIso.inv =
      CommGroupScheme.groupHom a.torusIso.inv ≫ P.inclusion := by
    rw [Iso.comp_inv_eq, Category.assoc, a.square, ← Category.assoc]
    change _ = CommGroupScheme.groupHom (a.torusIso.inv ≫ a.torusIso.hom) ≫ _
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  let w : P.rootDatum.Aut := rootDatumEquivOfTorusCompatibleIso
    P.isConnectedReductive P.isConnectedReductive P.isSplitTorus P.isSplitTorus
    P.isMaximalTorus P.isMaximalTorus a.groupIso.symm a.torusIso.symm hi P.isRootDatum P.isRootDatum
  have hw (χ : characterLattice P.torus) : w.weightMap χ = a.torusIso.inv ≫ χ :=
    rootDatumEquivOfTorusCompatibleIso_weightMap P.isConnectedReductive P.isConnectedReductive
      P.isSplitTorus P.isSplitTorus P.isMaximalTorus P.isMaximalTorus a.groupIso.symm
      a.torusIso.symm hi P.isRootDatum P.isRootDatum χ
  have hweyl := P.mem_weylGroup_of_locallyInner _ _ a.square w hw ha
  have hb : w ∈ P.basedRootDatumAut := by
    intro i
    have h : w.indexEquiv i = a.indexEquiv i := by
      apply P.rootDatum.root.injective
      rw [← w.root_weightMap_apply P.rootDatum P.rootDatum, hw]
      exact a.root_eq i
    rw [h]
    exact a.simple_iff i
  have h := P.eq_one_of_weyl_of_based w hweyl hb
  apply P.isSplitTorus.iso_ext_of_character_congr
  ext χ
  have he := hw χ
  rw [h] at he
  exact he.symm.trans (Category.id_comp χ).symm

theorem moving_id {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : movingDet (LinearMap.id : V →ₗ[K] V) = 1 := by
  have h : LinearMap.ker ((LinearMap.id : V →ₗ[K] V) - LinearMap.id) = ⊤ := by
    rw [sub_self, LinearMap.ker_zero]
  have := Submodule.Quotient.subsingleton_iff.mpr h
  unfold movingDet
  apply LinearMap.det_eq_one_of_subsingleton

theorem inner_det {α : G ≅ G} {θ : H ≅ H} (N : NormData α θ)
    (hα : GeometricallyInner α) : N.det = 1 := by
  obtain ⟨t, ht⟩ := hα
  let A := (GroupScheme.baseChange (toAlgebraicClosure F)).obj G
  have ha : IsFppfLocallyInner N.chart.a.groupIso := by
    rw [N.chart.pinned, adjointAt]
    conv => arg 1; lhs; rw [ht]
    have he : A.innerIso t ≪≫ A.innerIso N.chart.e = A.innerIso (N.chart.e * t) := by
      apply Iso.ext
      rw [Iso.trans_hom, innerIso_mul_hom]
    rw [he]
    exact isFppfLocallyInner_innerIso _ _
  have ht' := pinned_torus _ N.chart.a ha
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_one, N.descends, NormChart.twistDet, ht']
  change movingDet (Lie.targetMapLinear (𝟙 N.chart.P.torus.toGrp) (AlgebraicClosure F)) = 1
  rw [Lie.targetMapLinear_id, moving_id]

theorem index_self {A : Type u} [Group A] (Z : Subgroup A) : componentIndex Z Z = 1 := by
  rw [componentIndex, Subgroup.subgroupOf_self, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨leftQuotientMap _ 1⟩⟩
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      apply Quotient.sound
      change QuotientGroup.rightRel (⊤ : Subgroup Z) x y
      rw [QuotientGroup.rightRel_apply]
      exact Subgroup.mem_top _

omit [IsAffineHom G.X.hom] in
theorem inner_index {α : G ≅ G} (hG : IsConnectedReductive G) (ha : GeometricallyInner α)
    {p : rationalPoints G} (M : RegularModel α p) :
    componentIndex (neutralPoints M.i) ((rationalTwist α).centralizer p) = 1 := by
  have := (StableRepresentatives.full_torus hG ha M).connectedSpace
  have h : neutralPoints M.i = (rationalTwist α).centralizer p := by
    rw [← (schemeCentralizer G α p M.Z M.i M.represents).1]
    exact congrArg (fun P : SubgroupFunctor G => P.carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
      (SubgroupFunctor.range_iso_comp (IdentityComponent.connectedIso M.Z) M.i)
  rw [h, index_self]

theorem term (b d s t f i k : ℂ) (hd : d ≠ 0) (ht : t ≠ 0)
    (hi : k⁻¹ * i = d * (s * f)) :
    t * (b * (s / t) * f) = b / d * (k⁻¹ * i) := by
  rw [hi]
  field_simp

end ArchOrbital

theorem archOrbital : ArchOrbitalStatement.{u} := by
  intro F _ G H J _ _ _ _ _ _ V _ _ _ α θ φ N D E d
  have hpos (x : F) (h : x ≠ 0) : 0 < absF x := pow_pos (norm_pos_iff.mpr h) _
  have hd := hpos _ N.nonzero
  have hd' : 0 < d := Real.sqrt_pos.mpr hd
  have ht (δ : Regular φ) : 0 < targetRoot δ ∧ targetRoot δ = archRoot φ δ.val := by
    obtain ⟨m⟩ := δ.property
    have he := ArchOrbital.discriminant E.upstairs.isConnectedReductive
      E.innerUp.finiteGeometricOuterOrder m.semisimple
    rw [archRoot, he.1]
    exact ⟨Real.sqrt_pos.mpr (hpos _ he.2), rfl⟩
  have hs (p : Regular α) : 0 < sourceRoot N p ∧ d * sourceRoot N p = archRoot α p.val := by
    obtain ⟨m⟩ := p.property
    have he := ArchOrbital.discriminant D.reductive D.finiteOrder m.semisimple
    rw [archRoot, he.1]
    have hp := hpos _ he.2
    refine ⟨Real.sqrt_pos.mpr (div_pos hp hd), ?_⟩
    rw [sourceRoot, Real.sqrt_div hp.le, mul_div_cancel₀ _ hd'.ne']
  refine ⟨hd', ?_, ht, hs, ?_⟩
  · intro ha
    have he := ArchOrbital.inner_det N ha
    exact ⟨he, by simp [d, he, absF]⟩
  intro M Z U h k m hc f I
  let : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have hB : (rationalTwist α).IsTopological := TwistedSpace.ofAut_isTopological
    { toMulEquiv := rationalPoints.mapEquiv α
      continuous_toFun := continuous_rationalPointMap F α.hom.hom.hom
      continuous_invFun := continuous_rationalPointMap F α.inv.hom.hom }
  have hproj (p : Regular α) := centralizerIndex (rationalTwist α) hB p.val (U p) (h p)
    (fun _ hz _ hy => (M p).commute hz (h p hy)) D.dg (m p) (D.orbit p) (hc p)
  have ho (p : Regular α) := (hproj p).2 D.ω D.continuous f.val f.contMDiff.continuous
  have he (p : Regular α) :
      (k p : ℂ)⁻¹ * I p = (d : ℂ) * (sourceRoot N p * sourceOrbital D p f) := by
    dsimp only [I, k, Z]
    rw [mul_left_comm, (ho p).2, ← (hs p).2, Complex.ofReal_mul, mul_assoc]
    rfl
  constructor
  · intro p
    obtain ⟨e⟩ := (schemeCentralizer G α p.val (M p).Z (M p).i (M p).represents).2.2
    refine ⟨Nat.card_congr e, fun ha => ArchOrbital.inner_index D.reductive ha (M p),
      (hproj p).1, ?_, he p⟩
    intro hz
    dsimp only [I]
    rw [(ho p).1 hz, mul_zero]
  · intro b δ R
    rw [transferSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact ArchOrbital.term _ _ _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hd'.ne')
      (Complex.ofReal_ne_zero.mpr (ht δ).1.ne') (he p)

end Langlands.Stabilization.Conventions
