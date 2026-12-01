import Langlands.AbelianScheme.FiniteKernelSplitSemiabelianStatement
import Langlands.AbelianScheme.CommutativeChevalleyProof
import Langlands.AbelianScheme.SemistableReductionConstruction
import Langlands.GroupScheme.Absolute.NoUnipotentSubgroupTorusProof
import Langlands.GroupScheme.Torus.UnipotentHom
import Langlands.GroupScheme.FieldHomImage
import Langlands.GroupScheme.NormalSubgroupQuotientProof
import Langlands.GroupScheme.NormalProperQuotient
import Langlands.GroupScheme.CentralIsogeny.Basic
import Langlands.GroupScheme.HopfPrimitiveQuotient

/-! # Proof that a finite-kernel homomorphism to a split semiabelian group forces a split
semiabelian presentation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

namespace FiniteKernelSplitSemiabelian

open GroupScheme

variable {k : Type u} [Field k]

/-- A homomorphism `w` whose composite with `f` is the unit morphism factors through the
scheme-theoretic kernel of `f`. -/
theorem exists_lift_kernel {S : Scheme.{u}} {U G H : GroupScheme S} (w : U ⟶ G) (f : G ⟶ H)
    (h : w.hom.hom ≫ f.hom.hom = 1) : ∃ v : U ⟶ GroupScheme.kernel f, v ≫ kernelι f = w := by
  refine ⟨pullback.lift w default ?_, pullback.lift_fst _ _ _⟩
  apply Grp.hom_ext
  change w.hom.hom ≫ f.hom.hom = (default : U ⟶ Grp.trivial (Over S)).hom.hom ≫ η[H.X]
  rw [h, Hom.one_def]
  congr 1

/-- Over an algebraically closed field, a homomorphism from a smooth connected affine group
scheme to a group scheme that is proper over the field sends every point to the unit. -/
theorem comp_eq_one_of_isProper [IsAlgClosed k]
    {H P : GroupScheme (Spec (CommRingCat.of k))}
    [Smooth H.X.hom] [IsAffineHom H.X.hom] [ConnectedSpace H.X.left]
    [IsProper P.X.hom] (f : H ⟶ P)
    (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ H.X) : g ≫ f.hom.hom = 1 := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : QuasiCompact (f.hom.hom.left ≫ P.X.hom) := by
    rw [Over.w]
    infer_instance
  have : QuasiCompact f.hom.hom.left := QuasiCompact.of_comp f.hom.hom.left P.X.hom
  have hpι := SchematicImageOver.fieldGroupProjection_inclusion f
  obtain ⟨hflat, hsurj, -⟩ := SchematicImageOver.fieldGroupProjection_fppf f
  have : IsProper (SchematicImageOver.fieldGroup f).X.hom := by
    rw [← Over.w (SchematicImageOver.fieldGroupInclusion f).hom.hom]
    infer_instance
  have : IsReduced H.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k H.X.left
      H.X.hom
  have hi : IsClosedSubgroup (kernelι f) := kernelι_isClosedImmersion f
  obtain ⟨R, r, -, hRa, hr⟩ :=
    normalSubgroupQuotient k H (GroupScheme.kernel f) (kernelι f) hi
      (HopfPrimitive.isNormal_range_kernelι f)
  have : IsAffineHom R.X.hom := hRa
  have : IsAffine R.X.left := isAffine_of_isAffineHom R.X.hom
  have hq : ∀ (T : Over (Spec (CommRingCat.of k))) (g h : T ⟶ H.X),
      g ≫ (SchematicImageOver.fieldGroupProjection f).hom.hom =
        h ≫ (SchematicImageOver.fieldGroupProjection f).hom.hom →
      g⁻¹ * h ∈ (SubgroupFunctor.range (kernelι f)).carrier T := by
    intro T g h he
    rw [mem_range_kernelι_iff]
    have hgh : g ≫ f.hom.hom = h ≫ f.hom.hom := by
      rw [← hpι, Grp.comp_hom_hom, ← Category.assoc, he, Category.assoc]
    rw [MonObj.mul_comp, GrpObj.inv_comp, hgh, inv_mul_cancel]
  have hg := @comp_eq_one_of_proper_homogeneousQuotient k _ H (GroupScheme.kernel f) R
    (SchematicImageOver.fieldGroup f).X _ _ _ _ (kernelι f) _ r hr
    (SchematicImageOver.fieldGroupProjection f).hom.hom hflat hsurj _ _ hq T g
  have hmem : g ∈ (SubgroupFunctor.range (kernelι r)).carrier T :=
    (mem_range_kernelι_iff r g).mpr hg
  rw [hr.2.2.2] at hmem
  exact (mem_range_kernelι_iff f g).mp hmem

end FiniteKernelSplitSemiabelian

open GroupScheme FiniteKernelSplitSemiabelian

/-- Milne, *Algebraic Groups* (2017), 17.25 together with Chevalley's theorem: over an
algebraically closed field, a smooth connected commutative group of finite type with a
finite-kernel homomorphism to an extension of an abelian variety by a split torus is itself such
an extension. -/
theorem finiteKernelSplitSemiabelian : FiniteKernelSplitSemiabelianStatement.{u} := by
  intro k _ _ G G' hsm hqc hconn ⟨P'⟩ φ hfin
  obtain ⟨A, q, hqsm, hqsurj, hKsm, hKaff, hKconn⟩ :=
    commutativeChevalley k G hsm hqc hconn
  refine ⟨SplitSemiabelianPresentation.ofTorusKernel A q hqsm hqsurj ?_⟩
  let K := (CommGroupScheme.kernel q).toGrp
  have : Smooth K.X.hom := hKsm
  have : IsAffineHom K.X.hom := hKaff
  have : ConnectedSpace K.X.left := hKconn
  refine noUnipotentSubgroupTorus k K ?_
  intro U u hu hUsm hUconn hUu
  have : Smooth U.X.hom := hUsm
  have : ConnectedSpace U.X.left := hUconn
  have : IsClosedImmersion u.hom.hom.left := hu
  have : IsAffineHom U.X.hom := by
    rw [← Over.w u.hom.hom]
    infer_instance
  let ιK : K ⟶ G.toGrp := GroupScheme.kernelι (CommGroupScheme.groupHom q)
  have : Mono ιK.hom.hom := GroupScheme.kernelι_mono _
  let φ' : G.toGrp ⟶ G'.toGrp := CommGroupScheme.groupHom φ
  let q' : G'.toGrp ⟶ P'.quotient.toGrp := CommGroupScheme.groupHom P'.quotientMap
  let w : U ⟶ G'.toGrp := u ≫ ιK ≫ φ'
  -- The composite to the abelian quotient of `G'` is trivial, since that quotient is proper.
  have hw1 : w.hom.hom ≫ q'.hom.hom = 1 := by
    simpa only [Category.id_comp, Grp.comp_hom_hom] using
      comp_eq_one_of_isProper (w ≫ q') U.X (𝟙 U.X)
  obtain ⟨v₁, hv₁⟩ := exists_lift_kernel w q' hw1
  -- So `w` lands in the split torus kernel of `G' → P'.quotient`, hence is trivial.
  let eT : GroupScheme.kernel q' ≅
      splitTorus (Spec (CommRingCat.of k)) (ULift.{u} (Fin P'.torusRank)) :=
    { hom := CommGroupScheme.groupHom P'.torusIso.inv
      inv := CommGroupScheme.groupHom P'.torusIso.hom
      hom_inv_id := congrArg CommGroupScheme.groupHom P'.torusIso.inv_hom_id
      inv_hom_id := congrArg CommGroupScheme.groupHom P'.torusIso.hom_inv_id }
  have hT : IsSplitTorus (GroupScheme.kernel q') :=
    IsSplitTorus.of_iso eT (isSplitTorus_splitTorus _)
  have hw : (u ≫ ιK).hom.hom ≫ φ'.hom.hom = 1 := by
    have h := hUu.comp_eq_one_of_isSplitTorus hT v₁ U.X (𝟙 U.X)
    rw [Category.id_comp] at h
    change w.hom.hom = 1
    rw [← hv₁, Grp.comp_hom_hom, h, MonObj.one_comp]
  -- Hence `u ≫ ιK` lands in the finite kernel of `φ`, and is trivial there.
  obtain ⟨v₂, hv₂⟩ := exists_lift_kernel (u ≫ ιK) φ' hw
  have : IsProper (GroupScheme.kernel φ').X.hom := by
    have : IsFinite (GroupScheme.kernel φ').X.hom := hfin
    infer_instance
  ext T x
  constructor
  · rintro ⟨y, rfl⟩
    change T ⟶ U.X at y
    refine (Subgroup.mem_bot).2 ?_
    change y ≫ u.hom.hom = 1
    have h : y ≫ (v₂ ≫ kernelι φ').hom.hom = 1 := by
      rw [Grp.comp_hom_hom, ← Category.assoc, comp_eq_one_of_isProper v₂ T y, MonObj.one_comp]
    rw [hv₂, Grp.comp_hom_hom, ← Category.assoc] at h
    apply (cancel_mono ιK.hom.hom).1
    rw [h, MonObj.one_comp]
  · intro hx
    rw [SubgroupFunctor.bot_carrier, Subgroup.mem_bot] at hx
    subst hx
    exact Subgroup.one_mem ((SubgroupFunctor.range u).carrier T)


end Langlands.AbelianScheme
