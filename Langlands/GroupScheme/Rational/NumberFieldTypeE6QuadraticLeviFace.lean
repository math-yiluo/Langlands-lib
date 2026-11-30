import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.CocharacterTransportNaturality
import Langlands.GroupScheme.CorepresentedComultiplication
import Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroups
import Langlands.GroupScheme.Dynamic.OppositeParabolicComparison
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Rational.DynamicCocharacterTower
import Langlands.GroupScheme.Rational.MinimalParabolicCompatibleRefinement
import Langlands.GroupScheme.Rational.NumberFieldQuadraticOppositeMinimalParabolicLevi
import Langlands.GroupScheme.Rational.ParabolicLeviIntersectionReduction
import Langlands.GroupScheme.Rational.QuadraticRealCocycleComparison
import Langlands.GroupScheme.Rational.RationalCocharacterRealization
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Rational.TorusGeneratedEnvelopeAlgebraicClosureInfiniteReduction
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.GroupScheme.Reductive.TitsIndexExistenceProof
import Langlands.GroupScheme.Reductive.TitsIndexStarProof
import Langlands.GroupScheme.SimplyConnected.SemisimpleFieldExtensionProof
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Torus.CharacterAnnihilatorGalois
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Torus.MultiplicativeTypeSubgroups
import Langlands.GroupScheme.Torus.SmoothConnectedKernelCocharacters
import Langlands.GroupScheme.Torus.UnipotentQuotientMaximalSplit
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters
import Langlands.LinearAlgebra.CartanE6Root
import Langlands.LinearAlgebra.RootDatumFaceTransport
import Langlands.LinearAlgebra.RootDatumNegation

/-! # Connected kernels of the retained simple roots in a Levi enlargement -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme

namespace RelativeRoot

section CommonKernel

variable {k : Type u} [Field k]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (J : Set (characterLattice T)) [Finite J]

/-- The product of the characters in `J`, on the actual split torus. -/
def commonKernelMap : T.toGrp ⟶ splitTorus (Spec (CommRingCat.of k)) J :=
  Pi.lift fun χ : J => CommGroupScheme.groupHom χ.val

/-- The scheme-theoretic intersection of the kernels of the characters in `J`. -/
abbrev commonKernel := kernel (commonKernelMap J)

/-- The actual closed inclusion of the common kernel. -/
abbrev commonKernelι : commonKernel J ⟶ T.toGrp := kernelι (commonKernelMap J)

theorem isClosedSubgroup_commonKernelι : IsClosedSubgroup (commonKernelι J) := by
  let : IsAffineHom (splitTorus (Spec (CommRingCat.of k)) J).X.hom :=
    isAffineHom_splitTorus _ J
  exact kernelι_isClosedImmersion _

/-- The common kernel has the same points as the annihilator of the integral
span, on every test scheme. -/
theorem range_commonKernelι :
    SubgroupFunctor.range (commonKernelι J) =
      characterLattice.annihilatorSubgroupFunctor T (Submodule.span ℤ J) := by
  ext U x
  rw [mem_range_kernelι_iff, characterLattice.mem_annihilatorSubgroupFunctor]
  have hcoord (χ : J) :
      splitTorus.pointsEquiv J U (x ≫ (commonKernelMap J).hom.hom) χ =
        characterLattice.pointCharacters T U x (.ofAdd χ.val) := by
    rw [splitTorus.pointsEquiv_apply, Category.assoc, ← Grp.comp_hom_hom,
      commonKernelMap, Pi.lift_comp_π, characterLattice.pointCharacters_apply]
  constructor
  · intro hx χ hχ
    induction hχ using Submodule.span_induction with
    | mem a ha =>
      rw [← hcoord ⟨a, ha⟩, hx, map_one]
      rfl
    | zero => exact map_one _
    | add a b _ _ ha hb =>
      change characterLattice.pointCharacters T U x (.ofAdd a * .ofAdd b) = 1
      rw [map_mul, ha, hb, one_mul]
    | smul n a _ ha =>
      change characterLattice.pointCharacters T U x ((.ofAdd a) ^ n) = 1
      rw [map_zpow, ha, one_zpow]
  · intro hx
    apply (splitTorus.pointsEquiv J U).injective
    funext χ
    rw [hcoord χ, hx _ (Submodule.subset_span χ.property), map_one]
    rfl

variable [CharZero k]

instance commonKernelAffine [IsAffineHom T.X.hom] :
    IsAffineHom (commonKernel J).X.hom :=
  (isClosedSubgroup_commonKernelι J).isAffineHom

instance commonKernelSmooth [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] :
    Smooth (commonKernel J).X.hom :=
  affineCartierSmooth k _ inferInstance
    (IsClosedSubgroup.locallyOfFiniteType (isClosedSubgroup_commonKernelι J))

/-- The identity component of the actual common kernel. -/
abbrev connectedCommonKernel [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] :=
  identityComponent (commonKernel J)

/-- Inclusion through the identity component of the common kernel. -/
abbrev connectedCommonKernelι [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] :
    connectedCommonKernel J ⟶ T.toGrp :=
  identityComponentι (commonKernel J) ≫ commonKernelι J

theorem isClosedSubgroup_connectedCommonKernelι
    [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] :
    IsClosedSubgroup (connectedCommonKernelι J) :=
  (IdentityComponent.isClosedSubgroup_identityComponentι _).comp
    (isClosedSubgroup_commonKernelι J)

/-- Over the splitting field the connected common kernel is a split torus. -/
theorem isSplitTorus_connectedCommonKernel
    [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom]
    (hT : IsSplitTorus T.toGrp) :
    IsSplitTorus (connectedCommonKernel J) := by
  classical
  obtain ⟨Λ, hΛ, hfg, ⟨e⟩⟩ := exists_diagonalizableIso_of_isClosedSubgroup_splitTorus
    hT (connectedCommonKernelι J) (isClosedSubgroup_connectedCommonKernelι J)
  let D := (Diagonalizable.groupScheme (CommRingCat.of k) Λ).toGrp
  have : IsIso e.inv.hom.hom.left := (Grp.forget _ ⋙ Over.forget _).map_isIso e.inv
  have : Smooth D.X.hom := by
    rw [← Over.w e.inv.hom.hom]
    infer_instance
  have : ConnectedSpace D.X.left :=
    (Scheme.homeoOfIso ((Grp.forget _ ⋙ Over.forget _).mapIso e)).connectedSpace_iff.mp
      (by change ConnectedSpace (connectedCommonKernel J).X.left; infer_instance)
  let := Diagonalizable.free_of_smooth_connected k Λ
  let : Module.Finite ℤ Λ := Module.Finite.iff_addGroup_fg.mpr hfg
  exact IsSplitTorus.of_iso e
    (Diagonalizable.isSplitTorus (CommRingCat.of k)
      (Module.Free.chooseBasis ℤ Λ).equivFun.toAddEquiv)

/-- The commutative group scheme underlying the split connected common kernel. -/
def connectedCommonKernelTorus [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom]
    (hT : IsSplitTorus T.toGrp) : CommGroupScheme (Spec (CommRingCat.of k)) :=
  { toGrp := connectedCommonKernel J
    comm := IsSplitTorus.isCommMonObj (isSplitTorus_connectedCommonKernel J hT) }

/-- Centralizing the original torus implies centralizing the connected common
kernel, on all test schemes and their refinements. -/
theorem torusCentralizer_le_connectedCommonKernel
    [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom]
    (hT : IsSplitTorus T.toGrp) {G : GroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) :
    torusCentralizer i ≤ torusCentralizer
      (T := connectedCommonKernelTorus J hT)
      (connectedCommonKernelι J ≫ i) := by
  intro U x hx V a t
  simpa only [Grp.comp_hom_hom, ← Category.assoc] using
    hx V a (t ≫ (connectedCommonKernelι J).hom.hom)

end CommonKernel

section Descent

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  (T : CommGroupScheme (Spec (CommRingCat.of k)))

local notation "b" => algebraBaseMap k K
local notation "B" => GroupScheme.baseChange b
local notation "Tₖ" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T

/-- If every Galois automorphism sends each retained character to a retained
character up to sign, the integral span of the retained characters is stable. -/
theorem span_map_eq_of_signed_stability
    (J : Set (characterLattice Tₖ))
    (h : ∀ (σ : K ≃ₐ[k] K) (χ : characterLattice Tₖ), χ ∈ J →
      characterLattice.galoisRepresentation k K T σ χ ∈ J ∨
        -(characterLattice.galoisRepresentation k K T σ χ) ∈ J)
    (σ : K ≃ₐ[k] K) :
    (Submodule.span ℤ J).map (characterLattice.galoisRepresentation k K T σ) =
      Submodule.span ℤ J := by
  let ρ := characterLattice.galoisRepresentation k K T
  have hle (τ : K ≃ₐ[k] K) :
      (Submodule.span ℤ J).map (ρ τ) ≤ Submodule.span ℤ J := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨χ, hχ, rfl⟩
    rcases h τ χ hχ with hpos | hneg
    · exact Submodule.subset_span hpos
    · exact (Submodule.neg_mem_iff _).mp (Submodule.subset_span hneg)
  refine le_antisymm (hle σ) ?_
  have hback := Submodule.map_mono (f := ρ σ) (hle σ⁻¹)
  rwa [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_eq_id, Submodule.map_id] at hback

set_option maxHeartbeats 800000 in
/-- A stable integral span gives equality of the translated and original
full common kernels as subgroup functors. -/
theorem range_galoisTranslate_commonKernelι
    (J : Set (characterLattice Tₖ)) [Finite J]
    (σ : K ≃ₐ[k] K)
    (hσ : (Submodule.span ℤ J).map (characterLattice.galoisRepresentation k K T σ) =
      Submodule.span ℤ J) :
    SubgroupFunctor.range
        (radicalGaloisHom (G := T.toGrp) (commonKernelι (T := Tₖ) J) σ) =
      SubgroupFunctor.range (commonKernelι (T := Tₖ) J) :=
  characterLattice.range_galoisTranslate_eq_of_annihilator T (Submodule.span ℤ J)
    (commonKernelι (T := Tₖ) J) (range_commonKernelι (T := Tₖ) J) σ hσ

variable [CharZero k] [CharZero K] [IsGalois k K]
  [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom]

local instance : IsAffineHom (Tₖ).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd T.X.hom b))

local instance : LocallyOfFiniteType (Tₖ).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd T.X.hom b))

set_option maxHeartbeats 800000 in
/-- Descend the full common kernel and then take its identity component. The
resulting torus recovers the connected common kernel over the splitting field
as an actual subgroup of the base-changed torus. -/
theorem exists_connectedCommonKernel_descent
    (J : Set (characterLattice Tₖ)) [Finite J]
    (hT : IsSplitTorus (Tₖ).toGrp)
    (hJ : ∀ σ : K ≃ₐ[k] K,
      (Submodule.span ℤ J).map (characterLattice.galoisRepresentation k K T σ) =
        Submodule.span ℤ J) :
    ∃ (S₁ : CommGroupScheme (Spec (CommRingCat.of k))) (j : S₁.toGrp ⟶ T.toGrp)
      (r : (B).obj S₁.toGrp ≅ connectedCommonKernel (T := Tₖ) J),
      IsTorus S₁.toGrp ∧ IsAffineHom S₁.X.hom ∧ IsClosedSubgroup j ∧
        (B).map j = r.hom ≫ connectedCommonKernelι (T := Tₖ) J := by
  obtain ⟨H, i, e, -, hi, he⟩ :=
    Descent.GaloisInvariantClosedSubgroup.exists_descent
      (G := T.toGrp) (isClosedSubgroup_commonKernelι (T := Tₖ) J)
      (fun σ => range_galoisTranslate_commonKernelι T J σ (hJ σ))
  let : IsAffineHom H.X.hom := hi.isAffineHom
  let : Smooth H.X.hom := affineCartierSmooth k _ inferInstance hi.locallyOfFiniteType
  let r : (B).obj (identityComponent H) ≅ connectedCommonKernel (T := Tₖ) J :=
    (IdentityComponent.baseChangeIso H (algebraMap k K)) ≪≫
    IdentityComponent.mapIso e
  have htor : IsTorus (identityComponent H) :=
    IsTorus.of_baseChange
      (IsTorus.of_iso r (isSplitTorus_connectedCommonKernel (T := Tₖ) J hT).isTorus)
  let S₁ : CommGroupScheme (Spec (CommRingCat.of k)) :=
    { toGrp := identityComponent H, comm := htor.isCommMonObj }
  let j : S₁.toGrp ⟶ T.toGrp := identityComponentι H ≫ i
  refine ⟨S₁, j, r, htor, inferInstance,
    (IdentityComponent.isClosedSubgroup_identityComponentι H).comp hi, ?_⟩
  change (B).map (identityComponentι H ≫ i) =
    r.hom ≫ identityComponentι (commonKernel (T := Tₖ) J) ≫ commonKernelι (T := Tₖ) J
  dsimp only [r]
  simp only [Functor.map_comp, he, Iso.trans_hom, Category.assoc,
    IdentityComponent.mapIso_hom_identityComponentι_assoc,
    IdentityComponent.baseChangeIso_hom_identityComponentι_assoc]

set_option maxHeartbeats 800000 in
/-- Canonical Galois transport preserves the connected common kernel as an
all-test subgroup of the base-changed torus. -/
theorem range_galoisTranslate_connectedCommonKernelι
    (J : Set (characterLattice Tₖ)) [Finite J]
    (hT : IsSplitTorus (Tₖ).toGrp)
    (hJ : ∀ σ : K ≃ₐ[k] K,
      (Submodule.span ℤ J).map (characterLattice.galoisRepresentation k K T σ) =
        Submodule.span ℤ J)
    (σ : K ≃ₐ[k] K) :
    SubgroupFunctor.range
        (radicalGaloisHom (G := T.toGrp) (connectedCommonKernelι (T := Tₖ) J) σ) =
      SubgroupFunctor.range (connectedCommonKernelι (T := Tₖ) J) := by
  obtain ⟨S₁, j, r, -, -, -, hj⟩ := exists_connectedCommonKernel_descent T J hT hJ
  have hr : SubgroupFunctor.range ((B).map j) =
      SubgroupFunctor.range (connectedCommonKernelι (T := Tₖ) J) := by
    rw [hj, SubgroupFunctor.range_iso_comp]
  change SubgroupFunctor.range
    ((GroupScheme.baseChange (galoisBaseMap k K σ)).map
      (connectedCommonKernelι (T := Tₖ) J) ≫
      (descentBaseChangeIso b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) T.toGrp).hom) = _
  rw [← SubgroupFunctor.descentTransport_range, ← hr, SubgroupFunctor.descentTransport_range,
    descentBaseChangeIso_naturality, SubgroupFunctor.range_iso_comp]

set_option maxHeartbeats 800000 in
/-- A subgroup centralizing the split torus after field extension factors
through the centralizer over the ground field of the descended connected
common kernel. -/
theorem exists_factor_through_connectedCommonKernelCentralizer
    (J : Set (characterLattice Tₖ)) [Finite J]
    (hT : IsSplitTorus (Tₖ).toGrp)
    (hJ : ∀ σ : K ≃ₐ[k] K,
      (Submodule.span ℤ J).map (characterLattice.galoisRepresentation k K T σ) =
        Submodule.span ℤ J)
    {C G : GroupScheme (Spec (CommRingCat.of k))}
    (t : C ⟶ G) (i : T.toGrp ⟶ G)
    (hC : SubgroupFunctor.range ((B).map t) ≤
      torusCentralizer (T := Tₖ) ((B).map i)) :
    ∃ (S₁ : CommGroupScheme (Spec (CommRingCat.of k))) (j : S₁.toGrp ⟶ T.toGrp)
      (r : (B).obj S₁.toGrp ≅ connectedCommonKernel (T := Tₖ) J)
      (C₁ : GroupScheme (Spec (CommRingCat.of k))) (c : C₁ ⟶ G) (f : C ⟶ C₁),
      IsTorus S₁.toGrp ∧ IsClosedSubgroup j ∧
      (B).map j = r.hom ≫ connectedCommonKernelι (T := Tₖ) J ∧
      (torusCentralizer (j ≫ i)).IsRepresentedBy c ∧ IsClosedSubgroup c ∧ f ≫ c = t := by
  obtain ⟨S₁, j, r, hS₁, hAff, hj, hjK⟩ := exists_connectedCommonKernel_descent T J hT hJ
  obtain ⟨C₁, c, hc, hclosed⟩ := fieldCentralizerRepresentability k S₁ G hAff (j ≫ i)
  have hmap : SubgroupFunctor.range ((B).map (j ≫ i)) =
      SubgroupFunctor.range (connectedCommonKernelι (T := Tₖ) J ≫ (B).map i) := by
    rw [Functor.map_comp, hjK, Category.assoc, SubgroupFunctor.range_iso_comp]
  let : Surjective b := (fieldExtension_fpqc k K).1
  let : Flat b := (fieldExtension_fpqc k K).2.1
  let : QuasiCompact b := (fieldExtension_fpqc k K).2.2
  let : Mono c.hom.hom := hc.1
  have hle : SubgroupFunctor.range t ≤ torusCentralizer (j ≫ i) := by
    rw [← hc.2]
    apply SubgroupFunctor.le_range_of_baseChange_le b c
    rw [← SubgroupFunctor.range_baseChangeHom b t, hc.2, ← torusCentralizer_baseChange,
      torusCentralizer_eq_centralizer_range, hmap,
      ← torusCentralizer_eq_centralizer_range (T := connectedCommonKernelTorus J hT)]
    exact hC.trans (torusCentralizer_le_connectedCommonKernel J hT ((B).map i))
  exact ⟨S₁, j, r, C₁, c, hc.factorHom t hle, hS₁, hj, hjK, hc, hclosed,
    hc.factorHom_comp t hle⟩

end Descent

end RelativeRoot

section SplitComponentDescent

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {C : GroupScheme (Spec (CommRingCat.of k))}
  {S : CommGroupScheme (Spec (CommRingCat.of K))}
  {a : S.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap k K)).obj C}

set_option maxHeartbeats 800000 in
/-- The split component over the extension field is stable under the
canonical Galois action in the base change of the original group. -/
theorem IsSplitComponent.range_galoisTranslate [IsAffineHom C.X.hom]
    (ha : IsSplitComponent a) (σ : K ≃ₐ[k] K) :
    SubgroupFunctor.range (radicalGaloisHom a σ) = SubgroupFunctor.range a := by
  let b := algebraBaseMap k K
  let ρ := SubgroupFunctor.galoisTransport k K C
  let R := SubgroupFunctor.range a
  let : IsAffineHom ((GroupScheme.baseChange b).obj C).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd C.X.hom b))
  have htranslate (τ : K ≃ₐ[k] K) :
      ρ τ R = SubgroupFunctor.range (radicalGaloisHom a τ) :=
    SubgroupFunctor.descentTransport_range b (galoisBaseMap k K τ)
      (galoisBaseMap_over k K τ) C a
  have hle (τ : K ≃ₐ[k] K) : ρ τ R ≤ R := by
    rw [htranslate]
    have hsplit := ha.1.1.1.baseChange (galoisBaseMap k K τ)
    have hcentral : IsCentral (radicalGaloisHom a τ) :=
      (ha.1.2.baseChange (galoisBaseMap k K τ)).comp_iso
        (descentBaseChangeIso b (galoisBaseMap k K τ) (galoisBaseMap_over k K τ) C)
    obtain ⟨f, hf⟩ := ha.exists_factor hsplit hcentral
    rw [← hf]
    exact RepresentedParabolicLeviIntersection.range_comp_le f a
  have hmono : Monotone (ρ σ) := by
    intro U V h W x hx
    exact (SubgroupFunctor.mem_descentTransport_iff_descentPoint _ _ _ _ V).mpr
      (h _ ((SubgroupFunctor.mem_descentTransport_iff_descentPoint _ _ _ _ U).mp hx))
  have hinv := hmono (hle σ⁻¹)
  change (ρ σ * ρ σ⁻¹) R ≤ ρ σ R at hinv
  rw [← map_mul, mul_inv_cancel, map_one] at hinv
  rw [← htranslate]
  exact le_antisymm (hle σ) hinv

set_option maxHeartbeats 800000 in
/-- The split component of a base-changed group descends as a torus,
with its closed inclusion and its original split model over the extension. -/
theorem IsSplitComponent.exists_torus_descent [IsAffineHom C.X.hom] [IsGalois k K]
    (ha : IsSplitComponent a) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ C)
      (e : (GroupScheme.baseChange (algebraBaseMap k K)).obj T.toGrp ≅ S.toGrp),
      IsTorus T.toGrp ∧ IsClosedSubgroup i ∧
        (GroupScheme.baseChange (algebraBaseMap k K)).map i = e.hom ≫ a := by
  obtain ⟨T, i, e, -, hi, he⟩ :=
    Descent.GaloisInvariantClosedSubgroup.exists_descent ha.1.1.2
      (fun σ => ha.range_galoisTranslate σ)
  have hT : IsTorus T :=
    IsTorus.of_baseChange (IsTorus.of_iso e ha.1.1.1.isTorus)
  exact ⟨{ toGrp := T, comm := hT.isCommMonObj }, i, e, hT, hi, he⟩

end SplitComponentDescent

section QuadraticOpposition

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {C G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "b" => algebraBaseMap k K
local notation "B" => GroupScheme.baseChange b
local notation "Gₖ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

local instance : IsAffineHom (Gₖ).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd G.X.hom b))

omit [IsAffineHom G.X.hom] in
private theorem parabolic_galoisRepresentation
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
    (σ : K ≃ₐ[k] K)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange b).obj T)) :
    Dynamic.parabolic (CommGroupScheme.groupHom
        (cocharacterLattice.galoisRepresentation k K T σ ν) ≫ (B).map i) =
      SubgroupFunctor.galoisTransport k K G σ
        (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ (B).map i)) := by
  change Dynamic.parabolic (transportCocharacter b (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) T.toGrp (CommGroupScheme.groupHom ν) ≫ (B).map i) = _
  rw [← transportCocharacter_naturality, Dynamic.parabolic_transportCocharacter_eq_descentTransport]
  rfl

set_option maxHeartbeats 1600000 in
/-- The split component of an opposite minimal-parabolic Levi over a quadratic
extension descends as a torus in the ambient group. Its regular chamber admits
a cocharacter negated by the nonidentity Galois automorphism. -/
theorem IsQuadraticOppositeMinimalParabolicLevi.exists_oppositeSplitComponent
    [FiniteDimensional k K] [IsGalois k K] (hG : IsConnectedReductive G)
    {t : C ⟶ G} (ht : IsQuadraticOppositeMinimalParabolicLevi K t) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
      (ν : cocharacterLattice ((CommGroupScheme.baseChange b).obj T)),
      IsTorus T.toGrp ∧ IsClosedSubgroup i ∧
      IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T) ((B).map i) ∧
      torusCentralizer (T := (CommGroupScheme.baseChange b).obj T) ((B).map i) =
        SubgroupFunctor.range ((B).map t) ∧
      IsGenericCocharacter ((B).map i) ν ∧
      (∀ τ : K ≃ₐ[k] K, τ ≠ 1 →
        cocharacterLattice.galoisRepresentation k K T τ ν = -ν) ∧
      ∃ (σ : K ≃ₐ[k] K) (P : GroupScheme (Spec (CommRingCat.of K))) (p : P ⟶ Gₖ),
        σ ≠ 1 ∧ IsMinimalParabolicSubgroup p ∧
        Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ (B).map i) = SubgroupFunctor.range p ∧
        SubgroupFunctor.range p ⊓ SubgroupFunctor.range (radicalGaloisHom p σ) =
          SubgroupFunctor.range ((B).map t) := by
  obtain ⟨hdegree, ht, σ, P, p, l, hσ, hp, hl, hlt, hI⟩ := ht
  let : IsAffineHom C.X.hom := ht.isAffineHom_source
  have hGK := connectedReductiveFieldExtensionStatement k K G hG
  let : Smooth (Gₖ).X.hom := hGK.smooth
  let : LocallyOfFiniteType (Gₖ).X.hom := inferInstance
  obtain ⟨S, a, ha⟩ := (splitComponentStatement K _ hl.isConnectedReductive).1
  obtain ⟨χ, hχ⟩ := (parabolicDynamic K _ hGK P p hp.1.isClosedSubgroup).mp hp.1
  have hP : (Dynamic.parabolic χ).IsRepresentedBy p :=
    ⟨hp.1.isClosedSubgroup.mono_overHom, hχ⟩
  obtain ⟨ζ, hζP, hζC, hcent⟩ :=
    hl.exists_splitComponentCocharacter_of_dynamicParabolic hGK χ hP ha
  have hmax := hl.isMaximalSplitTorus_splitComponent_of_dynamicMinimalParabolic hGK hp χ hP ha
  obtain ⟨T, j, e, hT, hj, he⟩ := ha.exists_torus_descent
  let i := j ≫ t
  let T' := (CommGroupScheme.baseChange b).obj T
  let i' := (B).map i
  have hi' : i' = e.hom ≫ a ≫ l ≫ p := by
    simp only [i', i, Functor.map_comp, he, Category.assoc, hlt]
  have hiMax : IsMaximalSplitTorus (T := T') i' := by
    rw [hi']
    exact hmax.iso_comp (T' := T') e
  have hTR : torusCentralizer (T := T') i' = SubgroupFunctor.range ((B).map t) := by
    rw [torusCentralizer_eq_centralizer_range, hi', SubgroupFunctor.range_iso_comp,
      ← torusCentralizer_eq_centralizer_range, hcent, hlt]
  let ζ' : cocharacterLattice T' := Additive.ofMul (CommGroupScheme.groupHom ζ ≫ e.inv)
  have hζ' : CommGroupScheme.groupHom ζ' ≫ i' = CommGroupScheme.groupHom ζ ≫ a ≫ l ≫ p := by
    change (CommGroupScheme.groupHom ζ ≫ e.inv) ≫ i' = _
    rw [hi', Category.assoc, e.inv_hom_id_assoc]
  have hζP' : Dynamic.parabolic (CommGroupScheme.groupHom ζ' ≫ i') = SubgroupFunctor.range p :=
    (congrArg Dynamic.parabolic hζ').trans hζP.2.symm
  have hζC' : Dynamic.centralizer (CommGroupScheme.groupHom ζ' ≫ i') =
      SubgroupFunctor.range ((B).map t) := by
    rw [hζ', hζC, hlt]
  have hgen := RationalCocharacter.isGenericCocharacter_of_centralizer_eq_torusCentralizer
    hiMax.1.1 i' ζ' (hζC'.trans hTR.symm)
  let ρ := cocharacterLattice.galoisRepresentation k K T
  let translated := ρ σ ζ'
  have hTransP : Dynamic.parabolic (CommGroupScheme.groupHom translated ≫ i') =
      SubgroupFunctor.range (radicalGaloisHom p σ) := by
    rw [parabolic_galoisRepresentation, hζP']
    exact SubgroupFunctor.descentTransport_range b (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) G p
  have hTransC : Dynamic.centralizer (CommGroupScheme.groupHom translated ≫ i') =
      Dynamic.centralizer (CommGroupScheme.groupHom ζ' ≫ i') := by
    rw [centralizer_galoisRepresentation, hζC', SubgroupFunctor.range_baseChangeHom]
    exact SubgroupFunctor.descentTransport_baseChange _ _ _ _ _
  have hparInf : Dynamic.parabolic (CommGroupScheme.groupHom ζ' ≫ i') ⊓
      Dynamic.parabolic (CommGroupScheme.groupHom translated ≫ i') =
        Dynamic.centralizer (CommGroupScheme.groupHom ζ' ≫ i') := by
    rw [hζP', hTransP, hζC']
    exact hI
  have hpoints := congrArg (fun R : SubgroupFunctor Gₖ =>
    R.carrier (Over.mk (𝟙 (Spec (CommRingCat.of K))))) hparInf
  have hsign := opposite_root_signs_of_rational_parabolic_inf_eq_centralizer
    hiMax.1.1 i' ζ' translated (relativeRootNegation K _ hGK T' i' hiMax) hTransC hpoints
  let ν := ζ' - translated
  have hν (α : characterLattice T') (hα : α ∈ relativeRoots i') :
      (0 < latticePairing T' α ν ↔ 0 < latticePairing T' α ζ') ∧
        latticePairing T' α ν ≠ 0 := by
    have h := (hsign α hα).2
    have hz := hgen α hα
    dsimp only [ν]
    rw [map_sub]
    omega
  have hall := GaloisCocycle.quadratic_aut_eq_one_or hdegree σ hσ
  have hσσ : σ * σ = 1 :=
    (hall (σ * σ)).resolve_right (fun h => hσ (mul_left_cancel (h.trans (mul_one σ).symm)))
  refine ⟨T, i, ν, hT, hj.comp ht, hiMax, hTR, fun α hα => (hν α hα).2, ?_,
    σ, P, p, hσ, hp, ?_, hI⟩
  · intro τ hτ
    have hτσ : τ = σ := (hall τ).resolve_left hτ
    subst τ
    change ρ σ (ζ' - ρ σ ζ') = -(ζ' - ρ σ ζ')
    rw [map_sub, ← Module.End.mul_apply, ← map_mul, hσσ, map_one]
    exact (neg_sub _ _).symm
  · rw [← hζP']
    apply le_antisymm
    · apply (relativeRootSignInclusions K _ hGK T' i' hiMax ν ζ').1.mpr
      intro α hα h
      exact ((hν α hα).1.mp (lt_of_le_of_ne h (hν α hα).2.symm)).le
    · apply (relativeRootSignInclusions K _ hGK T' i' hiMax ζ' ν).1.mpr
      intro α hα h
      exact ((hν α hα).1.mpr (lt_of_le_of_ne h (hgen α hα).symm)).le

end QuadraticOpposition

section SignedRootPermutation

open Langlands.LinearAlgebra

/-- A signed Galois action fixing a chamber face can be corrected to a simple
permutation without altering the restrictions of its roots. -/
private theorem exists_cartanEquiv_of_fixed_coweight
    {I : Type*} {M N : Type v} {A : Type*}
    [Fintype I] [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
    (P : RootDatum I M N) [Finite P.weylGroup] (b : P.Base) (ν νreg : N)
    (hνreg : ∀ a, P.root' a νreg ≠ 0)
    (hb : ∀ a, b.IsPos a ↔ 0 < P.root' a νreg)
    (hface : ∀ a, P.root' a ν ≠ 0 → (0 < P.root' a νreg ↔ 0 < P.root' a ν))
    (r : M →+ A) (hr : ∀ a, P.root' a ν = 0 → r (P.root a) = 0)
    (δ : P.Aut) (hδ : δ.coweightEquiv ν = ν) :
    ∃ θ : b.support ≃ b.support,
      (∀ a c, P.pairing (θ a).val (θ c).val = P.pairing a.val c.val) ∧
      ∀ a, r (P.root (θ a).val) = r (δ.weightEquiv (P.root a.val)) := by
  obtain ⟨w, hw, -⟩ := RootDatumBasedCorrection.exists_positive_correction P ν νreg hνreg hface δ hδ
  let g := w.val * δ
  have hs (a : I) : a ∈ b.support ↔ g.indexEquiv a ∈ b.support := by
    refine (b.mem_support_equiv_iff_of_isPos P g.indexEquiv g.weightEquiv
      (fun j => (g.root_weightMap_apply P P j).symm) ?_ a).symm
    intro j
    rw [hb, hb]
    exact (hw j).symm
  let θ := g.indexEquiv.subtypeEquiv hs
  refine ⟨θ, fun _ _ => g.toHom.pairing, fun a => ?_⟩
  change r (P.root (g.indexEquiv a.val)) = _
  rw [RootPairing.Equiv.root_indexEquiv_eq_smul, mul_smul]
  exact TitsIndexStarProof.map_smul_eq_of_mem P ν r hr w.property _

/-- The short-arm vertex and the trivalent vertex are fixed by every
permutation preserving the E₆ Cartan matrix. -/
private theorem cartanE6_fixes_marks (f : Fin 6 → Fin 6)
    (hf : ∀ a c, CartanMatrix.E 6 (f a) (f c) = CartanMatrix.E 6 a c) :
    f 1 = 1 ∧ f 3 = 3 := by
  rcases CartanE6Root.eq_id_or_symmetry_of_preserves f hf with h | h
  · exact ⟨h 1, h 3⟩
  · exact ⟨h 1, h 3⟩

end SignedRootPermutation

section QuadraticE6Face

open Langlands.LinearAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

local notation "b" => algebraBaseMap k K
local notation "B" => GroupScheme.baseChange b
local notation "Gₖ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
local notation "Tₖ" T => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T

local instance : IsAffineHom (Gₖ).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd G.X.hom b))

local instance : LocallyOfFiniteType (Gₖ).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom b))

/-- Compatible functorial extensions of a split torus's characters are
equivariant for compatible automorphisms of the coefficient fields. -/
private theorem towerCharacter_galois {Ω : Type u} [Field Ω] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower k K Ω] (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (σ : K ≃ₐ[k] K) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x : K, τ (algebraMap K Ω x) = algebraMap K Ω (σ x))
    (χ : characterLattice (Tₖ T)) :
    let extend := StarActionFiniteStage.towerCharacterOf (algebraBaseMap k K)
      (algebraBaseMap K Ω) T (algebraBaseMap k Ω) (Lie.algebraBaseMap_tower (k := k))
    extend (characterLattice.galoisRepresentation k K T σ χ) =
      characterLattice.galoisRepresentation k Ω T τ (extend χ) := by
  have hcomm : algebraBaseMap K Ω ≫ galoisBaseMap k K σ =
      galoisBaseMap k Ω τ ≫ algebraBaseMap K Ω := by
    change Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom) =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => (hτ x).symm
  exact StarActionFiniteStage.towerCharacterOf_transport b (algebraBaseMap K Ω) T
    (algebraBaseMap k Ω) (Lie.algebraBaseMap_tower (k := k))
    (galoisBaseMap k K σ) (galoisBaseMap_over k K σ)
    (galoisBaseMap k Ω τ) (galoisBaseMap_over k Ω τ) hcomm χ

variable [IsGalois k K]

set_option maxHeartbeats 1800000 in
/-- A split torus with an anti-invariant chamber cocharacter has an actual
E₆ index for which each nonidentity automorphism acts on restrictions via the
negative of a Cartan-preserving permutation. -/
private theorem exists_signedE6TitsIndex (d₀ : TitsIndexData G)
    (e₀ : d₀.Vertex ≃ Fin 6)
    (h₀ : ∀ a c, d₀.cartan a c = CartanMatrix.E 6 (e₀ a) (e₀ c))
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice (Tₖ T)) (hT : IsTorus T.toGrp) (hi : IsClosedSubgroup i)
    (hiK : IsMaximalSplitTorus (T := Tₖ T) ((B).map i))
    (hν : IsGenericCocharacter ((B).map i) ν)
    (hopp : ∀ σ : K ≃ₐ[k] K, σ ≠ 1 →
      cocharacterLattice.galoisRepresentation k K T σ ν = -ν) :
    ∃ (d : TitsIndexData Gₖ) (s : (Tₖ T) ≅ d.splitTorus) (e : d.Vertex ≃ Fin 6),
      CommGroupScheme.groupHom s.hom ≫ d.splitInclusion = (B).map i ∧
      ν ≫ s.hom = d.positiveCocharacter ∧
      (∀ a c, d.cartan a c = CartanMatrix.E 6 (e a) (e c)) ∧
      ∀ (σ : K ≃ₐ[k] K), σ ≠ 1 → ∃ θ : d.Vertex ≃ d.Vertex,
        (∀ a c, d.cartan (θ a) (θ c) = d.cartan a c) ∧
        ∀ a, characterLattice.congr s.symm (d.rootRestriction (θ a).val) =
          -characterLattice.galoisRepresentation k K T σ
            (characterLattice.congr s.symm (d.rootRestriction a.val)) := by
  classical
  let Ω := SeparableClosure K
  let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsSepClosure k Ω := ⟨inferInstance, Algebra.IsSeparable.trans k K Ω⟩
  let bΩ := algebraBaseMap k Ω
  let j := algebraBaseMap K Ω
  let hGK := isSemisimpleFieldExtension k K G d₀.isSemisimple
  have hG := d₀.isSemisimple.isConnectedReductive
  have := hG.smooth
  obtain ⟨U, u, f, hu, hf⟩ := EnvelopeInfiniteReduction.exists_isMaximalTorus_factor G i hT hi
  let f₀ := Additive.ofMul f
  let fΩ := (CommGroupScheme.baseChange bΩ).map f₀
  let fK := (CommGroupScheme.baseChange b).map f₀
  have hGΩ := connectedReductiveFieldExtensionStatement k Ω G hG
  have huΩ := (maximalTorusBaseChange k Ω G U u hu.1 hu.2.1).mp hu
  have huK := (maximalTorusBaseChange k K G U u hu.1 hu.2.1).mp hu
  have hUΩ : IsSplitTorus ((CommGroupScheme.baseChange bΩ).obj U).toGrp :=
    SplittingAssembly.isSplit_of_isSepClosed_of_prerequisites
      Langlands.CoalgebraDescent.separablyClosedGroupLikeSpanning _
      (IsTorus.baseChange_of_isAlgebraic k Ω U.toGrp hu.1)
  obtain ⟨I, hI, P, hP, hred⟩ := rootDatumExistence Ω _ hGΩ _ hUΩ _ huΩ
  let Eχ := (characterLattice.baseChangeEquiv j (Tₖ T) hiK.1.1).trans
    (characterLattice.congr (torusTowerIso k K Ω T).symm)
  let restriction := Eχ.symm.toAddMonoidHom.comp (characterLattice.precompose fΩ)
  let νΩ := cocharacterLattice.towerExtension k K Ω T ν ≫ fΩ
  have hEχ (χ : characterLattice (Tₖ T)) : Eχ χ =
      StarActionFiniteStage.towerCharacterOf b j T bΩ (Lie.algebraBaseMap_tower (k := k)) χ :=
    rfl
  have hpair (a : I) : P.root' a νΩ = latticePairing (Tₖ T) (restriction (P.root a)) ν := by
    change P.toLinearMap (P.root a) (cocharacterLattice.towerExtension k K Ω T ν ≫ fΩ) = _
    rw [hP.1]
    calc
      latticePairing _ (P.root a) (cocharacterLattice.towerExtension k K Ω T ν ≫ fΩ) =
          latticePairing _ (fΩ ≫ P.root a) (cocharacterLattice.towerExtension k K Ω T ν) := by
        rw [latticePairing_apply, latticePairing_apply, Category.assoc]
      _ = _ := by
        have he : Eχ (restriction (P.root a)) = fΩ ≫ P.root a :=
          Eχ.apply_symm_apply _
        rw [← he, hEχ, cocharacterLattice.pairing_towerExtension]
  let := Fintype.ofFinite I
  let := hred
  obtain ⟨νreg, hνreg, hface⟩ := RootDatumCoweightFace.exists_regular_refinement P νΩ
  let Δ := IsRootDatumOf.regularCocharacterBase k Ω (P := P) νreg hνreg
  have hΔ (a : I) : Δ.IsPos a ↔ 0 < P.root' a νreg := by
    rw [IsRootDatumOf.regularCocharacterBase_isPos k Ω u hP νreg hνreg a, ← hP.1]
  let p : GaloisPinningData k Ω G :=
    { torus := U
      inclusion := u
      isConnectedReductive := hGΩ
      isSplitTorus := hUΩ
      isMaximalTorus := huΩ
      rootIndex := I
      finiteRootIndex := hI
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := Δ
      pinning := RootPinning.ofSplitMaximalTorus hGΩ hUΩ _ huΩ P hP Δ }
  let q := p.baseChange K
  have hr (a : I) :
      absoluteRootRestriction q (Tₖ T) hiK.1.1 fK a = restriction (P.root a) := by
    apply Eχ.injective
    rw [hEχ]
    change (torusTowerIso k K Ω T).hom ≫ characterLattice.baseChange j (Tₖ T)
      ((characterLattice.baseChangeEquiv j (Tₖ T) hiK.1.1).symm
        ((CommGroupScheme.baseChange j).map fK ≫ q.rootDatum.root a)) = _
    rw [← characterLattice.baseChangeEquiv_apply j (Tₖ T) hiK.1.1, AddEquiv.apply_symm_apply]
    change (torusTowerIso k K Ω T).hom ≫
      ((CommGroupScheme.baseChange j).map fK ≫ (torusTowerIso k K Ω U).inv ≫ P.root a) =
        Eχ (Eχ.symm (fΩ ≫ P.root a))
    rw [Eχ.apply_symm_apply, ← Category.assoc,
      ← torusTowerIso_hom_naturality k K Ω f₀, Category.assoc, Iso.hom_inv_id_assoc]
  have hsq : CommGroupScheme.groupHom fK ≫ q.inclusion = (B).map i := by
    change (B).map f ≫ (B).map u = _
    rw [← Functor.map_comp, hf]
  have hr0 (a : I) (ha : restriction (P.root a) ≠ 0) : P.root' a νΩ ≠ 0 := by
    let χ := restriction (P.root a)
    apply (hpair a).symm ▸ hν χ ?_
    rw [← hsq]
    apply (mem_roots_iff_exists_splittingField_restriction hiK.1.1 q.isSplitTorus
      fK q.inclusion χ).mpr
    refine ⟨ha, q.rootDatum.root a, ?_, ?_⟩
    · rw [← q.isRootDatum.2.1]
      exact ⟨a, rfl⟩
    · change _ = characterLattice.baseChange j (Tₖ T) (restriction (P.root a))
      rw [← hr a, ← characterLattice.baseChangeEquiv_apply j (Tₖ T) hiK.1.1]
      exact (AddEquiv.apply_symm_apply (characterLattice.baseChangeEquiv j (Tₖ T) hiK.1.1) _).symm
  have hpos (a : I) : q.base.IsPos a ↔ Δ.IsPos a := by
    exact RootDatumFaceTransport.isPos_map_iff (p.baseChangeRootDatumEquiv K)
      p.toSplitPinning.base a
  let d : TitsIndexData Gₖ :=
    { isSemisimple := hGK
      pinning := q
      maximalTorus := huK
      splitTorus := Tₖ T
      splitInclusion := (B).map i
      maximalSplit := hiK
      torusMap := fK
      square := hsq
      positiveCocharacter := ν
      generic := hν
      compatible := fun a ha => (hpos a).trans
        ((hΔ a).trans ((hface a (hr0 a (hr a ▸ ha))).trans (by rw [hpair a, hr a]))) }
  let z : SeparableClosure k ≃ₐ[k] Ω := IsSepClosure.equiv k _ _
  let : Algebra (SeparableClosure k) Ω := z.toRingHom.toAlgebra
  have hz : algebraBaseMap (SeparableClosure k) Ω ≫ algebraBaseMap k (SeparableClosure k) =
      bΩ := by
    simp only [algebraBaseMap, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change z (algebraMap k (SeparableClosure k) x) = _
    exact z.commutes x
  obtain ⟨p₀, ε, hε, -⟩ := StarActionFiniteStage.exists_stage p hz
    (GaloisPinningData.isSplitTorus_separableClosure U hu.1)
  obtain ⟨_, _, ζ, _, _, hζ, -⟩ := StarActionIndependence.starActionIndependence
    k (SeparableClosure k) G p₀ d₀.pinning
  let v : Δ.support ≃ d₀.Vertex := (ζ.comp ε.symm).indexEquiv.subtypeEquiv
    (fun a => by
      have h := hε (ε.indexEquiv.symm a)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans (hζ (ε.indexEquiv.symm a)))
  let vK : Δ.support ≃ d.Vertex := (p.baseChangeRootDatumEquiv K).indexEquiv.subtypeEquiv
    (p.mem_baseChange_base_support_iff K)
  let e : d.Vertex ≃ Fin 6 := vK.symm.trans (v.trans e₀)
  refine ⟨d, Iso.refl _, e, ?_, by simp [d], ?_, ?_⟩
  · change (𝟙 _) ≫ (B).map i = (B).map i
    exact Category.id_comp _
  · intro a c
    obtain ⟨a, rfl⟩ := vK.surjective a
    obtain ⟨c, rfl⟩ := vK.surjective c
    calc
      d.cartan (vK a) (vK c) = P.pairing a.val c.val :=
        (p.baseChangeRootDatumEquiv K).toHom.pairing
      _ = d₀.cartan (v a) (v c) := (ζ.comp ε.symm).toHom.pairing.symm
      _ = _ := by simpa [e] using h₀ (v a) (v c)
  intro σ hσ
  let τ := σ.liftNormal Ω
  have hτ := σ.liftNormal_commutes Ω
  let A : P.Aut := p.galoisAction τ
  let δ : P.Aut := RootDatumNegation.negAut P * A
  have hντ : cocharacterLattice.galoisRepresentation k Ω U τ νΩ = -νΩ := by
    change cocharacterLattice.galoisRepresentation k Ω U τ
      (cocharacterLattice.towerExtension k K Ω T ν ≫
        (CommGroupScheme.baseChange bΩ).map f₀) = _
    rw [cocharacterLattice.galoisRepresentation_postcompose,
      ← cocharacterLattice.towerExtension_galois k K Ω T hiK.1.1 σ τ hτ, hopp σ hσ,
      map_neg, Preadditive.neg_comp]
  have hδ : δ.coweightEquiv νΩ = νΩ := by
    change cocharacterLattice.galoisRepresentation k Ω U τ⁻¹ (-νΩ) = νΩ
    rw [← hντ]
    exact Representation.inv_self_apply _ _ _
  have hkill (a : I) (ha : P.root' a νΩ = 0) : restriction (P.root a) = 0 :=
    not_ne_iff.mp (fun h => hr0 a h ha)
  let : Finite P.weylGroup := p.toSplitPinning.finite_rootDatum_weylGroup
  obtain ⟨θ, hθ, hres⟩ :=
    exists_cartanEquiv_of_fixed_coweight P Δ νΩ νreg hνreg hΔ hface restriction hkill δ hδ
  have hgal (χ : characterLattice ((CommGroupScheme.baseChange bΩ).obj U)) :
      restriction (characterLattice.galoisRepresentation k Ω U τ χ) =
        characterLattice.galoisRepresentation k K T σ (restriction χ) := by
    apply Eχ.injective
    change Eχ (Eχ.symm (fΩ ≫ characterLattice.galoisRepresentation k Ω U τ χ)) = _
    rw [Eχ.apply_symm_apply, ← characterLattice.galoisRepresentation_precompose,
      hEχ, towerCharacter_galois T σ τ hτ, ← hEχ]
    change _ = characterLattice.galoisRepresentation k Ω T τ
      (Eχ (Eχ.symm (fΩ ≫ χ)))
    rw [Eχ.apply_symm_apply]
  let θK := vK.symm.trans (θ.trans vK)
  refine ⟨θK, ?_, ?_⟩
  · intro a c
    obtain ⟨a, rfl⟩ := vK.surjective a
    obtain ⟨c, rfl⟩ := vK.surjective c
    simp only [θK, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact ((p.baseChangeRootDatumEquiv K).toHom.pairing.trans (hθ a c)).trans
      (p.baseChangeRootDatumEquiv K).toHom.pairing.symm
  · intro a
    obtain ⟨a, rfl⟩ := vK.surjective a
    simp only [θK, Equiv.trans_apply, Equiv.symm_apply_apply]
    change absoluteRootRestriction q (Tₖ T) hiK.1.1 fK (θ a).val =
      -characterLattice.galoisRepresentation k K T σ
        (absoluteRootRestriction q (Tₖ T) hiK.1.1 fK a.val)
    rw [hr, hr, hres]
    change restriction (-(characterLattice.galoisRepresentation k Ω U τ (P.root a.val))) = _
    rw [map_neg, hgal]

/-- The relative simple roots retained in the Levi enlargement after deleting
the restrictions of Bourbaki's `α₂` and `α₄`. -/
def TitsIndexData.simpleRelativeRootsExceptE6Marks
    {L : Type u} [Field L] {H : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (d : TitsIndexData H) (e : d.Vertex ≃ Fin 6) :
    Set (characterLattice d.splitTorus) :=
  simpleRelativeRoots d.splitInclusion d.positiveCocharacter \
    {d.rootRestriction (e.symm 1).val, d.rootRestriction (e.symm 3).val}

private theorem TitsIndexData.finite_simpleRelativeRootsExceptE6Marks
    {L : Type u} [Field L] {H : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (d : TitsIndexData H) (e : d.Vertex ≃ Fin 6) :
    (d.simpleRelativeRootsExceptE6Marks e).Finite :=
  (d.maximalSplit.1.1.finite_simpleRelativeRoots d.splitInclusion d.positiveCocharacter).sdiff

variable [CharZero k] [CharZero K] [FiniteDimensional k K]

set_option maxHeartbeats 1500000 in
/-- For an opposite minimal-parabolic Levi in type `E₆`, the connected common
kernel of the simple relative roots other than the two marked restrictions is
Galois-stable. Its descended torus has a closed centralizer through which the
original Levi factors. The actual numbered index gives the simple roots in
the chamber of the original minimal parabolic. -/
theorem IsQuadraticOppositeMinimalParabolicLevi.exists_E6LeviFace
    (d₀ : TitsIndexData G) (e₀ : d₀.Vertex ≃ Fin 6)
    (h₀ : ∀ a c, d₀.cartan a c = CartanMatrix.E 6 (e₀ a) (e₀ c))
    (hmarks : ∀ (d : TitsIndexData Gₖ) (e : d.Vertex ≃ Fin 6),
      (∀ a c, d.cartan a c = CartanMatrix.E 6 (e a) (e c)) →
      e.symm 1 ∈ d.distinguishedVertices ∧ e.symm 3 ∈ d.distinguishedVertices)
    {C : GroupScheme (Spec (CommRingCat.of k))} {t : C ⟶ G}
    (ht : IsQuadraticOppositeMinimalParabolicLevi K t) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
      (ν : cocharacterLattice (Tₖ T)) (d : TitsIndexData Gₖ)
      (s : (Tₖ T) ≅ d.splitTorus) (e : d.Vertex ≃ Fin 6)
      (hmax : IsMaximalSplitTorus (T := Tₖ T) ((B).map i)),
      letI : IsAffineHom (Tₖ T).X.hom := hmax.1.1.isAffineHom
      letI : Smooth (Tₖ T).X.hom := hmax.1.1.smooth
      let J := characterLattice.congr s.symm '' d.simpleRelativeRootsExceptE6Marks e
      letI : Finite J := ((d.finite_simpleRelativeRootsExceptE6Marks e).image _).to_subtype
      IsTorus T.toGrp ∧ IsClosedSubgroup i ∧
      CommGroupScheme.groupHom s.hom ≫ d.splitInclusion = (B).map i ∧
      ν ≫ s.hom = d.positiveCocharacter ∧
      (∀ a c, d.cartan a c = CartanMatrix.E 6 (e a) (e c)) ∧
      (e.symm 1 ∈ d.distinguishedVertices ∧ e.symm 3 ∈ d.distinguishedVertices) ∧
      torusCentralizer (T := Tₖ T) ((B).map i) = SubgroupFunctor.range ((B).map t) ∧
      (∃ (σ : K ≃ₐ[k] K) (P : GroupScheme (Spec (CommRingCat.of K))) (p : P ⟶ Gₖ),
        σ ≠ 1 ∧ IsMinimalParabolicSubgroup p ∧
        Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ (B).map i) = SubgroupFunctor.range p ∧
        SubgroupFunctor.range p ⊓ SubgroupFunctor.range (radicalGaloisHom p σ) =
          SubgroupFunctor.range ((B).map t)) ∧
      (∀ σ : K ≃ₐ[k] K, SubgroupFunctor.range
          (radicalGaloisHom (G := T.toGrp) (RelativeRoot.connectedCommonKernelι (T := Tₖ T) J) σ) =
        SubgroupFunctor.range (RelativeRoot.connectedCommonKernelι (T := Tₖ T) J)) ∧
      ∃ (S₁ : CommGroupScheme (Spec (CommRingCat.of k))) (j : S₁.toGrp ⟶ T.toGrp)
        (r : (B).obj S₁.toGrp ≅ RelativeRoot.connectedCommonKernel (T := Tₖ T) J)
        (C₁ : GroupScheme (Spec (CommRingCat.of k))) (c : C₁ ⟶ G) (f : C ⟶ C₁),
        IsTorus S₁.toGrp ∧ IsClosedSubgroup j ∧
        (B).map j = r.hom ≫ RelativeRoot.connectedCommonKernelι (T := Tₖ T) J ∧
        (torusCentralizer (j ≫ i)).IsRepresentedBy c ∧ IsClosedSubgroup c ∧ f ≫ c = t := by
  classical
  obtain ⟨T, i, ν, hT, hi, hmax, hC, hν, hopp, hpar⟩ :=
    ht.exists_oppositeSplitComponent d₀.isSemisimple.isConnectedReductive
  obtain ⟨d, s, e, hs, hνs, hcart, hsign⟩ :=
    exists_signedE6TitsIndex d₀ e₀ h₀ T i ν hT hi hmax hν hopp
  obtain ⟨o, ho⟩ := (titsIndexRelativeSimpleRoots K Gₖ d).2
  have hsimple (χ : characterLattice d.splitTorus) :
      χ ∈ simpleRelativeRoots d.splitInclusion d.positiveCocharacter ↔
        ∃ a : d.Vertex, a ∈ d.distinguishedVertices ∧ d.rootRestriction a.val = χ := by
    constructor
    · intro hχ
      obtain ⟨q, hq⟩ := o.surjective ⟨χ, hχ⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      exact ⟨a.val, a.property, (ho a).symm.trans (congrArg Subtype.val hq)⟩
    · rintro ⟨a, ha, rfl⟩
      rw [← ho ⟨a, ha⟩]
      exact (o (d.orbitClass ⟨a, ha⟩)).property
  let χTransport := characterLattice.congr s.symm
  let J := χTransport '' d.simpleRelativeRootsExceptE6Marks e
  let ρ := characterLattice.galoisRepresentation k K T
  have hJ (σ : K ≃ₐ[k] K) (χ : characterLattice (Tₖ T)) (hχ : χ ∈ J) :
      ρ σ χ ∈ J ∨ -(ρ σ χ) ∈ J := by
    by_cases hσ : σ = 1
    · subst σ
      left
      rwa [map_one]
    right
    obtain ⟨θ, hθ, hrestrict⟩ := hsign σ hσ
    obtain ⟨h₁, h₃⟩ := cartanE6_fixes_marks (fun n => e (θ (e.symm n))) (fun m n => by
      calc
        _ = d.cartan (θ (e.symm m)) (θ (e.symm n)) := (hcart _ _).symm
        _ = d.cartan (e.symm m) (e.symm n) := hθ _ _
        _ = _ := by simp only [hcart, Equiv.apply_symm_apply])
    have hθ₁ : θ (e.symm 1) = e.symm 1 := e.injective (h₁.trans (e.apply_symm_apply 1).symm)
    have hθ₃ : θ (e.symm 3) = e.symm 3 := e.injective (h₃.trans (e.apply_symm_apply 3).symm)
    obtain ⟨x, hx, rfl⟩ := hχ
    obtain ⟨a, ha, rfl⟩ := (hsimple x).mp hx.1
    have hinj : Function.Injective (fun y => -(ρ σ y)) :=
      neg_injective.comp (ρ.apply_bijective σ).injective
    have hdistinguished : θ a ∈ d.distinguishedVertices := by
      change d.rootRestriction (θ a).val ≠ 0
      intro hz
      change d.rootRestriction a.val ≠ 0 at ha
      apply ha
      apply χTransport.injective
      apply hinj
      change -(ρ σ (χTransport (d.rootRestriction a.val))) = -(ρ σ (χTransport 0))
      rw [← hrestrict a, hz]
      simp only [AddEquiv.map_zero, LinearMap.map_zero, neg_zero]
    have hkeep (v : d.Vertex) (hv : θ v = v)
        (heq : d.rootRestriction (θ a).val = d.rootRestriction v.val) :
        d.rootRestriction a.val = d.rootRestriction v.val := by
      apply χTransport.injective
      apply hinj
      change -(ρ σ (χTransport (d.rootRestriction a.val))) =
        -(ρ σ (χTransport (d.rootRestriction v.val)))
      rw [← hrestrict a, ← hrestrict v, hv, heq]
    refine ⟨d.rootRestriction (θ a).val, ⟨(hsimple _).mpr ⟨θ a, hdistinguished, rfl⟩, ?_⟩,
      hrestrict a⟩
    intro hbad
    apply hx.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbad ⊢
    exact hbad.imp (hkeep _ hθ₁) (hkeep _ hθ₃)
  let : IsAffineHom T.X.hom := hi.isAffineHom_source
  let : Smooth T.X.hom := hT.smooth
  let : LocallyOfFiniteType T.X.hom := inferInstance
  let : Finite J := ((d.finite_simpleRelativeRootsExceptE6Marks e).image χTransport).to_subtype
  have hspan := RelativeRoot.span_map_eq_of_signed_stability T J hJ
  exact ⟨T, i, ν, d, s, e, hmax, hT, hi, hs, hνs, hcart, hmarks d e hcart, hC, hpar,
    RelativeRoot.range_galoisTranslate_connectedCommonKernelι T J hmax.1.1 hspan,
    RelativeRoot.exists_factor_through_connectedCommonKernelCentralizer T J hmax.1.1 hspan
      t i hC.symm.le⟩

end QuadraticE6Face

end Langlands.GroupScheme
