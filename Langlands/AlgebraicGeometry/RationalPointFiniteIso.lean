import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Langlands.AlgebraicGeometry.ClosedRationalPoints
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeMaps
import Langlands.AlgebraicGeometry.PointTopology.SchemePoints
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeTopologyFamily
import Langlands.CommutativeAlgebra.FiniteBijectivePoints
import Langlands.AlgebraicGeometry.EtaleNormalLocallyIrreducible
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks
import Langlands.AlgebraicGeometry.OpenUnramifiedSmoothEtale

/-! # Morphisms that are injective or bijective on rational points over an algebraically
closed field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry

open PointTopology

variable {K : Type u} [Field K] [IsAlgClosed K] {X Z : Over (Spec (CommRingCat.of K))}

/-- If a morphism locally of finite type between schemes locally of finite type over an
algebraically closed field is injective on rational points, then its fibre through a closed
point is that point. -/
theorem preimage_singleton_eq_of_injective_rationalPoints [LocallyOfFiniteType X.hom]
    (π : Z ⟶ X) [LocallyOfFiniteType π.left]
    (hπ : Function.Injective fun p : RationalPoint K Z => p ≫ π)
    (z : Z.left) (hz : IsClosed {z}) : π.left ⁻¹' {π.left z} = {z} := by
  have hZ : LocallyOfFiniteType Z.hom := by
    rw [← Over.w π]
    infer_instance
  obtain ⟨pz, hpz⟩ := ClosedRationalPoints.exists_rationalPoint_of_isClosed z hz
  have hx : IsClosed {π.left z} := by
    have h := ClosedRationalPoints.isClosed_rationalPoint (pz ≫ π)
    change IsClosed {π.left (pz.left (IsLocalRing.closedPoint K))} at h
    rwa [hpz] at h
  refine subset_antisymm ?_ (by simp)
  have hsub := ClosedRationalPoints.subset_singleton_of_rationalPoints
    (hx.preimage π.left.continuous).isLocallyClosed pz fun x hxF => by
      apply hπ
      apply Over.OverMorphism.ext
      apply ext_of_apply_closedPoint_eq X.hom (Over.w (x ≫ π)) (Over.w (pz ≫ π))
      change π.left (x.left (IsLocalRing.closedPoint K)) =
        π.left (pz.left (IsLocalRing.closedPoint K))
      rw [hpz]
      exact hxF
  rwa [hpz] at hsub

/-- A morphism locally of finite type between schemes locally of finite type over an
algebraically closed field that is injective on rational points is locally quasi-finite. -/
theorem locallyQuasiFinite_of_injective_rationalPoints [LocallyOfFiniteType X.hom]
    (π : Z ⟶ X) [LocallyOfFiniteType π.left]
    (hπ : Function.Injective fun p : RationalPoint K Z => p ≫ π) :
    LocallyQuasiFinite π.left := by
  have hZ : LocallyOfFiniteType Z.hom := by
    rw [← Over.w π]
    infer_instance
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  by_contra hne
  have hS : ((π.left.quasiFiniteLocus : Set Z.left)ᶜ).Nonempty := by
    by_contra hS
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hS
    exact hne (SetLike.coe_injective (by simpa using hS))
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints hS
    π.left.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  apply hz
  rw [SetLike.mem_coe, Scheme.Hom.mem_quasiFiniteLocus,
    Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  have hs : Subsingleton (π.left ⁻¹' {π.left z}) := by
    rw [preimage_singleton_eq_of_injective_rationalPoints π hπ z hzc]
    infer_instance
  have : Subsingleton (π.left.fiber (π.left z)) :=
    (π.left.fiberHomeo (π.left z)).toEquiv.subsingleton
  convert isOpen_univ
  exact Set.eq_univ_of_forall fun y => Subsingleton.elim y _

/-- A finite morphism of affine schemes over an algebraically closed field of characteristic
zero, from a reduced scheme to a scheme whose coordinate ring is a finitely generated integrally
closed domain, is an isomorphism as soon as it is bijective on rational points. -/
theorem isIso_left_of_bijective_ringPoints_of_isAffine [CharZero K]
    {U V : Over (Spec (CommRingCat.of K))} [IsAffine U.left] [IsAffine V.left]
    [IsReduced V.left] (f : V ⟶ U) [IsFinite f.left]
    [IsDomain (AffineCoordinateRing K U)] [IsIntegrallyClosed (AffineCoordinateRing K U)]
    [Algebra.FiniteType K (AffineCoordinateRing K U)]
    (hf : Function.Bijective fun p : RingPoint K V K => p ≫ f) : IsIso f.left := by
  classical
  let A := AffineCoordinateRing K U
  let B := AffineCoordinateRing K V
  let φ : A →ₐ[K] B := affineCoordinatePullback K f
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Module.Finite A B := f.left.finite_app ⊤ (isAffineOpen_top _)
  have : _root_.IsReduced B := inferInstanceAs (_root_.IsReduced Γ(V.left, ⊤))
  let g : A →ₐ[K] B := IsScalarTower.toAlgHom K A B
  have key : ∀ q : RingPoint K V K, affineSchemePointEquiv K U K (q ≫ f) =
      (affineSchemePointEquiv K V K q : B →ₐ[K] K).comp g := fun q => by
    rw [affineSchemePointEquiv_natural]
    rfl
  have hpts : Function.Bijective fun χ : B →ₐ[K] K => χ.comp g := by
    have hfun : (fun χ : B →ₐ[K] K => χ.comp g) =
        (affineSchemePointEquiv K U K) ∘ (fun p => p ≫ f) ∘
          (affineSchemePointEquiv K V K).symm := by
      funext χ
      exact ((key _).trans (congrArg (fun ψ : B →ₐ[K] K => ψ.comp g)
        (Equiv.apply_symm_apply (affineSchemePointEquiv K V K) χ))).symm
    rw [hfun]
    exact (Equiv.bijective _).comp (hf.comp (Equiv.bijective _))
  have hbij : Function.Bijective (algebraMap A B) :=
    CommutativeAlgebra.FiniteBijectivePoints.bijective_algebraMap_of_bijective_points hpts
  have : IsIso f.left.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (arrowIsoSpecΓOfIsAffine f.left)).mpr (inferInstanceAs (IsIso (Spec.map f.left.appTop)))

omit [IsAlgClosed K] in
/-- Rational points in the two conventions: postcomposition with a morphism is bijective on
`K`-valued points as soon as it is bijective on rational points. -/
theorem bijective_ringPoint_of_bijective_rationalPoint (π : Z ⟶ X)
    (hπ : Function.Bijective fun p : RationalPoint K Z => p ≫ π) :
    Function.Bijective fun p : RingPoint K Z K => p ≫ π := by
  have h : (fun p : RingPoint K Z K => p ≫ π) =
      rationalPointEquiv K X ∘ (fun p : RationalPoint K Z => p ≫ π) ∘
        (rationalPointEquiv K Z).symm := by
    funext p
    simp only [Function.comp_apply, rationalPointEquiv_natural, Equiv.apply_symm_apply]
  rw [h]
  exact (Equiv.bijective _).comp (hπ.comp (Equiv.bijective _))

omit [IsAlgClosed K] in
/-- If postcomposition with `π` is bijective on `S`-valued points, then so is
postcomposition with the restriction of `π` over an open subscheme of the target. -/
theorem bijective_comp_openOver_restrict (π : Z ⟶ X) (S : Type u) [CommRing S] [Algebra K S]
    (hπ : Function.Bijective fun p : RingPoint K Z S => p ≫ π) (U : X.left.Opens)
    (f : openOver K Z (π.left ⁻¹ᵁ U) ⟶ openOver K X U)
    (hf : f ≫ openOverι K X U = openOverι K Z (π.left ⁻¹ᵁ U) ≫ π) :
    Function.Bijective fun p : RingPoint K (openOver K Z (π.left ⁻¹ᵁ U)) S => p ≫ f := by
  constructor
  · rintro (p : ringTest K S ⟶ openOver K Z (π.left ⁻¹ᵁ U))
      (q : ringTest K S ⟶ openOver K Z (π.left ⁻¹ᵁ U)) hpq
    have h1 : (p ≫ f) ≫ openOverι K X U = (q ≫ f) ≫ openOverι K X U :=
      congrArg (· ≫ openOverι K X U) hpq
    rw [Category.assoc, Category.assoc, hf, ← Category.assoc, ← Category.assoc] at h1
    exact openPointMap_injective K Z S _ (hπ.1 h1)
  · rintro (q : ringTest K S ⟶ openOver K X U)
    obtain ⟨(p : ringTest K S ⟶ Z), hp⟩ := hπ.2 (q ≫ openOverι K X U)
    have hp' : p ≫ π = q ≫ openOverι K X U := hp
    have hrange : Set.range p.left ⊆ π.left ⁻¹ᵁ U := by
      rintro _ ⟨z, rfl⟩
      have hz : (p ≫ π).left z = (q ≫ openOverι K X U).left z := by rw [hp']
      change (p ≫ π).left z ∈ U
      rw [hz]
      exact (q.left z).property
    set p' : ringTest K S ⟶ openOver K Z (π.left ⁻¹ᵁ U) := openPointLift K Z S _ p hrange
    have hlift : p' ≫ openOverι K Z (π.left ⁻¹ᵁ U) = p := openPointMap_lift K Z S _ p hrange
    refine ⟨p', ?_⟩
    apply openPointMap_injective K X S U
    change (p' ≫ f) ≫ openOverι K X U = q ≫ openOverι K X U
    rw [Category.assoc, hf, ← Category.assoc, hlift, hp']

/-- **Finite morphisms onto smooth schemes that are bijective on rational points.** Over an
algebraically closed field of characteristic zero, a finite morphism from a reduced scheme to a
smooth scheme is an isomorphism as soon as it is bijective on rational points. -/
theorem isIso_of_isFinite_of_bijective_rationalPoints [CharZero K] [Smooth X.hom]
    [IsReduced Z.left] (π : Z ⟶ X) [IsFinite π.left]
    (hπ : Function.Bijective fun p : RationalPoint K Z => p ≫ π) : IsIso π.left := by
  have hπ' := bijective_ringPoint_of_bijective_rationalPoint π hπ
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  -- every point has an irreducible affine open neighbourhood
  have hnbhd : ∀ x : X.left, ∃ U : X.left.Opens,
      IsAffineOpen U ∧ x ∈ U ∧ IrreducibleSpace U := by
    intro x
    let c : _root_.ConnectedComponents X.left := ConnectedComponents.mk x
    have : IsIntegral (componentScheme X.left c) :=
      componentScheme_isIntegral_of_smooth X.left X.hom c
    have hW : IsIrreducible (componentOpen X.left c : Set X.left) :=
      isIrreducible_iff_irreducibleSpace.mpr
        (inferInstanceAs (IrreducibleSpace (componentScheme X.left c)))
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
      X.left.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ componentOpen X.left c from rfl) (componentOpen X.left c).isOpen
    exact ⟨U, hU, hxU, isIrreducible_iff_irreducibleSpace.mp
      ⟨⟨x, hxU⟩, hW.2.open_subset U.isOpen hUW⟩⟩
  choose U hU hxU hUirr using hnbhd
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) U
    (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩) fun x => ?_
  have : IsAffine (U x) := hU x
  have : IsAffine (π.left ⁻¹ᵁ U x) := (hU x).preimage π.left
  let f : openOver K Z (π.left ⁻¹ᵁ U x) ⟶ openOver K X (U x) :=
    Over.homMk (π.left ∣_ U x) (by
      change (π.left ∣_ U x) ≫ (U x).ι ≫ X.hom = (π.left ⁻¹ᵁ U x).ι ≫ Z.hom
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w π])
  have hf : f ≫ openOverι K X (U x) = openOverι K Z (π.left ⁻¹ᵁ U x) ≫ π :=
    Over.OverMorphism.ext (morphismRestrict_ι π.left (U x))
  have : IsAffine (openOver K Z (π.left ⁻¹ᵁ U x)).left :=
    inferInstanceAs (IsAffine (π.left ⁻¹ᵁ U x))
  have : IsReduced (openOver K Z (π.left ⁻¹ᵁ U x)).left :=
    inferInstanceAs (IsReduced (π.left ⁻¹ᵁ U x).toScheme)
  have : IsFinite f.left := inferInstanceAs (IsFinite (π.left ∣_ U x))
  have : IrreducibleSpace (U x).toScheme := hUirr x
  have : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
  have hst : HasNormalStalks (U x).toScheme :=
    smoothNormalDomainStalks (CommRingCat.of K) ((U x).ι ≫ X.hom) inferInstance
  have : Nonempty (⊤ : (U x).toScheme.Opens) := ⟨⟨⟨x, hxU x⟩, trivial⟩⟩
  obtain ⟨hdom, hic⟩ := EtaleNormalLocallyIrreducible.isDomain_isIntegrallyClosed_sections hst
    (isAffineOpen_top (U x).toScheme)
  have : IsDomain (AffineCoordinateRing K (openOver K X (U x))) := hdom
  have : IsIntegrallyClosed (AffineCoordinateRing K (openOver K X (U x))) := hic
  have : Algebra.FiniteType K (AffineCoordinateRing K (openOver K X (U x))) :=
    (affineCoordinate_finiteType_iff K (openOver K X (U x))).mpr
      (inferInstanceAs (LocallyOfFiniteType ((U x).ι ≫ X.hom)))
  exact isIso_left_of_bijective_ringPoints_of_isAffine f
    (bijective_comp_openOver_restrict π K hπ' (U x) f hf)

end Langlands.AlgebraicGeometry
