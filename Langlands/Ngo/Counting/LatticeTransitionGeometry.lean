import Langlands.Ngo.Counting.LatticeTransition
import Langlands.GroupScheme.KernelPair
import Langlands.GroupScheme.ConnectedFieldOpenProduct
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleQuasiFinite
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointDescent
import Langlands.GroupScheme.FieldSeparatedProof
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Langlands.AlgebraicGeometry.FiniteEtaleSourceUnramified
import Langlands.AlgebraicGeometry.SmoothEtaleSourceDescentProof

/-! # Geometry of a comparison of represented lattice quotients -/

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding kernel
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting.LatticeTransition

open Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology

universe u

/-- Étaleness can be checked after precomposition with a surjective étale map. -/
private theorem etaleAfterCover {W X S : Scheme.{u}} (p : W ⟶ X) (g : X ⟶ S)
    [Etale p] [Surjective p] [Etale (p ≫ g)] : Etale g := by
  have : Smooth g := smoothEtaleSourceDescent W X S p g inferInstance inferInstance inferInstance
  have : Etale (sourceDiagonalComparison p g) := sourceDiagonalComparison_etale p g
  have : IsOpenImmersion (sourceDiagonalComparison p g) := IsOpenImmersion.of_flat_of_mono _
  let : MorphismProperty.IsStableUnderComposition (@Etale.{u}) :=
    (inferInstance : MorphismProperty.IsMultiplicative (@Etale.{u})).toIsStableUnderComposition
  let : MorphismProperty.IsStableUnderComposition (@Surjective.{u}) :=
    (inferInstance : MorphismProperty.IsMultiplicative (@Surjective.{u})).toIsStableUnderComposition
  have hc : (@Etale ⊓ @Surjective : MorphismProperty Scheme.{u}) (sourceDiagonalCover p g) :=
    ⟨MorphismProperty.pullbackMap (P := @Etale) (show Etale p from inferInstance)
      (show Etale p from inferInstance) rfl rfl,
     MorphismProperty.pullbackMap (P := @Surjective) (show Surjective p from inferInstance)
      (show Surjective p from inferInstance) rfl rfl⟩
  have : IsOpenImmersion (pullback.diagonal g) :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := @IsOpenImmersion) (Q := @Etale ⊓ @Surjective)
      (sourceDiagonalComparison_isPullback p g).flip hc inferInstance
  exact Etale.of_formallyUnramified_of_flat g

/-- The comparison inherits étaleness and surjectivity from the two projections. -/
theorem etaleComparison {S : Scheme.{u}} {X Y' Y : Over S}
    {p : X ⟶ Y'} {q : X ⟶ Y} {r : Y' ⟶ Y}
    [Etale p.left] [Surjective p.left] [Etale q.left] [Surjective q.left]
    (hr : p ≫ r = q) : Etale r.left ∧ Surjective r.left := by
  subst q
  have : Etale (p.left ≫ r.left) := inferInstanceAs (Etale (p ≫ r).left)
  have : Surjective (p.left ≫ r.left) := inferInstanceAs (Surjective (p ≫ r).left)
  exact ⟨etaleAfterCover p.left r.left, Surjective.of_comp p.left r.left⟩

variable {k : Type u} [Field k]

/-- Every point of an étale scheme over a field is hit by a geometric point. -/
private theorem coversPoints (X : Over (Spec (CommRingCat.of k))) [Etale X.hom] :
    Function.Surjective (fun p : RingPoint k X (AlgebraicClosure k) =>
      p.left (Classical.arbitrary (Spec (CommRingCat.of (AlgebraicClosure k))))) := by
  have := locallyQuasiFinite_of_etale X.hom
  have : IsLocallyArtinian X.left := .of_locallyQuasiFinite X.hom
  intro x
  let U : X.left.Opens := ⟨{x}, isOpen_discrete _⟩
  let Y : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ X.hom)
  let i : Y ⟶ X := Over.homMk U.ι rfl
  have : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))
  have : Nonempty Y.left := ⟨⟨x, rfl⟩⟩
  obtain ⟨y⟩ := FiniteFieldTorsorPoint.nonempty_ringPoint_of_locallyOfFiniteType
    (X := Y) (AlgebraicClosure k)
  refine ⟨y ≫ i, ?_⟩
  exact (y.left (Classical.arbitrary (Spec (CommRingCat.of (AlgebraicClosure k))))).property

/-- The kernel pair of the comparison becomes a product with its kernel.
Finiteness therefore descends along the comparison itself. -/
theorem finiteOfFiniteKernel {A B : GroupScheme (Spec (CommRingCat.of k))} (p : A ⟶ B)
    [Etale p.hom.hom.left] [Surjective p.hom.hom.left]
    (h : Finite (affinePoints (kernel p) (CommAlgCat.of k (AlgebraicClosure k)))) :
    IsFinite p.hom.hom.left := by
  have : Etale (kernel p).X.hom := MorphismProperty.of_isPullback (P := @Etale)
    (kernel_isPullback_scheme p) inferInstance
  have := locallyQuasiFinite_of_etale (kernel p).X.hom
  have : Finite (RingPoint k (kernel p).X (AlgebraicClosure k)) := h
  have : Finite (kernel p).X.left := Finite.of_surjective _ (coversPoints (kernel p).X)
  have : QuasiCompact (kernel p).X.hom := (quasiCompact_iff_compactSpace _).mpr inferInstance
  have : IsFinite (kernel p).X.hom := IsFinite.of_locallyQuasiFinite _
  have hp : IsFinite (fst A.X (kernel p).X).left := by
    change IsFinite (pullback.fst A.X.hom (kernel p).X.hom)
    infer_instance
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsFinite) (Q := @Etale ⊓ @Surjective) (KernelPair.isPullback_scheme p)
    ⟨inferInstance, inferInstance⟩ hp

/-- A homomorphism from an étale group scheme is trivial if it kills every
geometric point. Its kernel is a surjective closed immersion into a reduced scheme. -/
private theorem trivialOfPoints {D B : GroupScheme (Spec (CommRingCat.of k))}
    [Etale D.X.hom] (f : D ⟶ B)
    (h : ∀ x : affinePoints D (CommAlgCat.of k (AlgebraicClosure k)), x ≫ f.hom.hom = 1) :
    f.hom.hom = 1 := by
  have : IsSeparated B.X.hom := fieldSeparated k B
  have : Surjective (kernelι f).hom.hom.left := by
    constructor
    intro y
    obtain ⟨x, rfl⟩ := coversPoints D.X y
    let z := (kernel_isPullback f).lift x (toUnit _) (h x)
    have hz : z ≫ (kernelι f).hom.hom = x := (kernel_isPullback f).lift_fst _ _ _
    let t := Classical.arbitrary (Spec (CommRingCat.of (AlgebraicClosure k)))
    exact ⟨z.left t, congrArg (fun g => g.left t) hz⟩
  have : AlgebraicGeometry.IsReduced D.X.left :=
    SmoothReducedProof.isReduced_of_smooth_over_field k _ D.X.hom
  have : IsIso (kernelι f).hom.hom.left := isIso_of_isClosedImmersion_of_surjective _
  have : Epi (kernelι f).hom.hom := Over.epi_of_epi_left _
  apply (cancel_epi (kernelι f).hom.hom).mp
  rw [MonObj.comp_one]
  exact (kernel_isPullback f).w

/-- A finite relative index bounds the geometric kernel via the map from
the coarse lattice induced by the fine projection. -/
private theorem finiteKernelOfIndex {A B C : Type u} [CommGroup A] [CommGroup B] [CommGroup C]
    (p : A →* B) (q : A →* C) (f : B →* C) (hs : Function.Surjective p)
    (h : ∀ x, f (p x) = q x) (hi : (p.ker.subgroupOf q.ker).FiniteIndex) : Finite f.ker := by
  let v : q.ker →* f.ker := (p.comp q.ker.subtype).codRestrict f.ker (by
    intro x
    change f (p x.val) = 1
    rw [h]
    exact x.property)
  have hv : Function.Surjective v := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := hs x
    exact ⟨⟨a, show q a = 1 from (h a).symm.trans hx⟩, rfl⟩
  have hle : p.ker.subgroupOf q.ker ≤ v.ker := by
    intro x hx
    exact Subtype.ext (show p x.val = 1 from hx)
  exact Finite.of_surjective _ (QuotientGroup.lift_surjective_of_surjective _ v hv hle)

variable {G Q' Q : CommGroupScheme (Spec (CommRingCat.of k))}
    {L' L : DiscreteSubgroup k G} {q' : G.toGrp ⟶ Q'.toGrp} {q : G.toGrp ⟶ Q.toGrp}

/-- The inclusion on geometric points makes the coarse quotient trivial
on the whole fine subgroup scheme. -/
theorem killsFine (hle : L'.points ≤ L.points) (hk : (geometricHom k G Q q).ker = L.points) :
    L'.incl.hom.hom ≫ q.hom.hom = 1 := by
  have := L'.étale
  apply trivialOfPoints (L'.incl ≫ q)
  intro x
  change x ≫ L'.incl.hom.hom ≫ q.hom.hom = 1
  rw [← Category.assoc]
  have hx : x ≫ L'.incl.hom.hom ∈ L.points := hle ⟨x, rfl⟩
  rw [← hk] at hx
  exact hx

/-- Finiteness of the comparison follows from finite index on geometric points. -/
theorem finiteComparison [Etale q'.hom.hom.left] [Surjective q'.hom.hom.left]
    [Etale q.hom.hom.left] [Surjective q.hom.hom.left]
    (hi : (L'.points.subgroupOf L.points).FiniteIndex)
    (hs : Function.Surjective (geometricHom k G Q' q'))
    (hk' : (geometricHom k G Q' q').ker = L'.points) (hk : (geometricHom k G Q q).ker = L.points)
    (f : Q'.toGrp ⟶ Q.toGrp) (hf : q'.hom.hom ≫ f.hom.hom = q.hom.hom) :
    IsFinite f.hom.hom.left ∧ Etale f.hom.hom.left ∧ Surjective f.hom.hom.left := by
  obtain ⟨he, hsurj⟩ := etaleComparison hf
  refine ⟨finiteOfFiniteKernel f ?_, he, hsurj⟩
  have hfin : Finite (geometricHom k Q' Q f).ker := by
    apply finiteKernelOfIndex (geometricHom k G Q' q') (geometricHom k G Q q) _ hs
    · intro x
      change (x ≫ q'.hom.hom) ≫ f.hom.hom = x ≫ q.hom.hom
      rw [Category.assoc, hf]
    · rwa [hk', hk]
  let e : affinePoints (kernel f) (CommAlgCat.of k (AlgebraicClosure k)) ≃*
      (geometricHom k Q' Q f).ker := kernelPointsEquiv f _
  exact Finite.of_injective e e.injective


open RelativeIdentityComponent

/-- A connected locally finite type group is covered by products of two
points of one affine neighbourhood of the identity. -/
private theorem compactConnected (H : GroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType H.X.hom] [ConnectedSpace H.X.left] : QuasiCompact H.X.hom := by
  obtain ⟨U, hU, hu, -⟩ := exists_isAffineOpen_mem_and_subset
    (show IdentityComponent.identityPoint H ∈ (⊤ : H.X.left.Opens) from trivial)
  let P : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ H.X.hom)
  let i : P ⟶ H.X := Over.homMk U.ι
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsAffine P.left := hU
  have : QuasiCompact P.hom := quasiCompact_of_compactSpace _
  have : CompactSpace (P ⊗ P).left :=
    inferInstanceAs (CompactSpace (pullback P.hom P.hom : Scheme.{u}))
  have hsurj := ConnectedFieldOpenProduct.surjective H i ⟨⟨_, hu⟩, rfl⟩
  have : CompactSpace H.X.left := by
    rw [← isCompact_univ_iff, ← hsurj.range_eq]
    exact isCompact_range (fieldOpenProduct H i).left.continuous
  exact quasiCompact_of_compactSpace _

/-- On a connected open subgroup the kernel is finite étale. Thus every
geometric point of this kernel has finite order. -/
private theorem monoConnected {H B : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType H.X.hom] [ConnectedSpace H.X.left] (j : H ⟶ B)
    [Etale j.hom.hom.left]
    (ht : ∀ x : affinePoints H (CommAlgCat.of k (AlgebraicClosure k)),
      x ≫ j.hom.hom = 1 → IsOfFinOrder x → x = 1) : Mono j.hom.hom := by
  have : IsSeparated B.X.hom := fieldSeparated k B
  have := compactConnected H
  have : QuasiCompact (kernel j).X.hom := by
    rw [← Over.w (kernelι j).hom.hom]
    infer_instance
  have : Etale (kernel j).X.hom := MorphismProperty.of_isPullback (P := @Etale)
    (kernel_isPullback_scheme j) inferInstance
  have := locallyQuasiFinite_of_etale (kernel j).X.hom
  have : IsFinite (kernel j).X.hom := IsFinite.of_locallyQuasiFinite _
  let A := CommAlgCat.of k (AlgebraicClosure k)
  have : Finite (affinePoints (kernel j) A) :=
    FiniteEtale.geometricFiberFinite (Spec.algebraMap k (AlgebraicClosure k))
      (FiniteEtale.cover (kernel j).X.hom)
  have hk : (kernelι j).hom.hom = 1 := by
    apply trivialOfPoints
    intro x
    apply ht
    · rw [Category.assoc, (kernel_isPullback j).w, ← Category.assoc, comp_toUnit]
      rfl
    · obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite x).exists_pow_eq_one
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
      rw [← MonObj.pow_comp, hpow, MonObj.one_comp]
  constructor
  intro T x y hxy
  have h : (x / y) ≫ j.hom.hom = 1 := by rw [GrpObj.div_comp, hxy, div_self']
  apply div_eq_one.mp
  let z := (kernel_isPullback j).lift (x / y) (toUnit _) h
  have hz : z ≫ (kernelι j).hom.hom = x / y := (kernel_isPullback j).lift_fst _ _ _
  rw [← hz, hk, MonObj.comp_one]

/-- An open immersion of groups onto an open subgroup of a connected
locally finite type group is surjective, by the same product argument. -/
private theorem isoConnected {H B : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType B.X.hom] [ConnectedSpace B.X.left] (j : H ⟶ B)
    [IsOpenImmersion j.hom.hom.left] : IsIso j := by
  have hunit : IdentityComponent.identityPoint B ∈ Set.range j.hom.hom.left := by
    refine ⟨η[H.X].left (IdentityComponent.basePoint k), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, IsMonHom.one_hom]
    rfl
  have hp := ConnectedFieldOpenProduct.surjective B j.hom.hom hunit
  rw [fieldOpenProduct, ← IsMonHom.mul_hom, Over.comp_left] at hp
  have : Surjective (μ[H.X].left ≫ j.hom.hom.left) := ⟨hp⟩
  have := Surjective.of_comp μ[H.X].left j.hom.hom.left
  have : IsIso ((Over.forget _).map j.hom.hom) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top j.hom.hom.left
      (TopologicalSpace.Opens.ext_iff.mpr j.hom.hom.left.surjective.range_eq)
  have : IsIso j.hom.hom := isIso_of_reflects_iso j.hom.hom (Over.forget _)
  let e : H ≅ B := Grp.mkIso' (asIso j.hom.hom)
  change IsIso e.hom
  infer_instance

/-- On the neutral group the translation quotient induces an isomorphism
onto the neutral group of the target. -/
theorem neutralComparison [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType Q.X.hom]
    [Etale q.hom.hom.left] (hk : (geometricHom k G Q q).ker = L.points) :
    ∃ e : finiteTypeIdentityComponent G.toGrp ≅ finiteTypeIdentityComponent Q.toGrp,
      e.hom ≫ finiteTypeIdentityComponentι Q.toGrp = finiteTypeIdentityComponentι G.toGrp ≫ q := by
  let i := finiteTypeIdentityComponentι G.toGrp
  let j := i ≫ q
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have : Etale j.hom.hom.left := by
    change Etale (i.hom.hom.left ≫ q.hom.hom.left)
    infer_instance
  have : Mono j.hom.hom := by
    apply monoConnected
    intro x hx ho
    have h : x ≫ i.hom.hom ∈ (geometricHom k G Q q).ker := by
      change (x ≫ i.hom.hom) ≫ q.hom.hom = 1
      rw [Category.assoc]
      exact hx
    rw [hk] at h
    obtain ⟨d, hd⟩ := h
    change d ≫ L.incl.hom.hom = x ≫ i.hom.hom at hd
    have := L.mono
    have := L.torsionFree
    have hd1 : d = 1 := by
      apply IsOfFinOrder.eq_one'
      obtain ⟨n, hn, hpow⟩ := ho.exists_pow_eq_one
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
      apply (cancel_mono L.incl.hom.hom).mp
      rw [MonObj.pow_comp, MonObj.one_comp, hd, ← MonObj.pow_comp, hpow, MonObj.one_comp]
    apply (cancel_mono i.hom.hom).mp
    rw [← hd, hd1, MonObj.one_comp, MonObj.one_comp]
  have : IsOpenImmersion j.hom.hom.left := IsOpenImmersion.of_flat_of_mono _
  let m := IdentityComponent.FiniteType.factor Q.toGrp j
  have hm : m ≫ finiteTypeIdentityComponentι Q.toGrp = j :=
    IdentityComponent.FiniteType.factor_finiteTypeIdentityComponentι _ _
  have : IsOpenImmersion (m.hom.hom.left ≫ (finiteTypeIdentityComponentι Q.toGrp).hom.hom.left) := by
    change IsOpenImmersion (m ≫ finiteTypeIdentityComponentι Q.toGrp).hom.hom.left
    rw [hm]
    infer_instance
  have : IsOpenImmersion m.hom.hom.left :=
    IsOpenImmersion.of_comp _ (finiteTypeIdentityComponentι Q.toGrp).hom.hom.left
  have := isoConnected m
  exact ⟨asIso m, hm⟩

end Langlands.Ngo.Counting.LatticeTransition
