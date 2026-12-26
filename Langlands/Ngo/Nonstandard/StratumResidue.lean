import Langlands.Ngo.Nonstandard.ResidueTransport
import Langlands.Ngo.Nonstandard.SplitResidue
import Langlands.Ngo.Nonstandard.GenericRows
import Langlands.Geometry.Perverse.ImmersionSupportProof
import Langlands.Geometry.Perverse.SimpleStratumProof
import WeilConjectures.Algebra.Homology.DerivedCategory.SingleHomology
import WeilConjectures.AlgebraicGeometry.ProEtale.SepClosedPointLift

/-! # Residue representations on ordinary cohomology along strata -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] Geometry.Perverse.adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]

/-- The residue Galois action on an ordinary stalk of a bounded constructible complex. -/
abbrev ordinaryResidueRepresentation (x : X) (m : ℤ) (K : Db ℓ X) :
    Representation (PadicAlgCl ℓ) (ResidueGalois X x) (stalkSpace ℓ K x m) :=
  residueRepresentation x ((ordinary ℓ X m).obj K)

/-- An isomorphism of sheaves induces an equivariant isomorphism of geometric fibres. -/
def residueRepresentationIso (x : X) {M N : Modules ℓ X} (e : M ≅ N) :
    Representation.Equiv (residueRepresentation x M) (residueRepresentation x N) :=
  Representation.Equiv.mk ((CondensedQbarGeometricEvaluation.fiber ℓ X x).mapIso e).toLinearEquiv
    (fun σ => LinearMap.ext (residueRepresentation_map x e.hom σ))

/-- Compare ordinary stalks with those of any model of the restriction to a stratum. -/
theorem ordinaryResidueRepresentation_semisimple_pull_iff (f : Y ⟶ X) [SurjectiveOnStalks f]
    (y : Y) (m : ℤ) {K : Db ℓ X} {L : Db ℓ Y} (e : (pull ℓ f).obj K ≅ L) :
    Representation.IsSemisimpleRepresentation (ordinaryResidueRepresentation (f y) m K) ↔
      Representation.IsSemisimpleRepresentation (ordinaryResidueRepresentation y m L) := by
  have := f.isIso_residueFieldMap y
  refine (residueRepresentation_semisimple_pull_iff f y ((ordinary ℓ X m).obj K)).trans ?_
  let i := residueRepresentationIso y (pullOrdinaryIso ℓ f K m ≪≫ (ordinary ℓ Y m).mapIso e)
  exact ⟨fun h => Langlands.Representation.isSemisimpleRepresentation_of_equiv h i,
    fun h => Langlands.Representation.isSemisimpleRepresentation_of_equiv h i.symm⟩

private theorem semisimple_of_zero_stalk (x : X) (m : ℤ) (K : Db ℓ X)
    (hz : IsZero ((ordinary ℓ X m).obj K)) :
    Representation.IsSemisimpleRepresentation (ordinaryResidueRepresentation x m K) := by
  have : Subsingleton (stalkSpace ℓ K x m) := ModuleCat.isZero_iff_subsingleton.mp
    ((CondensedQbarGeometricEvaluation.fiber ℓ X x).map_isZero hz)
  apply FiniteRepresentation.isSemisimpleRepresentation_of_forall
  intro S _
  ext v
  rw [Subsingleton.elim v 0]
  simp

omit [TopologicalSpace.NoetherianSpace X] in
private theorem locallyFree_of_zero {N : Modules ℓ X} (hz : IsZero N) :
    IsLocallyFree (coeff ℓ X) N := by
  let E := adicSheafEquivCondensedMod ℓ X
  have h := IsAdicLisseSheaf.of_isZero (E.inverse.map_isZero hz)
  exact IsLocallyFree.of_iso (E.counitIso.app _) h.isLocallyFree

variable {k : Type u} [Field k]

/-- A simple perverse sheaf represented by a shifted lisse sheaf on a smooth
irreducible affine has semisimple generic residue action in every degree. -/
theorem heartResidueRepresentation_semisimple_of_shifted [IsAffine X] [IrreducibleSpace X]
    (hk : IsFiniteOrGeometric k)
    (hne : ringChar k ≠ ℓ) (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (d : ℕ) [SmoothOfRelativeDimension d a] (x : X) (hx : IsGenericPoint x Set.univ)
    (K : Heart ℓ X) [Simple K] {M : Modules ℓ X} {hM : IsLocallyFree (coeff ℓ X) M}
    (e : K.obj ≅ shiftedLisse ℓ d M hM) (m : ℤ) :
    Representation.IsSemisimpleRepresentation (heartResidueRepresentation x m K) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : Smooth a := SmoothOfRelativeDimension.smooth d a
  have : IsRegular X := IsRegular.of_smooth a
  have hz (q : ℤ) (hq : q ≠ -(d : ℤ)) : IsZero ((ordinary ℓ X q).obj K.obj) := by
    apply IsZero.of_iso _ ((ordinary ℓ X q).mapIso e)
    exact DerivedCategory.isZero_homologyFunctor_obj_of_iso_singleFunctor (Iso.refl _) hq
  by_cases hm : m = -(d : ℤ)
  · subst m
    refine residueRepresentation_semisimple_of_simple hk hne a d x hx K ?_
    intro q
    by_cases hq : q = -(d : ℤ)
    · subst q
      let i : (ordinary ℓ X (-(d : ℤ))).obj K.obj ≅ M :=
        (ordinary ℓ X (-(d : ℤ))).mapIso e ≪≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-(d : ℤ))).app M
      exact hM.of_iso i.symm
    exact locallyFree_of_zero (hz q hq)
  exact semisimple_of_zero_stalk x m K.obj (hz m hm)

omit [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] in
private lemma generic_lift (i : Y ⟶ X) [IsClosedImmersion i] (U : Y.Opens)
    (hne : (U : Set Y).Nonempty) (x : X) (hx : IsGenericPoint x (Set.range i.base)) :
    ∃ u : U.toScheme, i (U.ι u) = x ∧ IsGenericPoint u Set.univ := by
  obtain ⟨y, rfl⟩ := hx.mem
  have h (z : Y) : y ⤳ z :=
    i.isClosedEmbedding.isInducing.specializes_iff.mp (hx.specializes ⟨z, rfl⟩)
  obtain ⟨z, hz⟩ := hne
  let u : U.toScheme := ⟨y, (h z).mem_open U.isOpen hz⟩
  refine ⟨u, rfl, isGenericPoint_iff_specializes.mpr fun v => ?_⟩
  exact ⟨fun _ => Set.mem_univ _, fun _ =>
    U.ι.isOpenEmbedding.isInducing.specializes_iff.mp (h (U.ι v))⟩

/-- At the generic point of its support a simple perverse sheaf has semisimple
residue action, even when the ambient scheme or the support is singular. -/
theorem heartResidueRepresentation_semisimple_at_support (hk : IsFiniteOrGeometric k)
    (hne : ringChar k ≠ ℓ) (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (K : Heart ℓ X) [Simple K] (x : X) (hx : IsGenericPoint x (closedSupport ℓ K.obj)) (m : ℤ) :
    Representation.IsSemisimpleRepresentation (heartResidueRepresentation x m K) := by
  obtain ⟨Z, i, _, r, b, _, _, hi, U, d, _, ha, hu, hd, h, I, A, M, hM, hI, hA, _, ⟨e⟩, ⟨g⟩⟩ :=
    simpleStratum k hk ℓ hne X a K
  have : TopologicalSpace.NoetherianSpace Z := i.isClosedEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsAffine U.toScheme := ha
  have : IrreducibleSpace U.toScheme := hu
  have : QuasiCompact U.ι := ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  obtain ⟨u, rfl, hgen⟩ := generic_lift i U (isIrreducible_iff_irreducibleSpace.mpr hu).nonempty x
    (hi.symm ▸ hx)
  have : IsIso (pullPush ℓ i r).counit := isIso_pullPush_counit ℓ i r (Or.inr inferInstance)
  let c : (pull ℓ i).obj ((push ℓ i r).obj (I.obj A).obj) ≅ (I.obj A).obj :=
    (asIso (pullPush ℓ i r).counit).app _
  let t : (pull ℓ i).obj K.obj ≅ (I.obj A).obj := (pull ℓ i).mapIso ((heart ℓ X).ι.mapIso g) ≪≫ c
  obtain ⟨j⟩ := hI.1.1
  let w : (pull ℓ U.ι).obj (I.obj A).obj ≅ A.obj := (heart ℓ U.toScheme).ι.mapIso (j.app A)
  refine (ordinaryResidueRepresentation_semisimple_pull_iff i (U.ι u) m t).mpr ?_
  refine (ordinaryResidueRepresentation_semisimple_pull_iff U.ι u m w).mpr ?_
  exact heartResidueRepresentation_semisimple_of_shifted hk hne (U.ι ≫ i ≫ a) d u hgen A e m

/-- The same conclusion for each perverse degree selected by the support projector. -/
theorem IsSupportSummand.semisimple_at_generic {h : HasMiddleCut ℓ X 0}
    {A C : Db ℓ X} {Z : Set X} {S : ℤ → Heart ℓ X}
    {s : ∀ n, Retract (S n) ((perverseCohomology ℓ X h n).obj C)}
    (hs : IsSupportSummand h C Z S s) (hk : IsFiniteOrGeometric k) (hne : ringChar k ≠ ℓ)
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A)
    (x : X) (hx : IsGenericPoint x Z) (n m : ℤ) :
    Representation.IsSemisimpleRepresentation (heartResidueRepresentation x m (S n)) := by
  let := abelianMiddle k hk ℓ hne X a
  have len := finiteLength k hk ℓ hne X a
  have hsp := (splitSubobjects_of_degrees len degrees c n).of_mono (s n).i
  refine hsp.semisimple_image x m len (𝟭 _) ?_
  intro T ht r
  have he := (hs n).of_mono r.i
  exact heartResidueRepresentation_semisimple_at_support hk hne a T x (he.symm ▸ hx) m

end Langlands.Ngo.Nonstandard
