/-
The proofs of `isWeaklyContractible_of_isFieldContractibleBasis` and
`exists_fieldContractibleBasis_cover` are adapted from the proofs of
`AlgebraicGeometry.ProEtale.isWeaklyContractible_of_isClosedLiftBasis` and
`AlgebraicGeometry.ProEtale.exists_closedLiftBasis_cover` in weil-conjectures,
`WeilConjectures/SixFunctors/ProEtale/OpenClosed/ClosedPullbackLimits.lean` at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, Copyright (c) 2026 Claude, released under the Apache 2.0
license (`licenses/WeilConjectures/LICENSE`). Modified in Langlands-lib, 5 December 2026: the
closed-lift basis objects `v(V) ×_X Z ≅ Spec C̄` of `(Spec (A ⧸ I))_proét` are replaced by the
objects `Spec S ⟶ Spec k` of `(Spec k)_proét` for a field `k` (`fieldProEtObj`), with `S`
ind-étale over `k` and w-contractible, so that the isomorphism with `Spec C̄` becomes the identity.
-/
import Langlands.Correspondence.Laumon.TraitSectionsRestriction
import Langlands.AlgebraicGeometry.ProEtaleContractibleSections
import Langlands.RingTheory.HenselianTensorLift

/-!
# Derived sections of extensions by zero on the origin trait vanish

Let `T` be the henselian end trait with origin `FourierEnd.zero` over a field `k`, with
structural map `b : T ⟶ Spec k` (`endTraitBase`) and generic open immersion `j : η ⟶ T`
(`puncturedEndToTrait`). This module proves `traitLowerShriekSectionsVanishing`, the statement
`TraitLowerShriekSectionsVanishing k Λ`: for every complex `G` of module objects over `Λ` on the
generic point, the derived direct image `Rb_* (Dj_! G)` is zero. It holds for every ring object
`Λ` in condensed abelian groups.

The proof computes sections over a basis of `(Spec k)_proét`.

* `exists_fieldContractibleBasis_cover`: every object of `(Spec k)_proét` is covered by objects
  `Spec S ⟶ Spec k` (`fieldProEtObj k S`) with `S` ind-étale over `k` and w-contractible; these
  objects are weakly contractible (`isWeaklyContractible_of_isFieldContractibleBasis`).
* `traitBaseChange_isWeaklyContractible_and_subsingleton`: the base change
  `W = Spec S ×_{Spec k} T ≅ Spec (A ⊗[k] S)` of such an object, with `A` the henselian ring of
  `T`, is weakly contractible, and `j_! N` has no nonzero section over `W` for every abelian
  sheaf `N` on `η`. The inputs are the commutative algebra of
  `Langlands.RingTheory.HenselianTensorLift` and the two criteria of
  `Langlands.AlgebraicGeometry.ProEtaleContractibleSections`.
* `acyclic_lowerStar_of_quasiIso`: if `j_! G ⟶ I` is a quasi-isomorphism of complexes, the
  complex `b_* I` is acyclic. Its sections over `Spec S` are the sections of `I` over `W`
  (`lowerStarCompSectionsIso`), taking sections over the weakly contractible `W` is exact, and the
  sections of `j_! G` over `W` vanish (`acyclic_map_comp_of_quasiIso`).
* `traitLowerShriekSectionsVanishing`: represent `Dj_! G` by a K-injective complex `I` with a
  quasi-isomorphism `j_! G' ⟶ I`; then `Rb_* (Dj_! G)` is the class of `b_* I`, which is zero.

The option `backward.isDefEq.respectTransparency.types` is turned off in this file so that
instance search unifies `@AlgebraicGeometry.WeaklyEtale` with `MorphismProperty Scheme`, which
the base change functor `MorphismProperty.Over.pullback` along `b` needs.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj TensorProduct

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Henniart.Laumon

section FieldSite

variable (k : Type u) [Field k]

/-- The spectrum of an ind-étale algebra over a field is weakly étale over the field. -/
theorem weaklyEtale_specMap_algebraMap (S : Type u) [CommRing S] [Algebra k S]
    [Algebra.IndEtale k S] :
    _root_.AlgebraicGeometry.WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap k S))) := by
  rw [_root_.AlgebraicGeometry.WeaklyEtale.Spec_iff]
  exact RingHom.IndEtale.weaklyEtale ((RingHom.IndEtale.algebraMap_iff _ _).2 inferInstance)

/-- The object `Spec S ⟶ Spec k` of the small pro-étale site of `Spec k` attached to an ind-étale
`k`-algebra `S`. -/
def fieldProEtObj (S : Type u) [CommRing S] [Algebra k S] [Algebra.IndEtale k S] :
    (Spec (.of k)).ProEt :=
  haveI := weaklyEtale_specMap_algebraMap k S
  Scheme.ProEt.mk (Spec.map (CommRingCat.ofHom (algebraMap k S)))

/-- The objects `Spec S ⟶ Spec k` of `(Spec k)_proét` with `S` ind-étale over `k` and
w-contractible. -/
def IsFieldContractibleBasis (V : (Spec (.of k)).ProEt) : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.IndEtale k S),
    IsWContractibleRing S ∧ V = fieldProEtObj k S

/-- The objects `Spec S ⟶ Spec k` with `S` w-contractible are weakly contractible. -/
theorem isWeaklyContractible_of_isFieldContractibleBasis {V : (Spec (.of k)).ProEt}
    (hV : IsFieldContractibleBasis k V) :
    (Scheme.ProEt.topology _).IsWeaklyContractible.{u + 1} V := by
  obtain ⟨S, _, _, _, _, rfl⟩ := hV
  exact Scheme.ProEt.isWeaklyContractible_of_iso (R := .of S) (Iso.refl _)

/-- Every object of `(Spec k)_proét` is covered by objects `Spec S ⟶ Spec k` with `S` ind-étale
over `k` and w-contractible: cover it by affine opens `Spec C₀`, and each `Spec C₀` by `Spec S`
for a faithfully flat `C₀`-algebra `S` that is ind-étale over `k` and w-contractible. The map
`Spec S ⟶ Spec C₀` is weakly étale by cancellation over `Spec k`, surjective by faithful
flatness and quasi-compact because it is affine. -/
theorem exists_fieldContractibleBasis_cover (V : (Spec (.of k)).ProEt) :
    ∃ (ι : Type u) (W : ι → (Spec (.of k)).ProEt) (f : ∀ i, W i ⟶ V),
      (∀ i, IsFieldContractibleBasis k (W i)) ∧ Sieve.ofArrows W f ∈ Scheme.ProEt.topology _ V := by
  have : MorphismProperty.IsStableUnderComposition
      (@_root_.AlgebraicGeometry.WeaklyEtale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have 𝒜 : V.left.AffineOpenCover := V.left.affineOpenCover
  have hθ (x : 𝒜.I₀) : ∃ θ : CommRingCat.of k ⟶ 𝒜.X x, Spec.map θ = 𝒜.f x ≫ V.hom :=
    Spec.map_surjective _
  choose θ hθ using hθ
  have hwe (x : 𝒜.I₀) : letI := (θ x).hom.toAlgebra; Algebra.WeaklyEtale k (𝒜.X x) := by
    let := (θ x).hom.toAlgebra
    rw [← weaklyEtale_SpecMap_algebraMap_iff]
    change _root_.AlgebraicGeometry.WeaklyEtale (Spec.map (θ x))
    rw [hθ]
    infer_instance
  choose S iS iC iR iT hind hff hw using fun x ↦
    letI := (θ x).hom.toAlgebra
    have := hwe x
    Algebra.WeaklyEtale.exists_isWContractibleRing_indEtale k (𝒜.X x)
  let κ (x : 𝒜.I₀) : 𝒜.X x ⟶ CommRingCat.of (S x) := CommRingCat.ofHom (algebraMap _ _)
  let U (x : 𝒜.I₀) := Scheme.ProEt.ofOpenImmersion V (𝒜.f x)
  let g (x : 𝒜.I₀) : fieldProEtObj k (S x) ⟶ U x :=
    MorphismProperty.Over.homMk (Spec.map (κ x)) (by
      let := (θ x).hom.toAlgebra
      change _ ≫ 𝒜.f x ≫ V.hom = Spec.map (CommRingCat.ofHom (algebraMap k (S x)))
      rw [← hθ x, ← Spec.map_comp]
      congr 1
      ext r
      exact (IsScalarTower.algebraMap_apply k (𝒜.X x) (S x) _).symm)
  have hgs (x : 𝒜.I₀) : _root_.AlgebraicGeometry.Surjective (g x).left := by
    have : _root_.AlgebraicGeometry.Surjective (Spec.map (κ x)) :=
      ((flat_and_surjective_SpecMap_iff (κ x)).2
        (RingHom.faithfullyFlat_algebraMap_iff.2 (hff x))).2
    exact this
  have hgq (x : 𝒜.I₀) : QuasiCompact (g x).left := by
    change QuasiCompact (Spec.map (κ x))
    infer_instance
  refine ⟨𝒜.I₀, fun x ↦ fieldProEtObj k (S x),
    fun x ↦ g x ≫ Scheme.ProEt.ofOpenImmersionHom V (𝒜.f x),
    fun x ↦ ⟨S x, iS x, iR x, hind x, hw x, rfl⟩, ?_⟩
  have hU : Sieve.ofArrows U (fun x ↦ Scheme.ProEt.ofOpenImmersionHom V (𝒜.f x)) ∈
      Scheme.ProEt.topology _ V :=
    Scheme.ProEt.mem_topology_of_openImmersion _ 𝒜.f (fun y ↦ ⟨_, 𝒜.covers y⟩)
      (fun x ↦ Sieve.ofArrows_mk _ _ x)
  refine (Scheme.ProEt.topology _).transitive hU _ fun Y c hc ↦ ?_
  obtain ⟨_, c, _, ⟨x⟩, rfl⟩ := hc
  rw [Sieve.pullback_comp]
  refine (Scheme.ProEt.topology _).pullback_stable c ((Scheme.ProEt.topology _).superset_covering
    ?_ (Precoverage.generate_mem_toGrothendieck (R := .singleton (g x)) ?_))
  · rintro _ _ ⟨_, d, _, ⟨⟩, rfl⟩
    rw [Sieve.pullback_apply, Category.assoc]
    exact (Sieve.ofArrows (fun x ↦ fieldProEtObj k (S x))
      (fun x ↦ g x ≫ Scheme.ProEt.ofOpenImmersionHom V (𝒜.f x))).downward_closed
      (Sieve.ofArrows_mk _ _ x) d
  · rw [Scheme.ProEt.mem_precoverage_iff, Presieve.map_singleton]
    change Presieve.singleton (g x).left ∈ _
    have := hgs x
    have := hgq x
    exact Scheme.Hom.singleton_mem_propQCPrecoverage
      (P := @_root_.AlgebraicGeometry.WeaklyEtale)
      (MorphismProperty.of_postcomp (W := @_root_.AlgebraicGeometry.WeaklyEtale)
        (W' := @_root_.AlgebraicGeometry.WeaklyEtale) (g x).left
        (U x).hom (U x).prop (by
          rw [MorphismProperty.Over.w (g x)]; exact (fieldProEtObj k (S x)).prop))

end FieldSite

variable {k : Type u} [Field k]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "MΛ[" Λ ", " X "]" => CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X)
local notation "T₀" => endTrait k FourierEnd.zero
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero
local notation "i₀" => endClosedPoint k
local notation "b₀" => endTraitBase k

/-- The base change `W = Spec S ×_{Spec k} T` of a basis object `Spec S ⟶ Spec k` to the origin
trait `T` is weakly contractible, and the extension by zero `j_! N` of every abelian sheaf `N` on
the generic point has no nonzero section over it. Here `W ≅ Spec (A ⊗_k S)` with `A` the
henselian ring of the trait: faithfully flat ind-étale `A ⊗_k S`-algebras have retractions
because `S` is w-contractible and `A` is henselian along its maximal ideal, and every nonempty
open and closed subset of `W` contains a point over the closed point of `T`. -/
theorem traitBaseChange_isWeaklyContractible_and_subsingleton (S : Type u) [CommRing S]
    [Algebra k S] [Algebra.IndEtale k S] [IsWContractibleRing S] :
    (Scheme.ProEt.topology T₀).IsWeaklyContractible.{u + 1}
        ((MorphismProperty.Over.pullback @_root_.AlgebraicGeometry.WeaklyEtale ⊤ b₀).obj
          (fieldProEtObj k S)) ∧
      ∀ N : Sheaf (Scheme.ProEt.topology η₀) Ab.{u + 1},
        Subsingleton (((j₀)_!open[Ab.{u + 1}].obj N).obj.obj (op
          ((MorphismProperty.Over.pullback @_root_.AlgebraicGeometry.WeaklyEtale ⊤ b₀).obj
            (fieldProEtObj k S)))) := by
  set W := (MorphismProperty.Over.pullback @_root_.AlgebraicGeometry.WeaklyEtale ⊤ b₀).obj
    (fieldProEtObj k S)
  let : Algebra k (endRing k) := (endConstantHom k).toAlgebra
  let ε : endRing k →ₐ[k] k :=
    { endResidue k with commutes' := endResidue_endConstantHom k }
  have hker : RingHom.ker ε = IsLocalRing.maximalIdeal (endRing k) :=
    IsLocalRing.ker_eq_maximalIdeal (endResidue k) (endResidue_surjective k)
  have : HenselianRing (endRing k) (RingHom.ker ε) := hker ▸ inferInstance
  have hI : ⨅ i, (RingHom.ker ε) ^ i = ⊥ := by
    rw [hker]
    exact Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have : Algebra.IsIntegral k S := Langlands.RingTheory.isIntegral_of_indEtale k S
  have hR := Langlands.RingTheory.exists_retraction_tensor ε S hI
    (fun T _ _ _ _ ↦ IsWContractibleRing.exists_retraction (R := S) T)
  let eW : W.left ≅ Spec (.of (endRing k ⊗[k] S)) :=
    pullbackSymmetry _ _ ≪≫ pullbackSpecIso k (endRing k) S
  have hWe : eW.inv ≫ W.hom =
      Spec.map (CommRingCat.ofHom (algebraMap (endRing k) (endRing k ⊗[k] S))) := by
    change (pullbackSpecIso k (endRing k) S).inv ≫ (pullbackSymmetry _ _).inv ≫
      pullback.snd _ _ = _
    rw [pullbackSymmetry_inv_comp_snd]
    exact pullbackSpecIso_inv_fst' k (endRing k) S
  have hcl : ∀ s : Set W.left, IsClopen s → s.Nonempty →
      ∃ x ∈ s, W.hom.base x ∉ Set.range (j₀).base := by
    intro s hs hne
    let s' : Set (PrimeSpectrum (endRing k ⊗[k] S)) := eW.inv.base ⁻¹' s
    have hs' : IsClopen s' := hs.preimage eW.inv.continuous
    have hne' : s'.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      refine ⟨eW.hom.base x, ?_⟩
      change (eW.hom ≫ eW.inv).base x ∈ s
      rw [eW.hom_inv_id]
      exact hx
    obtain ⟨q, hq, hqe⟩ := Langlands.RingTheory.exists_comap_eq_of_isClopen ε S hs' hne'
    refine ⟨eW.inv.base q, hq, fun hj ↦ ?_⟩
    let pt : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
    have hx : W.hom.base (eW.inv.base q) = (i₀).base pt := by
      change (eW.inv ≫ W.hom).base q = _
      rw [hWe, Spec.map_base, Spec.map_base]
      apply PrimeSpectrum.ext
      ext x
      change x ∈ (PrimeSpectrum.comap (algebraMap (endRing k) (endRing k ⊗[k] S)) q).asIdeal ↔
        endResidue k x ∈ (⊥ : Ideal k)
      rw [hqe, RingHom.mem_ker, Ideal.mem_bot]
      rfl
    have hc : IsCompl (Set.range (i₀).base) (Set.range (j₀).base) :=
      isCompl_endClosedPoint_puncturedEndToTrait k FourierEnd.zero
    exact Set.disjoint_left.1 hc.disjoint ⟨pt, hx.symm⟩ hj
  exact ⟨Scheme.ProEt.isWeaklyContractible_of_forall_exists_retraction
      (R := .of (endRing k ⊗[k] S)) hR eW,
    fun N ↦ AlgebraicGeometry.subsingleton_openImmersionLowerShriek_ab_of_forall_exists_retraction
      j₀ (R := .of (endRing k ⊗[k] S)) hR eW hcl N⟩

section Homological

variable {A : Type*} {B : Type*} {C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]

/-- Let `F : A ⥤ B` and `G : B ⥤ C` be additive functors between abelian categories whose
composite is isomorphic to a homology-preserving functor `H`. If `f : K ⟶ L` is a
quasi-isomorphism of cochain complexes and `H` carries `K` to an acyclic complex, then `G`
carries the complex `F L` to an acyclic complex: `H f` is a quasi-isomorphism, so `H L` is acyclic,
and `G (F L)` is isomorphic to `H L`. -/
theorem acyclic_map_comp_of_quasiIso {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C}
    [F.Additive] [G.Additive] [H.Additive] [H.PreservesHomology] (e : F ⋙ G ≅ H)
    {K L : CochainComplex A ℤ} (f : K ⟶ L) [QuasiIso f]
    (hK : ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic) :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)).Acyclic := fun n ↦
  ((exactAt_iff_of_quasiIsoAt ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n).1
    (hK n)).of_iso ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).app L).symm

end Homological

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]

/-- The sections of the direct image `f_* M` of a module object over an object `V` of `Y_proét`
are the sections of `M` over the base change `V ×_Y X` of `V` along `f : X ⟶ Y`. -/
def lowerStarCompSectionsIso {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.ProEt) :
    (f)_*⟦Λ⟧ ⋙ sectionsFunctor Λ V ≅ sectionsFunctor Λ
      ((MorphismProperty.Over.pullback @_root_.AlgebraicGeometry.WeaklyEtale ⊤ f).obj V) :=
  Iso.refl _

/-- Let `i : j_! G ⟶ I` be a quasi-isomorphism from the termwise extension by zero of a complex
`G` on the generic point. Then the termwise direct image `b_* I` is acyclic. Over each basis
object `V = Spec S` of `(Spec k)_proét`, the sections of `b_* I` are the sections of `I` over the
weakly contractible base change `W` of `V` to the trait; taking sections over `W` is exact, so
it carries `i` to a quasi-isomorphism, and the sections of `j_! G` over `W` vanish termwise. -/
theorem acyclic_lowerStar_of_quasiIso (G : CochainComplex MΛ[Λ, η₀] ℤ)
    (I : CochainComplex MΛ[Λ, T₀] ℤ)
    (i : (((j₀)_!open⟦Λ⟧).mapHomologicalComplex (ComplexShape.up ℤ)).obj G ⟶ I) [QuasiIso i] :
    ((((b₀)_*⟦Λ⟧).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).Acyclic := by
  refine Langlands.AlgebraicGeometry.acyclic_of_forall_sectionsFunctor Λ
    (IsFieldContractibleBasis k) (exists_fieldContractibleBasis_cover k)
    (fun _ hV ↦ isWeaklyContractible_of_isFieldContractibleBasis k hV) _ ?_
  rintro _ ⟨S, _, _, _, _, rfl⟩
  have hWS := traitBaseChange_isWeaklyContractible_and_subsingleton (k := k) S
  have := preservesHomology_sectionsFunctor Λ hWS.1
  have hM : (((sectionsFunctor Λ ((MorphismProperty.Over.pullback
      @_root_.AlgebraicGeometry.WeaklyEtale ⊤ b₀).obj (fieldProEtObj k S))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      ((((j₀)_!open⟦Λ⟧).mapHomologicalComplex (ComplexShape.up ℤ)).obj G)).Acyclic :=
    fun n ↦ ShortComplex.exact_of_isZero_X₂ _
      (@AddCommGrpCat.isZero_of_subsingleton _ (hWS.2 (G.X n).X))
  exact acyclic_map_comp_of_quasiIso (lowerStarCompSectionsIso Λ b₀ (fieldProEtObj k S)) i hM

/-- **Derived sections of extensions by zero on the origin trait vanish.** For every complex `G`
on the generic point `η` of the henselian origin trait `T` over `k`, the derived direct image
`Rb_* (Dj_! G)` along the structural map `b : T ⟶ Spec k` is zero. Lift `G` to a cochain
complex `G'` and choose a quasi-isomorphism `j_! G' ⟶ I` to a K-injective complex `I`; then
`Dj_! G` is isomorphic to the class of `I`, `Rb_*` of the class of `I` is the class of `b_* I`
(`Functor.rightDerivedFunctorObjQIso`), and `b_* I` is acyclic by
`acyclic_lowerStar_of_quasiIso`. -/
theorem traitLowerShriekSectionsVanishing : TraitLowerShriekSectionsVanishing k Λ := by
  intro G
  let G' := DerivedCategory.Q.objPreimage G
  have hI := Abelian.HasKInjectiveResolutions.exists_isKInjective
    ((((j₀)_!open⟦Λ⟧).mapHomologicalComplex (ComplexShape.up ℤ)).obj G')
  let I := hI.choose
  have : I.IsKInjective := hI.choose_spec.choose
  let i := hI.choose_spec.choose_spec.choose
  have : QuasiIso i := hI.choose_spec.choose_spec.choose_spec.2
  have : IsIso (DerivedCategory.Q.map i) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := i)).2 this
  let e : D((j₀)_!open⟦Λ⟧).obj G ≅ DerivedCategory.Q.obj I :=
    D((j₀)_!open⟦Λ⟧).mapIso (DerivedCategory.Q.objObjPreimageIso G).symm ≪≫
      ((j₀)_!open⟦Λ⟧).mapDerivedCategoryFactors.app G' ≪≫ asIso (DerivedCategory.Q.map i)
  refine IsZero.of_iso ?_ (R((b₀)_*⟦Λ⟧).mapIso e)
  refine IsZero.of_iso ?_ (((b₀)_*⟦Λ⟧).rightDerivedFunctorObjQIso I)
  exact (DerivedCategory.isZero_Q_obj_iff _).2 (acyclic_lowerStar_of_quasiIso Λ G' I i)

end Langlands.Henniart.Laumon
