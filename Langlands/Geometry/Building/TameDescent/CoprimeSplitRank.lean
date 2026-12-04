import Langlands.Geometry.Building.CentralizerDatumBaseChange
import Langlands.Geometry.Building.TameDescent.CoprimeTorusNorm
import Langlands.GroupScheme.Dynamic.PresentationComparison
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.TorusSplitPart
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Preservation of the split torus for a coprime extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme

open StarActionFiniteStage

private theorem towerExtension_baseChange {k L M : Type u} [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (ν : cocharacterLattice T) :
    cocharacterLattice.towerExtension k L M T
      (cocharacterLattice.baseChange (algebraBaseMap k L) T ν) =
        cocharacterLattice.baseChange (algebraBaseMap k M) T ν := by
  let b := algebraBaseMap k L
  let j := algebraBaseMap L M
  let c := algebraBaseMap k M
  let h : j ≫ b = c := Lie.algebraBaseMap_tower
  let T_L := (CommGroupScheme.baseChange b).obj T
  apply Additive.toMul.injective
  change CommGroupScheme.groupHom
    (cocharacterLattice.baseChange j T_L (cocharacterLattice.baseChange b T ν)) ≫
      CommGroupScheme.groupHom (towerIsoOf b j T c h).inv =
      CommGroupScheme.groupHom (cocharacterLattice.baseChange c T ν)
  rw [cocharacterLattice.groupHom_baseChange_dynamic, cocharacterLattice.groupHom_baseChange_dynamic,
    cocharacterLattice.groupHom_baseChange_dynamic, cocharacterLattice.groupHom_towerIsoOf_inv]
  have he {S A B : Scheme.{u}} (p : A ⟶ S) (q : B ⟶ A) (r : B ⟶ S)
      (hr : q ≫ p = r) (G : GroupScheme S) :
      (groupTowerIsoOf p q r hr G).inv = (Descent.pullbackComparison p q r hr G).hom := by
    subst r
    simp [groupTowerIsoOf, Descent.pullbackComparison]
  rw [he, Dynamic.baseChangeCocharacter_tower]

section Fields

variable (k K L M : Type u) [Field k] [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k L] [Algebra k M] [Algebra K M] [Algebra L M]
  [IsScalarTower k K M] [IsScalarTower k L M]
  [FiniteDimensional k L] [IsGalois k L]
  (T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffineHom T.X.hom]

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "T_L" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k L)) T
local notation "T_M" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k M)) T
omit [FiniteDimensional k L] in
/-- Every cocharacter over `K` comes from `k` if all automorphisms of a
finite Galois splitting field lift to the common overfield fixing `K`. -/
theorem cocharacterBaseChange_surjective_of_restrictNormal
    (hT : IsSplitTorus (T_L).toGrp)
    (hAut : Function.Surjective (fun σ : M ≃ₐ[K] M => (σ.restrictScalars k).restrictNormal L)) :
    Function.Surjective (cocharacterLattice.baseChange b T) := by
  intro eta
  let etaM := cocharacterLattice.towerExtension k K M T eta
  have hTM : IsSplitTorus (T_M).toGrp := hT.baseChange_fieldTower k L M T.toGrp
  have heta (σ : M ≃ₐ[K] M) :
      cocharacterLattice.galoisRepresentation k M T (σ.restrictScalars k) etaM = etaM := by
    let e := towerIsoOf b (algebraBaseMap K M) T (algebraBaseMap k M) Lie.algebraBaseMap_tower
    have h := cocharacterLattice.galoisRepresentation_scalarExtension k K M T hTM σ etaM
    apply (cocharacterLattice.congr e).injective
    rw [h]
    change cocharacterLattice.galoisRepresentation K M T_K σ
      (cocharacterLattice.congr e ((cocharacterLattice.congr e).symm _)) =
        cocharacterLattice.congr e ((cocharacterLattice.congr e).symm _)
    rw [AddEquiv.apply_symm_apply]
    exact cocharacterLattice.galoisRepresentation_baseChange K M T_K σ eta
  obtain ⟨ν, hν⟩ :=
    (cocharacterLattice.towerExtension_bijective k L M T hT).surjective etaM
  have hνfix (σ : L ≃ₐ[k] L) : cocharacterLattice.galoisRepresentation k L T σ ν = ν := by
    obtain ⟨τ, hτσ⟩ := hAut σ
    have hτσ' : (τ.restrictScalars k).restrictNormal L = σ := hτσ
    subst hτσ'
    have hτ (x : L) : τ (algebraMap L M x) =
        algebraMap L M ((τ.restrictScalars k).restrictNormal L x) :=
      ((τ.restrictScalars k).restrictNormal_commutes L x).symm
    apply (cocharacterLattice.towerExtension_bijective k L M T hT).injective
    rw [cocharacterLattice.towerExtension_galois k L M T hT _ (τ.restrictScalars k) hτ, hν, heta]
  obtain ⟨ν₀, hν₀⟩ := (galoisInvariantLattices k L T).2.surjective ⟨ν, hνfix⟩
  have hν₀' : cocharacterLattice.baseChange (algebraBaseMap k L) T ν₀ = ν :=
    congrArg Subtype.val hν₀
  refine ⟨ν₀, ?_⟩
  apply cocharacterLattice.algebraBaseChange_injective K M T_K
  apply (cocharacterLattice.congr
    (towerIsoOf b (algebraBaseMap K M) T (algebraBaseMap k M) Lie.algebraBaseMap_tower).symm).injective
  change cocharacterLattice.towerExtension k K M T (cocharacterLattice.baseChange b T ν₀) = etaM
  rw [towerExtension_baseChange, ← towerExtension_baseChange (L := L), hν₀', hν]

end Fields

section Maximal

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {T A : CommGroupScheme (Spec (CommRingCat.of k))} {i : A.toGrp ⟶ T.toGrp}

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T
local notation "A_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) A
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k K)) i
local notation "S_K" => Spec (CommRingCat.of K)

/-- If cocharacters of the larger field descend, the largest split
subtorus continues to represent all maps from split tori after extension. -/
theorem IsLargestSplitSubtorus.baseChange_of_cocharacter_surjective
    (hi : IsLargestSplitSubtorus i)
    (hs : Function.Surjective (cocharacterLattice.baseChange b T)) :
    IsLargestSplitSubtorus (A := A_K) (H := T_K) i_K := by
  classical
  let iK : (A_K).toGrp ⟶ (T_K).toGrp := i_K
  refine ⟨⟨hi.1.1.baseChange b, hi.1.2.baseChange b⟩, ?_⟩
  intro D f hD
  obtain ⟨I, hI, ⟨e⟩⟩ := hD
  let : Fintype I := Fintype.ofFinite I
  let e' : D ≅ splitTorus.commGroupScheme S_K I := CommGroupScheme.isoOfGroupIso e
  let f' : D ⟶ T_K := Additive.ofMul f
  have hfactor (ν : cocharacterLattice T_K) :
      ∃ ζ : cocharacterLattice A_K, CommGroupScheme.groupHom ζ ≫ i_K =
        CommGroupScheme.groupHom ν := by
    obtain ⟨ν₀, rfl⟩ := hs ν
    obtain ⟨ζ₀, hζ₀, _⟩ :=
      hi.2 (Gm (Spec (CommRingCat.of k))) (CommGroupScheme.groupHom ν₀) isSplitTorus_gm
    refine ⟨cocharacterLattice.baseChange b A (Additive.ofMul ζ₀), ?_⟩
    rw [cocharacterLattice.groupHom_baseChange_dynamic, cocharacterLattice.groupHom_baseChange_dynamic,
      ← Dynamic.baseChangeCocharacter_comp_hom]
    exact congrArg (Dynamic.baseChangeCocharacter b) hζ₀
  choose ζ hζ using fun a : I => hfactor (splitTorus.single S_K I a ≫ e'.inv ≫ f')
  let g : D ⟶ A_K := e'.hom ≫ ∑ a, splitTorus.proj S_K I a ≫ ζ a
  have hg : CommGroupScheme.groupHom g ≫ i_K = f := by
    change CommGroupScheme.groupHom (g ≫ Additive.ofMul iK) = CommGroupScheme.groupHom f'
    apply congrArg CommGroupScheme.groupHom
    change (e'.hom ≫ _) ≫ Additive.ofMul iK = f'
    simp only [Category.assoc, Preadditive.sum_comp]
    have hζ' (a : I) : ζ a ≫ Additive.ofMul iK = splitTorus.single S_K I a ≫ e'.inv ≫ f' :=
      hζ a
    calc
      _ = e'.hom ≫ ∑ a, (splitTorus.proj S_K I a ≫ splitTorus.single S_K I a) ≫ e'.inv ≫ f' := by
        congr 1
        exact Finset.sum_congr rfl fun a _ => by rw [Category.assoc, hζ' a]
      _ = f' := by rw [← Preadditive.sum_comp, splitTorus.sum_proj_comp_single]; simp
  refine ⟨CommGroupScheme.groupHom g, hg, ?_⟩
  intro g' hg'
  let : IsClosedImmersion (i_K).hom.hom.left := hi.1.2.baseChange b
  have : Mono (i_K).hom.hom := Over.mono_of_mono_left _
  apply Grp.hom_ext
  apply (cancel_mono (i_K).hom.hom).mp
  exact congrArg (fun q => q.hom.hom) (hg'.trans hg.symm)

end Maximal

end Langlands.GroupScheme

namespace Langlands.Geometry.Building

open Langlands.GroupScheme

/-- Maximal splitness is preserved by an extension of coprime degree
when the centralizer is a torus and the splitting field is Galois. -/
def CoprimeMaximalSplitStatement : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]
    (K L : IntermediateField k Ω) [FiniteDimensional k K] [FiniteDimensional k L]
    [IsGalois k K] [IsGalois k L],
    (Module.finrank k K).Coprime (Module.finrank k L) →
    ∀ {S : CommGroupScheme (Spec (CommRingCat.of k))} {G : GroupScheme (Spec (CommRingCat.of k))}
      {i : S.toGrp ⟶ G} (C : CentralizerDatum i),
      IsMaximalSplitTorus i →
      IsTorus C.Z →
      IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap k L)).obj C.Z) →
      IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj S)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map i)

theorem coprimeMaximalSplit : CoprimeMaximalSplitStatement.{u} := by
  intro k Ω _ _ _ K L _ _ _ _ hc S G i C hi hT hTL
  let M := K ⊔ L
  let : Algebra K M := (IntermediateField.inclusion (show K ≤ M from le_sup_left)).toAlgebra
  let : Algebra L M := (IntermediateField.inclusion (show L ≤ M from le_sup_right)).toAlgebra
  let : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq' rfl
  let b := algebraBaseMap k K
  let j := (GroupScheme.baseChange b).map C.j
  have hC := C.isRepresentedBy_baseChange (K := K)
  have hj : IsClosedSubgroup j := C.isClosedSubgroup.baseChange b
  let T : CommGroupScheme (Spec (CommRingCat.of k)) := { C.Z with comm := hT.isCommMonObj }
  have hTr := IsTorus.isConnectedReductive_of_fieldSplitting hT
  let : IsAffineHom T.X.hom := hTr.isAffineHom
  let : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  let : Smooth T.X.hom := hTr.smooth
  have hi₀ : IsMaximalSplitTorus C.s := by
    rw [← C.comp_eq] at hi
    exact hi.of_comp C.isClosedSubgroup
  have hsurj := cocharacterBaseChange_surjective_of_restrictNormal k K L M T hTL
    (restrictNormal_bijective_of_coprime K L hc).surjective
  have hlargest : IsLargestSplitSubtorus (H := T) C.s := hi₀.isLargestSplitSubtorus
  have hh := (hlargest.baseChange_of_cocharacter_surjective hsurj).isMaximalSplitTorus
  have hcent : torusCentralizer (T := (CommGroupScheme.baseChange b).obj S)
      (((GroupScheme.baseChange b).map C.s) ≫ j) ≤
      SubgroupFunctor.range j := by
    rw [C.comp_eq_baseChange, hC.2]
  have h := hh.comp_of_torusCentralizer_le_range hj hcent
  rwa [C.comp_eq_baseChange] at h

end Langlands.Geometry.Building
