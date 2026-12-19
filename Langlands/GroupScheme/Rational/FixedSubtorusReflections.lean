import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.GroupScheme.Rational.RootReflectionAssembly
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.RelativeRealCorootProof
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.ConjugacyBaseChange
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-! # Reflection data for the fixed subtorus of a maximal split torus -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

namespace FixedSubtorusReflection

variable {k : Type u} [Field k]

section Pairing

variable {T T' : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Pairing a pulled-back character with a cocharacter is pairing the character with the
pushed-forward cocharacter. -/
theorem latticePairing_comp (f : T ⟶ T') (χ : characterLattice T') (ν : cocharacterLattice T) :
    latticePairing T (f ≫ χ) ν = latticePairing T' χ (ν ≫ f) := by
  simp only [latticePairing, LinearMap.mk₂_apply, Category.assoc]

/-- On a split torus, characters are determined by their pairings with cocharacters. -/
theorem character_ext (hT : IsSplitTorus T.toGrp) {χ χ' : characterLattice T}
    (h : ∀ ν, latticePairing T χ ν = latticePairing T χ' ν) : χ = χ' :=
  hT.isPerfPair_latticePairing.bijective_left.injective (LinearMap.ext h)

/-- On a split torus, cocharacters are determined by their pairings with characters. -/
theorem cocharacter_ext (hT : IsSplitTorus T.toGrp) {ν ν' : cocharacterLattice T}
    (h : ∀ χ, latticePairing T χ ν = latticePairing T χ ν') : ν = ν' :=
  hT.isPerfPair_latticePairing.bijective_right.injective (LinearMap.ext h)

end Pairing

section Transport

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {s : S.toGrp ⟶ G} [Mono s.hom.hom.left]
  (σ : G ≅ G) (σS : S ≅ S) (hσ : s ≫ σ.hom = CommGroupScheme.groupHom σS.hom ≫ s)

omit [Mono s.hom.hom.left] in
include hσ in
theorem inv_comp_mem_relativeRoots {α : characterLattice S} (hα : α ∈ relativeRoots s) :
    σS.inv ≫ α ∈ relativeRoots s :=
  (roots_mem_of_transport_iff σS σ hσ α).mpr hα

omit [Mono s.hom.hom.left] in
include hσ in
theorem hom_comp_mem_relativeRoots {α : characterLattice S} (hα : α ∈ relativeRoots s) :
    σS.hom ≫ α ∈ relativeRoots s := by
  apply (roots_mem_of_transport_iff σS σ hσ (σS.hom ≫ α)).mp
  change σS.inv ≫ σS.hom ≫ α ∈ roots s
  rw [Iso.inv_hom_id_assoc]
  exact hα

omit [IsAffineHom G.X.hom] [Mono s.hom.hom.left] in
include hσ in
/-- Moving a normalizing point by `σ` conjugates its automorphism of the torus by `σS`. -/
theorem isNormalizingPoint_comp {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X}
    {τ : S ≅ S} (hn : IsNormalizingPoint s n τ) :
    IsNormalizingPoint s (n ≫ σ.hom.hom.hom) (σS.symm ≪≫ τ ≪≫ σS) := by
  unfold IsNormalizingPoint at hn ⊢
  have h1 : s ≫ σ.inv = CommGroupScheme.groupHom σS.inv ≫ s := by
    rw [Iso.comp_inv_eq, Category.assoc, hσ, ← Category.assoc]
    change s = CommGroupScheme.groupHom (σS.inv ≫ σS.hom) ≫ s
    rw [Iso.inv_hom_id]
    exact (Category.id_comp s).symm
  calc s ≫ (G.innerIso (n ≫ σ.hom.hom.hom)).hom
      = s ≫ σ.inv ≫ σ.hom ≫ (G.innerIso (n ≫ σ.hom.hom.hom)).hom := by
        rw [Iso.inv_hom_id_assoc]
    _ = (s ≫ σ.inv) ≫ (G.innerIso n).hom ≫ σ.hom := by
        rw [innerIso_hom_comp σ.hom n, Category.assoc]
    _ = CommGroupScheme.groupHom σS.inv ≫ (s ≫ (G.innerIso n).hom) ≫ σ.hom := by
        rw [h1, Category.assoc, Category.assoc]
    _ = CommGroupScheme.groupHom σS.inv ≫ CommGroupScheme.groupHom τ.hom ≫ s ≫ σ.hom := by
        rw [hn, Category.assoc]
    _ = CommGroupScheme.groupHom (σS.symm ≪≫ τ ≪≫ σS).hom ≫ s := by
        rw [hσ]
        rfl

/-- A normalizing point of `s` moved by `σ`. -/
def transportPoint (n : normalizerPoints s) : normalizerPoints s :=
  ⟨n.val ≫ σ.hom.hom.hom,
    ⟨_, isNormalizingPoint_comp σ σS hσ (isNormalizingPoint_normalizingAut s n)⟩⟩

omit [IsAffineHom G.X.hom] in
theorem weylAction_transportPoint (n : normalizerPoints s) (χ : characterLattice S) :
    weylAction s (transportPoint σ σS hσ n) χ = σS.inv ≫ weylAction s n (σS.hom ≫ χ) := by
  have h : IsNormalizingPoint s (transportPoint σ σS hσ n).val
      (σS.symm ≪≫ normalizingAut s n ≪≫ σS) :=
    isNormalizingPoint_comp σ σS hσ (isNormalizingPoint_normalizingAut s n)
  refine (weylAction_eq s (n := transportPoint σ σS hσ n) h χ).trans ?_
  change σS.inv ≫ (normalizingAut s n).inv ≫ σS.hom ≫ χ = σS.inv ≫ (normalizingAut s n).inv ≫ σS.hom ≫ χ
  rfl

/-- Reflection data transported along an automorphism `σ` of `G` normalizing `s`. -/
def transportData (D : RelativeRootReflectionData s) : RelativeRootReflectionData s where
  coroot α := D.coroot ⟨σS.hom ≫ α.val, hom_comp_mem_relativeRoots σ σS hσ α.property⟩ ≫ σS.hom
  representative α := transportPoint σ σS hσ
    (D.representative ⟨σS.hom ≫ α.val, hom_comp_mem_relativeRoots σ σS hσ α.property⟩)
  pair_self α := by
    rw [← latticePairing_comp]
    exact D.pair_self ⟨σS.hom ≫ α.val, hom_comp_mem_relativeRoots σ σS hσ α.property⟩
  action α χ := by
    refine (weylAction_transportPoint σ σS hσ
      (D.representative ⟨σS.hom ≫ α.val, hom_comp_mem_relativeRoots σ σS hσ α.property⟩)
      χ).trans ?_
    rw [D.action ⟨σS.hom ≫ α.val, hom_comp_mem_relativeRoots σ σS hσ α.property⟩ (σS.hom ≫ χ),
      Preadditive.comp_sub, Preadditive.comp_zsmul,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, latticePairing_comp]

/-- If the coroots of reflection data are unique, they are equivariant under `σ`. -/
theorem coroot_transport (D : RelativeRootReflectionData s)
    (huniq : ∀ D' : RelativeRootReflectionData s, D'.coroot = D.coroot) (α : relativeRoots s) :
    D.coroot ⟨σS.hom ≫ α.val, hom_comp_mem_relativeRoots σ σS hσ α.property⟩ ≫ σS.hom =
      D.coroot α :=
  congrFun (huniq (transportData σ σS hσ D)) α

end Transport

section Orthogonal

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {s : S.toGrp ⟶ G} [Mono s.hom.hom.left]

open RelativeRootSystem Langlands.LinearAlgebra.RationalSpan in
/-- Two distinct, non-opposite roots whose sum and difference are not roots are orthogonal. -/
theorem latticePairing_coroot_eq_zero (D : RelativeRootReflectionData s)
    (hS : IsSplitTorus S.toGrp) (hfin : (relativeRoots s).Finite) {γ γ' : relativeRoots s}
    (hne : γ ≠ γ') (hneg : γ.val ≠ -γ'.val) (hadd : γ.val + γ'.val ∉ relativeRoots s)
    (hsub : γ.val - γ'.val ∉ relativeRoots s) :
    latticePairing S γ.val (D.coroot γ') = 0 := by
  have : Finite (relativeRoots s) := hfin.to_subtype
  have := D.rootPairing_isCrystallographic hS hfin
  have hroot : ∀ δ : relativeRoots s,
      ((D.rootPairing hS hfin).root δ).1 = toRat δ.val := fun _ => rfl
  have key := (D.rootPairing hS hfin).pairing_eq_zero_of_add_notMem_of_sub_notMem hne ?_ ?_ ?_
  · have h : (D.rootPairing hS hfin).pairing γ γ' = (latticePairing S γ.val (D.coroot γ') : ℚ) :=
      corootFunctional_rootVector s _ γ
    rw [h] at key
    exact_mod_cast key
  · intro h
    apply hneg
    apply hS.character_toRat_injective
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_neg, hroot] at h'
    rw [h', map_neg]
  · rintro ⟨δ, hδ⟩
    apply hadd
    have h' := congrArg Subtype.val hδ
    simp only [Submodule.coe_add, hroot, ← map_add] at h'
    rw [← hS.character_toRat_injective h']
    exact δ.property
  · rintro ⟨δ, hδ⟩
    apply hsub
    have h' := congrArg Subtype.val hδ
    simp only [Submodule.coe_sub, hroot, ← map_sub] at h'
    rw [← hS.character_toRat_injective h']
    exact δ.property

/-- The product of the reflection representatives of a list of distinct pairwise orthogonal
roots acts on characters by subtracting all the reflection terms. -/
theorem weylAction_list_prod (D : RelativeRootReflectionData s) (l : List (relativeRoots s))
    (hl : l.Nodup)
    (horth : ∀ γ ∈ l, ∀ γ' ∈ l, γ ≠ γ' → latticePairing S γ.val (D.coroot γ') = 0)
    (χ : characterLattice S) :
    weylAction s (l.map D.representative).prod χ =
      χ - (l.map fun γ => latticePairing S χ (D.coroot γ) • γ.val).sum := by
  induction l with
  | nil => simp
  | cons γ₀ l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2 (fun γ hγ γ' hγ' =>
      horth γ (List.mem_cons_of_mem _ hγ) γ' (List.mem_cons_of_mem _ hγ'))
    have h0 : (latticePairing S).flip (D.coroot γ₀)
        (l.map fun γ => latticePairing S χ (D.coroot γ) • γ.val).sum = 0 := by
      rw [map_list_sum, List.map_map]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
      have hne : γ ≠ γ₀ := fun h => hl.1 (h ▸ hγ)
      simp only [Function.comp_apply, LinearMap.flip_apply, map_zsmul,
        horth γ (List.mem_cons_of_mem _ hγ) γ₀ List.mem_cons_self hne, smul_zero]
    rw [LinearMap.flip_apply] at h0
    rw [List.map_cons, List.prod_cons, map_mul, LinearEquiv.mul_apply, ih', D.action,
      List.map_cons, List.sum_cons, map_sub, LinearMap.sub_apply, h0, sub_zero]
    abel

/-- The product of the reflection representatives of a finite set of pairwise orthogonal
roots acts on characters by subtracting all the reflection terms. -/
theorem weylAction_finset_prod (D : RelativeRootReflectionData s) (O : Finset (relativeRoots s))
    (horth : ∀ γ ∈ O, ∀ γ' ∈ O, γ ≠ γ' → latticePairing S γ.val (D.coroot γ') = 0)
    (χ : characterLattice S) :
    weylAction s (O.toList.map D.representative).prod χ =
      χ - ∑ γ ∈ O, latticePairing S χ (D.coroot γ) • γ.val := by
  rw [weylAction_list_prod D O.toList O.nodup_toList (fun γ hγ γ' hγ' =>
    horth γ (Finset.mem_toList.mp hγ) γ' (Finset.mem_toList.mp hγ')), Finset.sum_map_toList]

end Orthogonal

end FixedSubtorusReflection

end Langlands.GroupScheme

namespace Langlands.GroupScheme.FixedSubtorusReflection

variable {k : Type u} [Field k]

section Orbit

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {s : S.toGrp ⟶ G} [Mono s.hom.hom.left]

/-- The automorphism of `S` through which the product of the reflection representatives of an
orthogonal set of roots normalizes `s`, acts on cocharacters by subtracting the coroot terms. -/
theorem comp_normalizingAut_inv (D : RelativeRootReflectionData s) (hS : IsSplitTorus S.toGrp)
    (O : Finset (relativeRoots s))
    (horth : ∀ γ ∈ O, ∀ γ' ∈ O, γ ≠ γ' → latticePairing S γ.val (D.coroot γ') = 0)
    (ν : cocharacterLattice S) :
    ν ≫ (normalizingAut s (O.toList.map D.representative).prod).inv =
      ν - ∑ γ ∈ O, latticePairing S γ.val ν • D.coroot γ := by
  apply cocharacter_ext hS
  intro χ
  rw [← latticePairing_comp, ← weylAction_apply, weylAction_finset_prod D O horth]
  simp only [map_sub, map_sum, map_zsmul, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => mul_comm _ _

/-- The pairing of a root of an orthogonal set with the coroot of another root of it. -/
theorem latticePairing_coroot_finset (D : RelativeRootReflectionData s)
    (O : Finset (relativeRoots s))
    (horth : ∀ γ ∈ O, ∀ γ' ∈ O, γ ≠ γ' → latticePairing S γ.val (D.coroot γ') = 0)
    {γ' : relativeRoots s} (hγ' : γ' ∈ O) (c : relativeRoots s → ℤ) :
    latticePairing S γ'.val (∑ γ ∈ O, c γ • D.coroot γ) = 2 * c γ' := by
  rw [map_sum, Finset.sum_eq_single γ']
  · rw [map_zsmul, D.pair_self, smul_eq_mul, mul_comm]
  · intro γ hγ hne
    rw [map_zsmul, horth γ' hγ' γ hγ (Ne.symm hne), smul_zero]
  · intro h
    exact absurd hγ' h

/-- The automorphism of `S` of an orthogonal set of roots is an involution. -/
theorem normalizingAut_inv_comp_inv (D : RelativeRootReflectionData s) (hS : IsSplitTorus S.toGrp)
    (O : Finset (relativeRoots s))
    (horth : ∀ γ ∈ O, ∀ γ' ∈ O, γ ≠ γ' → latticePairing S γ.val (D.coroot γ') = 0) :
    (normalizingAut s (O.toList.map D.representative).prod).inv ≫
      (normalizingAut s (O.toList.map D.representative).prod).inv = 𝟙 S := by
  apply hS.hom_ext_of_cocharacters_over_field
  intro ν
  rw [← Category.assoc, comp_normalizingAut_inv D hS O horth,
    comp_normalizingAut_inv D hS O horth, Category.comp_id]
  have h : ∀ γ ∈ O, latticePairing S γ.val
      (ν - ∑ γ ∈ O, latticePairing S γ.val ν • D.coroot γ) = -latticePairing S γ.val ν := by
    intro γ hγ
    rw [map_sub, latticePairing_coroot_finset D O horth hγ]
    ring
  have h2 : ∑ γ ∈ O, latticePairing S γ.val
      (ν - ∑ γ ∈ O, latticePairing S γ.val ν • D.coroot γ) • D.coroot γ =
        -∑ γ ∈ O, latticePairing S γ.val ν • D.coroot γ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [h γ hγ, neg_smul]
  rw [h2, sub_neg_eq_add, sub_add_cancel]

/-- For an orthogonal set of roots, the automorphism of `S` equals its inverse. -/
theorem normalizingAut_hom_eq_inv (D : RelativeRootReflectionData s) (hS : IsSplitTorus S.toGrp)
    (O : Finset (relativeRoots s))
    (horth : ∀ γ ∈ O, ∀ γ' ∈ O, γ ≠ γ' → latticePairing S γ.val (D.coroot γ') = 0) :
    (normalizingAut s (O.toList.map D.representative).prod).hom =
      (normalizingAut s (O.toList.map D.representative).prod).inv := by
  rw [← Category.comp_id (normalizingAut s _).hom, ← normalizingAut_inv_comp_inv D hS O horth,
    Iso.hom_inv_id_assoc]

end Orbit

section Restriction

open Classical

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {s : S.toGrp ⟶ G} [Mono s.hom.hom.left]
  {L : Submodule ℤ (cocharacterLattice S)} (R : SplitSubtorusRetract L)

/-- Reflection data for one root `β` of the subtorus `R.hom : A → S`, when no root of `S`
restricts to zero on `A` and the sum of the coroots of the roots with a common restriction is a
cocharacter of `A`. The root `α` is chosen with restriction a positive multiple `m • β` that
is maximal; the roots with the same restriction as `α` are then pairwise orthogonal, their
coroots sum to a cocharacter `μ` of `A` with `⟨α, μ⟩ = 2`, the product of their reflection
representatives normalizes `A`, and the coroot of `β` is `m • μ`. -/
theorem exists_reflection_of_restrict (D : RelativeRootReflectionData s)
    (hS : IsSplitTorus S.toGrp) [Fintype (relativeRoots s)]
    (hres0 : ∀ γ : relativeRoots s, R.hom ≫ γ.val ≠ 0)
    (hsum : ∀ α : relativeRoots s,
      ∑ γ ∈ Finset.univ.filter (fun γ : relativeRoots s => R.hom ≫ γ.val = R.hom ≫ α.val),
        D.coroot γ ∈ L)
    [Mono (CommGroupScheme.groupHom R.hom ≫ s).hom.hom.left]
    (β : relativeRoots (CommGroupScheme.groupHom R.hom ≫ s)) :
    ∃ (c : cocharacterLattice R.torus)
      (n : normalizerPoints (CommGroupScheme.groupHom R.hom ≫ s)),
      latticePairing R.torus β.val c = 2 ∧
      ∀ ψ, weylAction (CommGroupScheme.groupHom R.hom ≫ s) n ψ =
        ψ - latticePairing R.torus ψ c • β.val := by
  classical
  have hA := R.isSplit
  have hfin : (relativeRoots s).Finite := Set.toFinite _
  obtain ⟨hβ0, α₀, hα₀, hα₀β⟩ := (mem_roots_comp_iff hS hA R.hom s β.val).mp β.property
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀, 0 < latticePairing R.torus β.val μ₀ := by
    by_contra h
    push Not at h
    apply hβ0
    apply character_ext hA
    intro μ
    have h1 := h μ
    have h2 := h (-μ)
    rw [map_neg] at h2
    simp only [map_zero, LinearMap.zero_apply]
    omega
  -- the root with maximal restriction along `β`
  let f : relativeRoots s → ℤ := fun γ => latticePairing R.torus (R.hom ≫ γ.val) μ₀
  let C : Finset (relativeRoots s) := Finset.univ.filter
    (fun γ => ∃ m : ℕ, 0 < m ∧ R.hom ≫ γ.val = m • β.val)
  have hC : (⟨α₀, hα₀⟩ : relativeRoots s) ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, one_pos, by rw [one_smul]; exact hα₀β⟩
  obtain ⟨α, hαC, hαmax⟩ := C.exists_max_image f ⟨_, hC⟩
  obtain ⟨m, hm, hαm⟩ := (Finset.mem_filter.mp hαC).2
  have eres : ∀ μ, latticePairing R.torus (R.hom ≫ α.val) μ =
      m * latticePairing R.torus β.val μ := by
    intro μ
    rw [hαm, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  have hfpos : 0 < f α := by
    change 0 < latticePairing R.torus (R.hom ≫ α.val) μ₀
    rw [eres]
    positivity
  have hmax : ∀ δ : relativeRoots s, R.hom ≫ δ.val ≠ R.hom ≫ α.val + R.hom ≫ α.val := by
    intro δ hδ
    have hδC : δ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, m + m, by omega,
      by rw [hδ, hαm, add_nsmul]⟩
    have h1 := hαmax δ hδC
    have h2 : f δ = f α + f α := by
      change latticePairing R.torus (R.hom ≫ δ.val) μ₀ = _
      rw [hδ, map_add, LinearMap.add_apply]
    omega
  -- the roots with the same restriction as `α`
  let O : Finset (relativeRoots s) :=
    Finset.univ.filter (fun γ : relativeRoots s => R.hom ≫ γ.val = R.hom ≫ α.val)
  have hαO : α ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have horth : ∀ γ ∈ O, ∀ γ' ∈ O, γ ≠ γ' → latticePairing S γ.val (D.coroot γ') = 0 := by
    intro γ hγ γ' hγ' hne
    have hγr : R.hom ≫ γ.val = R.hom ≫ α.val := (Finset.mem_filter.mp hγ).2
    have hγ'r : R.hom ≫ γ'.val = R.hom ≫ α.val := (Finset.mem_filter.mp hγ').2
    apply latticePairing_coroot_eq_zero D hS hfin hne
    · intro h
      have h1 : R.hom ≫ γ.val = -(R.hom ≫ γ'.val) := by rw [h, Preadditive.comp_neg]
      rw [hγr, hγ'r] at h1
      have h2 : f α = -f α := by
        change latticePairing R.torus (R.hom ≫ α.val) μ₀ =
          -latticePairing R.torus (R.hom ≫ α.val) μ₀
        conv_lhs => rw [h1]
        rw [map_neg, LinearMap.neg_apply]
      omega
    · intro h
      apply hmax ⟨_, h⟩
      change R.hom ≫ (γ.val + γ'.val) = _
      rw [Preadditive.comp_add, hγr, hγ'r]
    · intro h
      apply hres0 ⟨_, h⟩
      change R.hom ≫ (γ.val - γ'.val) = 0
      rw [Preadditive.comp_sub, hγr, hγ'r, sub_self]
  -- the coroot sum is a cocharacter of `A`
  obtain ⟨μO, hμO⟩ := R.exists_cocharacter (hsum α)
  have hμO' : μO ≫ R.hom = ∑ γ ∈ O, D.coroot γ := hμO
  have hpairO : latticePairing R.torus (R.hom ≫ α.val) μO = 2 := by
    rw [latticePairing_comp, hμO']
    have h := latticePairing_coroot_finset D O horth hαO (fun _ => 1)
    simp only [one_smul, mul_one] at h
    exact h
  -- the normalizing point
  let n : normalizerPoints s := (O.toList.map D.representative).prod
  have hτ : (normalizingAut s n).hom = (normalizingAut s n).inv :=
    normalizingAut_hom_eq_inv D hS O horth
  have hττ : (normalizingAut s n).inv ≫ (normalizingAut s n).inv = 𝟙 S :=
    normalizingAut_inv_comp_inv D hS O horth
  have hτν : ∀ μ : cocharacterLattice R.torus, (μ ≫ R.hom) ≫ (normalizingAut s n).inv =
      (μ - latticePairing R.torus (R.hom ≫ α.val) μ • μO) ≫ R.hom := by
    intro μ
    have h := comp_normalizingAut_inv D hS O horth (μ ≫ R.hom)
    refine h.trans ?_
    rw [Preadditive.sub_comp, Preadditive.zsmul_comp, hμO', Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [← latticePairing_comp, (Finset.mem_filter.mp hγ).2]
  have hL : ∀ μ : cocharacterLattice R.torus, μ ≫ (R.hom ≫ (normalizingAut s n).inv) ∈ L := by
    intro μ
    rw [← Category.assoc, hτν]
    exact R.cocharacter_mem _
  let t : R.torus ⟶ R.torus := (R.hom ≫ (normalizingAut s n).inv) ≫ R.retraction
  have ht : t ≫ R.hom = R.hom ≫ (normalizingAut s n).inv :=
    R.retraction_hom_of_cocharacters hA _ hL
  have htt : t ≫ t = 𝟙 _ := by
    have h1 : (t ≫ t) ≫ R.hom = R.hom := by
      rw [Category.assoc, ht, ← Category.assoc, ht, Category.assoc, hττ, Category.comp_id]
    rw [← Category.comp_id (t ≫ t), ← R.hom_retraction, ← Category.assoc, h1]
  let τA : R.torus ≅ R.torus := ⟨t, t, htt, htt⟩
  have hnorm : IsNormalizingPoint (CommGroupScheme.groupHom R.hom ≫ s) n.val τA := by
    have hn : s ≫ (G.innerIso n.val).hom =
        CommGroupScheme.groupHom (normalizingAut s n).hom ≫ s :=
      isNormalizingPoint_normalizingAut s n
    unfold IsNormalizingPoint
    rw [Category.assoc, hn, hτ]
    change CommGroupScheme.groupHom (R.hom ≫ (normalizingAut s n).inv) ≫ s =
      CommGroupScheme.groupHom (t ≫ R.hom) ≫ s
    rw [ht]
  refine ⟨m • μO, ⟨n.val, ⟨τA, hnorm⟩⟩, ?_, fun ψ => ?_⟩
  · rw [map_nsmul, nsmul_eq_mul, ← eres, hpairO]
  · refine (weylAction_eq _ (n := ⟨n.val, ⟨τA, hnorm⟩⟩) hnorm ψ).trans ?_
    change t ≫ ψ = _
    apply character_ext hA
    intro μ
    have hμt : μ ≫ t = μ - latticePairing R.torus (R.hom ≫ α.val) μ • μO := by
      apply R.cocharacter_injective
      change (μ ≫ t) ≫ R.hom = _
      rw [Category.assoc, ht, ← Category.assoc, hτν]
    rw [latticePairing_comp, hμt, eres]
    simp only [map_sub, map_zsmul, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, nsmul_eq_mul]
    ring

/-- **Reflection data for a subtorus.** If no root of `S` restricts to zero on the subtorus
`R.hom : A → S` and, for every root, the sum of the coroots of the roots with the same
restriction is a cocharacter of `A`, then `A` has finitely many relative roots and reflection
data. -/
theorem relativeRootReflectionData_of_restrict (D : RelativeRootReflectionData s)
    (hS : IsSplitTorus S.toGrp) [Fintype (relativeRoots s)]
    (hres0 : ∀ γ : relativeRoots s, R.hom ≫ γ.val ≠ 0)
    (hsum : ∀ α : relativeRoots s,
      ∑ γ ∈ Finset.univ.filter (fun γ : relativeRoots s => R.hom ≫ γ.val = R.hom ≫ α.val),
        D.coroot γ ∈ L)
    [Mono (CommGroupScheme.groupHom R.hom ≫ s).hom.hom.left] :
    (relativeRoots (CommGroupScheme.groupHom R.hom ≫ s)).Finite ∧
      Nonempty (RelativeRootReflectionData (CommGroupScheme.groupHom R.hom ≫ s)) := by
  refine ⟨?_, ?_⟩
  · refine ((Set.toFinite (relativeRoots s)).image (fun χ => R.hom ≫ χ)).subset ?_
    intro ψ hψ
    obtain ⟨_, χ, hχ, rfl⟩ := (mem_roots_comp_iff hS R.isSplit R.hom s ψ).mp hψ
    exact ⟨χ, hχ, rfl⟩
  · choose c n hpair hact using exists_reflection_of_restrict R D hS hres0 hsum
    exact ⟨⟨c, n, hpair, hact⟩⟩

end Restriction

section Fixed

variable {G : GroupScheme (Spec (CommRingCat.of k))}
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {s : S.toGrp ⟶ G}

/-- The composite of a split subtorus with a retraction and a monomorphism is a monomorphism. -/
theorem mono_groupHom_comp {L : Submodule ℤ (cocharacterLattice S)} (R : SplitSubtorusRetract L)
    [Mono s.hom.hom.left] : Mono (CommGroupScheme.groupHom R.hom ≫ s).hom.hom.left := by
  have := R.mono_hom
  simp only [Grp.comp_hom_hom, Over.comp_left]
  exact mono_comp _ _

open Classical in
/-- **Reflection data for the fixed subtorus.** Let `s : S → G` be a maximal split torus of a
connected reductive group, `σ` an automorphism of `G` acting on `S` through `σS`, and
`R.hom : A → S` a split subtorus whose cocharacters are the `σS`-fixed cocharacters of `S`. If
every root of `S` pairs nontrivially with some fixed cocharacter, then `A` has finitely many
relative roots and reflection data. -/
theorem fixedSubtorus_reflectionData [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (hs : IsMaximalSplitTorus s) (σ : G ≅ G) (σS : S ≅ S) (hσ : s ≫ σ.hom = CommGroupScheme.groupHom σS.hom ≫ s)
    {L : Submodule ℤ (cocharacterLattice S)} (hL : ∀ ν, ν ∈ L ↔ ν ≫ σS.hom = ν)
    (R : SplitSubtorusRetract L)
    (hgen : ∀ α ∈ relativeRoots s, ∃ ν ∈ L, latticePairing S α ν ≠ 0) :
    ∃ hj : Mono (CommGroupScheme.groupHom R.hom ≫ s).hom.hom.left,
      (relativeRoots (CommGroupScheme.groupHom R.hom ≫ s)).Finite ∧
        Nonempty (haveI := hj; RelativeRootReflectionData (CommGroupScheme.groupHom R.hom ≫ s)) := by
  let := hs.isSplitSubtorus.mono
  let : Smooth G.X.hom := hG.smooth
  have hS : IsSplitTorus S.toGrp := hs.isSplitSubtorus.1
  obtain ⟨D, -⟩ := relativeRootReflectionExistence k G hG S s hs
  have hcor := relativeRealCoroot k G hG S s hs D
  have huniq : ∀ D' : RelativeRootReflectionData s, D'.coroot = D.coroot := hcor.2.2.1
  have : Finite (relativeRoots s) := hcor.2.2.2.2.2.2.1
  let : Fintype (relativeRoots s) := Fintype.ofFinite _
  have hj := mono_groupHom_comp R (s := s)
  refine ⟨hj, relativeRootReflectionData_of_restrict R D hS ?_ ?_⟩
  · intro γ h0
    obtain ⟨ν, hνL, hν⟩ := hgen γ.val γ.property
    obtain ⟨μ, rfl⟩ := R.exists_cocharacter hνL
    apply hν
    rw [← latticePairing_comp, h0, map_zero, LinearMap.zero_apply]
  · intro α
    have hRσ : R.hom ≫ σS.hom = R.hom := by
      apply R.isSplit.hom_ext_of_cocharacters_over_field
      intro μ
      rw [← Category.assoc]
      exact (hL _).mp (R.cocharacter_mem μ)
    have hRσ' : R.hom ≫ σS.inv = R.hom := by
      conv_lhs => rw [← hRσ]
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let e : relativeRoots s ≃ relativeRoots s :=
      { toFun := fun γ => ⟨σS.inv ≫ γ.val, inv_comp_mem_relativeRoots σ σS hσ γ.property⟩
        invFun := fun γ => ⟨σS.hom ≫ γ.val, hom_comp_mem_relativeRoots σ σS hσ γ.property⟩
        left_inv := fun γ => Subtype.ext (Iso.hom_inv_id_assoc _ _)
        right_inv := fun γ => Subtype.ext (Iso.inv_hom_id_assoc _ _) }
    have hcoe : ∀ γ : relativeRoots s, D.coroot γ ≫ σS.hom = D.coroot (e γ) := by
      intro γ
      have h := coroot_transport σ σS hσ D huniq (e γ)
      have h2 : (⟨σS.hom ≫ (e γ).val, hom_comp_mem_relativeRoots σ σS hσ (e γ).property⟩ :
          relativeRoots s) = γ :=
        Subtype.ext (Iso.hom_inv_id_assoc _ _)
      rw [h2] at h
      exact h
    rw [hL, Preadditive.sum_comp, Finset.sum_congr rfl fun γ _ => hcoe γ]
    refine Finset.sum_equiv e (fun γ => ?_) (fun γ _ => rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change R.hom ≫ γ.val = R.hom ≫ α.val ↔ R.hom ≫ σS.inv ≫ γ.val = R.hom ≫ α.val
    rw [← Category.assoc, hRσ']

end Fixed

end FixedSubtorusReflection

end Langlands.GroupScheme
