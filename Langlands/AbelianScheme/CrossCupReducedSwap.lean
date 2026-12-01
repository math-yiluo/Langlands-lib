import Langlands.AbelianScheme.CrossCupReducedComparison

/-! # Tensors refining to a first Chern class under a reduced morphism interchanging factors -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} (hI : I * I = ⊥)
  {A B A' B' : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  (U' : Scheme.AffineOpenCover.{u} A'.X.left) (V' : Scheme.AffineOpenCover.{u} B'.X.left)
  [Finite U.I₀] [Finite V.I₀] [Finite U'.I₀] [Finite V'.I₀]

local notation "hP" => abelianProductIsPullback A B
local notation "hP'" => abelianProductIsPullback A' B'
set_option quotPrecheck false in
local notation "πAB" => (A.X ⊗ B.X).hom
set_option quotPrecheck false in
local notation "πAB'" => (A'.X ⊗ B'.X).hom

variable (nP : quotientReduction (A'.X ⊗ B'.X).hom I ⟶ quotientReduction (A.X ⊗ B.X).hom I)
  (hnP : nP ≫ pullback.snd (A.X ⊗ B.X).hom (quotientBaseMap I) =
    pullback.snd (A'.X ⊗ B'.X).hom (quotientBaseMap I))

set_option maxHeartbeats 1000000 in
include hnP in
/-- The degree-one hypothesis for the first target factor when the reduced
morphism sends it to the second source factor. -/
theorem refinedFirstPullback_reduced_swap (a : quotientBaseChange I B' ⟶ quotientBaseChange I A)
    (h : nP ≫ fstReduction A B I = sndReduction A' B' I ≫ hom a)
    (E : CompatibleDeRhamCharts a V' U)
    (V₁ : Scheme.AffineOpenCover.{u} (A.X ⊗ B.X).left) [Finite V₁.I₀]
    (ρ : V₁.I₀ → (productAffineCover (hP) U V).I₀)
    (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover (hP) U V) (ρ k))
    (V₁' : Scheme.AffineOpenCover.{u} (A'.X ⊗ B'.X).left) [Finite V₁'.I₀]
    (ρ' : V₁'.I₀ → (productAffineCover (hP') U' V').I₀)
    (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover (hP') U' V') (ρ' k))
    (γ : V₁'.I₀ → V₁.I₀)
    (hγ : ∀ k, quotientReductionMap (πAB') I ⁻¹ᵁ coverOpens V₁' k ≤
      (nP ≫ quotientReductionMap (πAB) I) ⁻¹ᵁ coverOpens V₁ (γ k)) :
    (refinedSecondPullback (πP := πAB') rfl (hP') U' V' V₁' ρ' hρ').comp (E.pullbackH1 hI) =
      (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI nP hnP γ hγ).comp
        (refinedFirstPullback (πP := πAB) rfl (hP) U V V₁ ρ hρ) :=
  refinedProjectionPullback_reduced I hI
    (pullback.fst A.X.hom B.X.hom) rfl (pullback.snd A'.X.hom B'.X.hom) (snd_comp_eq A' B')
    (fstReduction A B I) (reductionMap_snd I _ _) (reductionMap_fst I _ _)
    (sndReduction A' B' I) (reductionMap_snd I _ _) (reductionMap_fst I _ _)
    (hom a) (hom_quotient_over a) nP hnP h U V'
    (productAffineCover (hP) U V) (productAffineCover (hP') U' V')
    Prod.fst (productAffineCover_le_fstPreimage (hP) U V)
    Prod.snd (productAffineCover_le_sndPreimage (hP') U' V')
    E.index E.le_preimage V₁ ρ hρ V₁' ρ' hρ' γ hγ

set_option maxHeartbeats 1000000 in
include hnP in
/-- The degree-one hypothesis for the second target factor when the reduced
morphism sends it to the first source factor. -/
theorem refinedSecondPullback_reduced_swap (b : quotientBaseChange I A' ⟶ quotientBaseChange I B)
    (h : nP ≫ sndReduction A B I = fstReduction A' B' I ≫ hom b)
    (E : CompatibleDeRhamCharts b U' V)
    (V₁ : Scheme.AffineOpenCover.{u} (A.X ⊗ B.X).left) [Finite V₁.I₀]
    (ρ : V₁.I₀ → (productAffineCover (hP) U V).I₀)
    (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover (hP) U V) (ρ k))
    (V₁' : Scheme.AffineOpenCover.{u} (A'.X ⊗ B'.X).left) [Finite V₁'.I₀]
    (ρ' : V₁'.I₀ → (productAffineCover (hP') U' V').I₀)
    (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover (hP') U' V') (ρ' k))
    (γ : V₁'.I₀ → V₁.I₀)
    (hγ : ∀ k, quotientReductionMap (πAB') I ⁻¹ᵁ coverOpens V₁' k ≤
      (nP ≫ quotientReductionMap (πAB) I) ⁻¹ᵁ coverOpens V₁ (γ k)) :
    (refinedFirstPullback (πP := πAB') rfl (hP') U' V' V₁' ρ' hρ').comp (E.pullbackH1 hI) =
      (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI nP hnP γ hγ).comp
        (refinedSecondPullback (πP := πAB) rfl (hP) U V V₁ ρ hρ) :=
  refinedProjectionPullback_reduced I hI
    (pullback.snd A.X.hom B.X.hom) (snd_comp_eq A B) (pullback.fst A'.X.hom B'.X.hom) rfl
    (sndReduction A B I) (reductionMap_snd I _ _) (reductionMap_fst I _ _)
    (fstReduction A' B' I) (reductionMap_snd I _ _) (reductionMap_fst I _ _)
    (hom b) (hom_quotient_over b) nP hnP h V U'
    (productAffineCover (hP) U V) (productAffineCover (hP') U' V')
    Prod.snd (productAffineCover_le_sndPreimage (hP) U V)
    Prod.fst (productAffineCover_le_fstPreimage (hP') U' V')
    E.index E.le_preimage V₁ ρ hρ V₁' ρ' hρ' γ hγ

set_option quotPrecheck false in
local notation "κ" => crossCupH1 (πP := πAB) rfl (hP) U V

variable (a₁ : quotientBaseChange I A' ⟶ quotientBaseChange I A)
  (b₁ : quotientBaseChange I B' ⟶ quotientBaseChange I B)
  (a₂ : quotientBaseChange I B' ⟶ quotientBaseChange I A)
  (b₂ : quotientBaseChange I A' ⟶ quotientBaseChange I B)
  (n₁ n₂ : quotientReduction (A'.X ⊗ B'.X).hom I ⟶ quotientReduction (A.X ⊗ B.X).hom I)
  (hn₁ : n₁ ≫ pullback.snd (A.X ⊗ B.X).hom (quotientBaseMap I) =
    pullback.snd (A'.X ⊗ B'.X).hom (quotientBaseMap I))
  (hn₂ : n₂ ≫ pullback.snd (A.X ⊗ B.X).hom (quotientBaseMap I) =
    pullback.snd (A'.X ⊗ B'.X).hom (quotientBaseMap I))

set_option maxHeartbeats 5000000 in
include hn₁ hn₂ in
/-- `tensorMap_deRhamPullbackH1_eq_neg_comm_of_pullbackIso` on covers of the
source factors carrying compatible chart assignments for all four maps. -/
theorem tensorMap_compatiblePullback_eq_neg_comm_of_pullbackIso
    (h₁₁ : n₁ ≫ fstReduction A B I = fstReduction A' B' I ≫ hom a₁)
    (h₁₂ : n₁ ≫ sndReduction A B I = sndReduction A' B' I ≫ hom b₁)
    (h₂₁ : n₂ ≫ fstReduction A B I = sndReduction A' B' I ≫ hom a₂)
    (h₂₂ : n₂ ≫ sndReduction A B I = fstReduction A' B' I ≫ hom b₂)
    (L : Langlands.AlgebraicGeometry.Picard.LineBundle (A.X ⊗ B.X).left)
    (α : (Scheme.Modules.pullback (n₁ ≫ quotientReductionMap (πAB) I)).obj L.obj ≅
      (Scheme.Modules.pullback (n₂ ≫ quotientReductionMap (πAB) I)).obj L.obj)
    (Ea : Scheme.AffineOpenCover.{u} A'.X.left) (Eb : Scheme.AffineOpenCover.{u} B'.X.left)
    [Finite Ea.I₀] [Finite Eb.I₀]
    (ca₁ : CompatibleDeRhamCharts a₁ Ea U) (cb₁ : CompatibleDeRhamCharts b₁ Eb V)
    (ca₂ : CompatibleDeRhamCharts a₂ Eb U) (cb₂ : CompatibleDeRhamCharts b₂ Ea V)
    (t : H1 A.X.hom U ⊗[R] H1 B.X.hom V)
    (ht : RefinesToFirstChern (πAB) (productAffineCover (hP) U V) L (κ t)) :
    TensorProduct.map (ca₁.pullbackH1 hI) (cb₁.pullbackH1 hI) t =
      -TensorProduct.comm R _ _ (TensorProduct.map (ca₂.pullbackH1 hI) (cb₂.pullbackH1 hI) t) := by
  obtain ⟨V₁', hfin, ρ', hρ', heq⟩ := exists_refinementH2_crossCupH1_eq_neg_comm_of_pullbackIso I hI
    rfl (hP) rfl (hP') U V Ea Eb
    (hcomp := QuasiCompact.compactSpace_of_compactSpace (πAB'))
    (ca₁.pullbackH1 hI) (cb₁.pullbackH1 hI) L n₁ n₂ hn₁ hn₂ α
    (ca₂.pullbackH1 hI) (cb₂.pullbackH1 hI)
    (fun V₁ _ ρ hρ V₁' _ ρ' hρ' γ hγ => refinedFirstPullback_reduced hI a₁ U V Ea Eb
      n₁ hn₁ h₁₁ ca₁ V₁ ρ hρ V₁' ρ' hρ' γ hγ)
    (fun V₁ _ ρ hρ V₁' _ ρ' hρ' γ hγ => refinedSecondPullback_reduced hI b₁ U V Ea Eb
      n₁ hn₁ h₁₂ cb₁ V₁ ρ hρ V₁' ρ' hρ' γ hγ)
    (fun V₁ _ ρ hρ V₁' _ ρ' hρ' γ hγ => refinedFirstPullback_reduced_swap hI U V Ea Eb
      n₂ hn₂ a₂ h₂₁ ca₂ V₁ ρ hρ V₁' ρ' hρ' γ hγ)
    (fun V₁ _ ρ hρ V₁' _ ρ' hρ' γ hγ => refinedSecondPullback_reduced_swap hI U V Ea Eb
      n₂ hn₂ b₂ h₂₂ cb₂ V₁ ρ hρ V₁' ρ' hρ' γ hγ) t ht
  obtain ⟨n, hn, ⟨E'⟩⟩ := exists_abelianProductFrame A' B'
  rw [← map_neg, ← map_neg] at heq
  have hcup := (refinementH2_bijective (πAB') (productAffineCover (hP') Ea Eb)
    V₁' ρ' hρ' E').1 heq
  exact crossCupH1_injective_abelian A' B' Ea Eb hcup

set_option maxHeartbeats 2000000 in
include hn₁ hn₂ in
/-- Let `n₁` be a morphism of the reductions of the products reducing `a₁ × b₁`,
and `n₂` one interchanging the factors, with first component `a₂` from the
second source factor and second component `b₂` from the first. If they pull a
line bundle back to isomorphic bundles, then on the tensor whose cross cup
product refines to its first Chern class, `a₁^* ⊗ b₁^*` is minus the
interchange of `a₂^* ⊗ b₂^*`. -/
theorem tensorMap_deRhamPullbackH1_eq_neg_comm_of_pullbackIso
    (h₁₁ : n₁ ≫ fstReduction A B I = fstReduction A' B' I ≫ hom a₁)
    (h₁₂ : n₁ ≫ sndReduction A B I = sndReduction A' B' I ≫ hom b₁)
    (h₂₁ : n₂ ≫ fstReduction A B I = sndReduction A' B' I ≫ hom a₂)
    (h₂₂ : n₂ ≫ sndReduction A B I = fstReduction A' B' I ≫ hom b₂)
    (L : Langlands.AlgebraicGeometry.Picard.LineBundle (A.X ⊗ B.X).left)
    (α : (Scheme.Modules.pullback (n₁ ≫ quotientReductionMap (πAB) I)).obj L.obj ≅
      (Scheme.Modules.pullback (n₂ ≫ quotientReductionMap (πAB) I)).obj L.obj)
    (t : H1 A.X.hom U ⊗[R] H1 B.X.hom V)
    (ht : RefinesToFirstChern (πAB) (productAffineCover (hP) U V) L (κ t)) :
    TensorProduct.map (deRhamPullbackH1 hI U' U a₁) (deRhamPullbackH1 hI V' V b₁) t =
      -TensorProduct.comm R _ _ (TensorProduct.map (deRhamPullbackH1 hI V' U a₂)
        (deRhamPullbackH1 hI U' V b₂) t) := by
  have : CompactSpace A'.X.left := QuasiCompact.compactSpace_of_compactSpace A'.X.hom
  have : CompactSpace B'.X.left := QuasiCompact.compactSpace_of_compactSpace B'.X.hom
  obtain ⟨Ea₁⟩ := nonempty_reducedChartRefinement A'.X.hom I hI
    (hom a₁ ≫ quotientReductionMap A.X.hom I) U' U
  obtain ⟨Ea₂⟩ := nonempty_reducedChartRefinement A'.X.hom I hI
    (hom b₂ ≫ quotientReductionMap B.X.hom I) Ea₁.cover V
  let σa : Ea₂.cover.I₀ → U'.I₀ := Ea₁.sourceIndex ∘ Ea₂.sourceIndex
  have hσa : ∀ i, coverOpens Ea₂.cover i ≤ coverOpens U' (σa i) :=
    fun i => (Ea₂.sourceLE i).trans (Ea₁.sourceLE (Ea₂.sourceIndex i))
  let τa : Ea₂.cover.I₀ → U.I₀ := Ea₁.targetIndex ∘ Ea₂.sourceIndex
  have hτa : ∀ i, quotientReductionMap A'.X.hom I ⁻¹ᵁ coverOpens Ea₂.cover i ≤
      (hom a₁ ≫ quotientReductionMap A.X.hom I) ⁻¹ᵁ coverOpens U (τa i) :=
    fun i => ((quotientReductionMap A'.X.hom I).preimage_mono (Ea₂.sourceLE i)).trans
      (Ea₁.targetLE (Ea₂.sourceIndex i))
  obtain ⟨Eb₁⟩ := nonempty_reducedChartRefinement B'.X.hom I hI
    (hom b₁ ≫ quotientReductionMap B.X.hom I) V' V
  obtain ⟨Eb₂⟩ := nonempty_reducedChartRefinement B'.X.hom I hI
    (hom a₂ ≫ quotientReductionMap A.X.hom I) Eb₁.cover U
  let σb : Eb₂.cover.I₀ → V'.I₀ := Eb₁.sourceIndex ∘ Eb₂.sourceIndex
  have hσb : ∀ i, coverOpens Eb₂.cover i ≤ coverOpens V' (σb i) :=
    fun i => (Eb₂.sourceLE i).trans (Eb₁.sourceLE (Eb₂.sourceIndex i))
  let τb : Eb₂.cover.I₀ → V.I₀ := Eb₁.targetIndex ∘ Eb₂.sourceIndex
  have hτb : ∀ i, quotientReductionMap B'.X.hom I ⁻¹ᵁ coverOpens Eb₂.cover i ≤
      (hom b₁ ≫ quotientReductionMap B.X.hom I) ⁻¹ᵁ coverOpens V (τb i) :=
    fun i => ((quotientReductionMap B'.X.hom I).preimage_mono (Eb₂.sourceLE i)).trans
      (Eb₁.targetLE (Eb₂.sourceIndex i))
  let ca₁ : CompatibleDeRhamCharts a₁ Ea₂.cover U := ⟨τa, hτa⟩
  let cb₂ : CompatibleDeRhamCharts b₂ Ea₂.cover V := ⟨Ea₂.targetIndex, Ea₂.targetLE⟩
  let cb₁ : CompatibleDeRhamCharts b₁ Eb₂.cover V := ⟨τb, hτb⟩
  let ca₂ : CompatibleDeRhamCharts a₂ Eb₂.cover U := ⟨Eb₂.targetIndex, Eb₂.targetLE⟩
  have hda₁ : ((CompatibleDeRhamCharts.ofRefinement (I := I) σa hσa).pullbackH1 hI).comp
      (deRhamPullbackH1 hI U' U a₁) = ca₁.pullbackH1 hI :=
    deRhamPullbackH1_on_refinement hI U' U a₁ ⟨Ea₂.cover, σa, hσa, τa, hτa⟩
  have hdb₂ : ((CompatibleDeRhamCharts.ofRefinement (I := I) σa hσa).pullbackH1 hI).comp
      (deRhamPullbackH1 hI U' V b₂) = cb₂.pullbackH1 hI :=
    deRhamPullbackH1_on_refinement hI U' V b₂
      ⟨Ea₂.cover, σa, hσa, Ea₂.targetIndex, Ea₂.targetLE⟩
  have hdb₁ : ((CompatibleDeRhamCharts.ofRefinement (I := I) σb hσb).pullbackH1 hI).comp
      (deRhamPullbackH1 hI V' V b₁) = cb₁.pullbackH1 hI :=
    deRhamPullbackH1_on_refinement hI V' V b₁ ⟨Eb₂.cover, σb, hσb, τb, hτb⟩
  have hda₂ : ((CompatibleDeRhamCharts.ofRefinement (I := I) σb hσb).pullbackH1 hI).comp
      (deRhamPullbackH1 hI V' U a₂) = ca₂.pullbackH1 hI :=
    deRhamPullbackH1_on_refinement hI V' U a₂
      ⟨Eb₂.cover, σb, hσb, Eb₂.targetIndex, Eb₂.targetLE⟩
  have hmap := tensorMap_compatiblePullback_eq_neg_comm_of_pullbackIso hI U V a₁ b₁ a₂ b₂
    n₁ n₂ hn₁ hn₂ h₁₁ h₁₂ h₂₁ h₂₂ L α Ea₂.cover Eb₂.cover ca₁ cb₁ ca₂ cb₂ t ht
  have hra := CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective (I := I) hI σa hσa
  have hrb := CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective (I := I) hI σb hσb
  have hinj : Function.Injective (TensorProduct.map
      ((CompatibleDeRhamCharts.ofRefinement (I := I) σa hσa).pullbackH1 hI)
      ((CompatibleDeRhamCharts.ofRefinement (I := I) σb hσb).pullbackH1 hI)) :=
    fun x y h => (TensorProduct.congr (LinearEquiv.ofBijective _ hra)
      (LinearEquiv.ofBijective _ hrb)).injective h
  have eL : TensorProduct.map ((CompatibleDeRhamCharts.ofRefinement (I := I) σa hσa).pullbackH1 hI)
      ((CompatibleDeRhamCharts.ofRefinement (I := I) σb hσb).pullbackH1 hI)
      (TensorProduct.map (deRhamPullbackH1 hI U' U a₁) (deRhamPullbackH1 hI V' V b₁) t) =
      TensorProduct.map (ca₁.pullbackH1 hI) (cb₁.pullbackH1 hI) t := by
    have k := LinearMap.congr_fun (TensorProduct.map_comp
      ((CompatibleDeRhamCharts.ofRefinement (I := I) σa hσa).pullbackH1 hI)
      ((CompatibleDeRhamCharts.ofRefinement (I := I) σb hσb).pullbackH1 hI)
      (deRhamPullbackH1 hI U' U a₁) (deRhamPullbackH1 hI V' V b₁)) t
    rw [hda₁, hdb₁] at k
    exact k.symm
  have eR : TensorProduct.map ((CompatibleDeRhamCharts.ofRefinement (I := I) σa hσa).pullbackH1 hI)
      ((CompatibleDeRhamCharts.ofRefinement (I := I) σb hσb).pullbackH1 hI)
      (-TensorProduct.comm R _ _ (TensorProduct.map (deRhamPullbackH1 hI V' U a₂)
        (deRhamPullbackH1 hI U' V b₂) t)) =
      -TensorProduct.comm R _ _ (TensorProduct.map (ca₂.pullbackH1 hI) (cb₂.pullbackH1 hI) t) := by
    have k := LinearMap.congr_fun (TensorProduct.map_comp
      ((CompatibleDeRhamCharts.ofRefinement (I := I) σb hσb).pullbackH1 hI)
      ((CompatibleDeRhamCharts.ofRefinement (I := I) σa hσa).pullbackH1 hI)
      (deRhamPullbackH1 hI V' U a₂) (deRhamPullbackH1 hI U' V b₂)) t
    rw [hda₂, hdb₂] at k
    exact (LinearMap.map_neg _ _).trans (congrArg Neg.neg ((TensorProduct.map_comm _ _ _).trans
      (congrArg (TensorProduct.comm R _ _) k.symm)))
  apply hinj
  rw [eL, eR]
  exact hmap

end Langlands.AbelianScheme
