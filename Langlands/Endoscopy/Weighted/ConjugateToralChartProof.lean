import Langlands.Endoscopy.Weighted.ConjugateToralChart
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Lie.GaloisTowerCharacterValue
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # The Weyl correction and descent of tangent evaluations -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard
open Langlands.GroupScheme.StarActionIndependence

namespace Langlands.Endoscopy.Weighted

universe u v

variable {F : Type u} [Field F]

local notation "K" => SeparableClosure F
local notation "B" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "torBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

variable {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ M}

private theorem chart_normalizer (P : GaloisPinningData F K M)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((B).obj M).X}
    {τ : (torBC).obj P.torus ≅ (torBC).obj P.torus}
    (hn : IsConjugatingPoint (C := (torBC).obj P.torus) (C' := (torBC).obj P.torus)
      ((B).map P.inclusion) ((B).map P.inclusion) n τ) :
    ∃ w ∈ P.rootDatum.weylGroup, ∀ χ, w.weightMap χ = τ.inv ≫ χ :=
  exists_weyl_of_isNormalizingPoint P.toSplitPinning
    (isNormalizingPoint_of_isConjugatingPoint P hn)

private theorem chart_comp (P : GaloisPinningData F K M)
    {c : (torBC).obj T ≅ (torBC).obj P.torus}
    {d : (torBC).obj P.torus ≅ (torBC).obj T}
    (σ : Gal(K/F))
    (hd : ∀ χ, d.inv ≫ characterLattice.galoisRepresentation F K P.torus σ χ =
      characterLattice.galoisRepresentation F K T σ (c.hom ≫ χ))
    (w : P.rootDatum.Aut) (hw : ∀ χ, w.weightMap χ = (d ≪≫ c).inv ≫ χ) :
    ∀ χ, characterLattice.galoisRepresentation F K T σ (c.hom ≫ χ) =
      c.hom ≫ w.weightMap (characterLattice.galoisRepresentation F K P.torus σ χ) := by
  intro χ
  rw [hw, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc, hd]

private theorem chart_weyl (P : GaloisPinningData F K M)
    {c : (torBC).obj T ≅ (torBC).obj P.torus}
    {g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((B).obj M).X}
    (hc : CommGroupScheme.groupHom c.hom ≫ (B).map P.inclusion =
      (B).map j ≫ (((B).obj M).innerIso g).hom) (σ : Gal(K/F)) :
    ∃ w ∈ P.rootDatum.weylGroup, ∀ χ : geometricCharacters (F := F) P.torus,
      characterLattice.galoisRepresentation F K T σ (c.hom ≫ χ) =
        c.hom ≫ w.weightMap (characterLattice.galoisRepresentation F K P.torus σ χ) := by
  have hg : IsConjugatingPoint (C := (torBC).obj T) (C' := (torBC).obj P.torus)
      ((B).map j) ((B).map P.inclusion) g c := hc.symm
  have hσ := hg.inv.baseChange_descent (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) P.inclusion j
  obtain ⟨w, hw, hwχ⟩ := chart_normalizer P (hσ.mul hg)
  refine ⟨w, hw, chart_comp P σ (fun χ => ?_) w hwχ⟩
  rw [characterLattice.galoisRepresentation_apply, characterLattice.galoisRepresentation_apply]
  exact descentTransport_inv_comp (T := P.torus) (T' := T) (algebraBaseMap F K)
    (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) c.symm χ

private theorem chart_reflections {D : BasedDatum} {S : Set D.I} {Γ : Type v} [Group Γ]
  {r : Γ →* D.datum.Aut} {π : Gal(K/F) →* Γ}
    {P : GaloisPinningData F K M} {e : D.X ≃ₗ[ℤ] geometricCharacters (F := F) P.torus}
    (he : PinnedChart S r π P e)
    (w : P.rootDatum.Aut) (hw : w ∈ P.rootDatum.weylGroup) :
    ∃ a ∈ Subgroup.closure (D.datum.reflection '' S), ∀ y, w.weightMap (e y) = e (a y) := by
  have hm : w.weightEquiv ∈ Subgroup.closure (Set.range P.rootDatum.reflection) := by
    rw [← P.rootDatum.range_weylGroup_weightHom]
    exact ⟨⟨w, hw⟩, rfl⟩
  suffices ∀ f ∈ Subgroup.closure (Set.range P.rootDatum.reflection),
      ∃ a ∈ Subgroup.closure (D.datum.reflection '' S), ∀ y, f (e y) = e (a y) from
    this _ hm
  intro f hf
  induction hf using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    obtain ⟨a, ha, h⟩ := he.1 i
    exact ⟨_, Subgroup.subset_closure ⟨a, ha, rfl⟩, h⟩
  | one => exact ⟨1, one_mem _, fun _ => rfl⟩
  | mul f g _ _ ihf ihg =>
    obtain ⟨a, ha, h⟩ := ihf
    obtain ⟨b, hb, k⟩ := ihg
    refine ⟨a * b, mul_mem ha hb, fun y => ?_⟩
    exact (congrArg f (k y)).trans (h (b y))
  | inv f _ ih =>
    obtain ⟨a, ha, h⟩ := ih
    refine ⟨a⁻¹, inv_mem ha, fun y => ?_⟩
    apply f.injective
    change f (f.symm (e y)) = f (e (a.symm y))
    rw [LinearEquiv.apply_symm_apply, h, LinearEquiv.apply_symm_apply]

private theorem chart_galois {D : BasedDatum} {S : Set D.I} {Γ : Type v} [Group Γ]
  {r : Γ →* D.datum.Aut} {π : Gal(K/F) →* Γ}
    {P : GaloisPinningData F K M} {e : D.X ≃ₗ[ℤ] geometricCharacters (F := F) P.torus}
    (he : PinnedChart S r π P e)
    {c : (torBC).obj T ≅ (torBC).obj P.torus}
    {g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((B).obj M).X}
    (hc : CommGroupScheme.groupHom c.hom ≫ (B).map P.inclusion =
      (B).map j ≫ (((B).obj M).innerIso g).hom) (σ : Gal(K/F)) :
    ∃ a ∈ Subgroup.closure (D.datum.reflection '' S),
      latticeAction (e.trans (chartPullback c)) σ = (a * (r (π σ)).weightEquiv).toLinearMap := by
  obtain ⟨w, hw, h⟩ := chart_weyl P hc σ
  obtain ⟨a, ha, ha'⟩ := chart_reflections he w hw
  refine ⟨a, ha, ?_⟩
  apply LinearMap.ext
  intro y
  apply (e.trans (chartPullback c)).injective
  change (e.trans (chartPullback c)) ((e.trans (chartPullback c)).symm
    (characterLattice.galoisRepresentation F K T σ (c.hom ≫ e y))) =
      c.hom ≫ e (a ((r (π σ)).weightEquiv y))
  rw [LinearEquiv.apply_symm_apply, h, he.2, ha']

section Tangent

variable {R : CommRingCat.{u}} {G H L : GroupScheme (Spec R)}
  {A : Type u} [CommRing A] [Algebra R A]

private theorem chart_target_comp (f : G ⟶ H) (h : H ⟶ L) (x : lieKernel G A) :
    Lie.targetMap (f ≫ h) A x = Lie.targetMap h A (Lie.targetMap f A x) :=
  Subtype.ext (Category.assoc x.val f.hom.hom h.hom.hom).symm

private theorem chart_target_id (x : lieKernel G A) :
    Lie.targetMap (𝟙 G) A x = x :=
  Subtype.ext (Category.comp_id x.val)

private theorem chart_target_inv {U V : CommGroupScheme (Spec R)} (c : U ≅ V)
    (ξ : lieKernel V.toGrp A) :
    Lie.targetMap (CommGroupScheme.groupHom c.hom) A
      (Lie.targetMap (CommGroupScheme.groupHom c.inv) A ξ) = ξ := by
  rw [← chart_target_comp]
  change Lie.targetMap (CommGroupScheme.groupHom (c.inv ≫ c.hom)) A ξ = ξ
  rw [Iso.inv_hom_id]
  exact chart_target_id ξ

private theorem chart_target_conj {U V : CommGroupScheme (Spec R)} (c : U ≅ V)
    (i : U.toGrp ⟶ G) (l : V.toGrp ⟶ G) (d : G ≅ G)
    (hc : CommGroupScheme.groupHom c.hom ≫ l = i ≫ d.hom)
    {x : lieKernel G A} {ξ : lieKernel V.toGrp A}
    (hξ : Lie.targetMap l A ξ = Lie.targetMap d.hom A x) :
    Lie.targetMap i A (Lie.targetMap (CommGroupScheme.groupHom c.inv) A ξ) = x := by
  have h : Function.Injective (Lie.targetMap d.hom A) := by
    refine Function.LeftInverse.injective (g := Lie.targetMap d.inv A) ?_
    intro z
    rw [← chart_target_comp, Iso.hom_inv_id, chart_target_id]
  apply h
  rw [← chart_target_comp, ← hc, chart_target_comp, chart_target_inv, hξ]

private theorem chart_eval_inv {U V : CommGroupScheme (Spec R)} (c : U ≅ V)
    (ξ : lieKernel V.toGrp A) (χ : characterLattice V) :
    Lie.characterValue (c.hom ≫ χ) (Lie.targetMap (CommGroupScheme.groupHom c.inv) A ξ).val =
      Lie.characterValue χ ξ.val := by
  rw [Lie.characterValue_comp]
  exact congrArg (Lie.characterValue χ) (congrArg Subtype.val (chart_target_inv c ξ))

end Tangent

omit [IsAffineHom M.X.hom] in
private theorem chart_fixed (hj : Mono j.hom.hom) (x : lieKernel M F)
    (z : lieKernel ((torBC).obj T).toGrp K)
    (hz : Lie.targetMap ((B).map j) K z = Lie.kernelFieldExtension M x)
    (σ : Gal(K/F)) :
    lieKernelMap T.toGrp σ.toAlgHom (Lie.kernelBaseChangeEquiv F K T.toGrp K z) =
      Lie.kernelBaseChangeEquiv F K T.toGrp K z := by
  have hx : Lie.targetMap j K (Lie.kernelBaseChangeEquiv F K T.toGrp K z) =
      lieKernelMap M (Algebra.ofId F K) x := by
    rw [← Lie.kernelBaseChangeEquiv_target, hz]
    exact (Lie.kernelBaseChangeEquiv F K M K).apply_symm_apply _
  apply lieKernelTarget_injective j K hj
  rw [← lieKernelMap_target, hx, ← lieKernelMap_comp]
  have hs : σ.toAlgHom.comp (Algebra.ofId F K) = Algebra.ofId F K := by
    ext
  rw [hs]

private theorem chart_eval_galois (z : lieKernel ((torBC).obj T).toGrp K)
    (σ : Gal(K/F)) (χ : geometricCharacters T)
    (hz : lieKernelMap T.toGrp σ.symm.toAlgHom (Lie.kernelBaseChangeEquiv F K T.toGrp K z) =
      Lie.kernelBaseChangeEquiv F K T.toGrp K z) :
    (Lie.characterValue (characterLattice.galoisRepresentation F K T σ χ) z.val :
      DualNumber K).snd = σ (Lie.characterValue χ z.val : DualNumber K).snd := by
  have h := GaloisPointComparison.characterValue_galoisRepresentation_untwist F K σ T χ
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of F) σ.symm.toAlgHom)
    (fun m => TrivSqZeroExt.ext (σ.symm_apply_apply m) (map_zero σ.symm))
    z.val z.val (congrArg Subtype.val hz)
  apply σ.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  exact congrArg (fun t : (DualNumber K)ˣ => t.val.snd) h

theorem conjugateToralChart {D : BasedDatum} (S : Set D.I) {Γ : Type v} [Group Γ]
    (r : Γ →* D.datum.Aut) {F : Type u} [Field F] (π : Gal(SeparableClosure F/F) →* Γ)
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    (P : GaloisPinningData F (SeparableClosure F) M) (e : D.X ≃ₗ[ℤ] geometricCharacters P.torus) :
    ConjugateToralChartStatement S r π P e := by
  intro he T j hj g c hc x ξ hξ X hX σ
  refine ⟨chart_galois he hc σ, ?_⟩
  let z := Lie.targetMap (CommGroupScheme.groupHom c.inv) (SeparableClosure F) ξ
  have hz : Lie.targetMap ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map j) (SeparableClosure F) z = Lie.kernelFieldExtension M x :=
    chart_target_conj c _ _ _ hc hξ
  let d := e.trans (chartPullback c)
  have hd (y : D.X) : X y = (Lie.characterValue (d y) z.val : DualNumber (SeparableClosure F)).snd := by
    rw [hX]
    exact congrArg (fun t : (DualNumber (SeparableClosure F))ˣ => t.val.snd) (chart_eval_inv c ξ (e y)).symm
  intro y
  rw [hd, hd]
  change (Lie.characterValue (d (d.symm (characterLattice.galoisRepresentation F (SeparableClosure F) T σ
    (d y)))) z.val : DualNumber (SeparableClosure F)).snd = _
  rw [LinearEquiv.apply_symm_apply]
  exact chart_eval_galois z σ (d y) (chart_fixed hj x z hz σ.symm)

end Langlands.Endoscopy.Weighted
