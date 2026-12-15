import Langlands.Covering.KazhdanPatterson.KPFixedCentreTailIn
import Langlands.Covering.KazhdanPatterson.KPFixedCentreBlockAction
import Langlands.Covering.KazhdanPatterson.KPDiscreteArchimedeanFactorProof

/-! # Product integration in local models of the adelic cover -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.RestrictedProductCocycleData

open _root_.MeasureTheory HarmonicAnalysis TraceFormula.RestrictedTensor UnitaryOccurrence
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction

variable {I P : Type} {G : I → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {A : Type} [CommGroup A] (D : RestrictedProductCocycleData K A)

section
variable
  {v : P ↪ I} (S : Set I) [Finite S]
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {J : P → Type} [∀ p, Group (J p)] [∀ p, TopologicalSpace (J p)]
  (e : ∀ p, J p ≃ₜ* (D.localCocycle (v p)).Extension)

set_option hygiene false in
local notation "L" => D.liftedLevel
set_option hygiene false in
local notation "H" => (∀ i : S, (D.localCocycle i.val).Extension)
set_option hygiene false in
local notation "T" => KPBlockTail L v S
set_option hygiene false in
local notation "B" => ((∀ p, J p) × H × T)

/-- Change just the selected places to isomorphic local models. -/
def kpBlockChange : B ≃ₜ* KPBlockDomain L v S where
  toMulEquiv := (MulEquiv.piCongrRight fun p => (e p).toMulEquiv).prodCongr (MulEquiv.refl _)
  continuous_toFun := (Homeomorph.prodCongr (Homeomorph.piCongrRight fun p => (e p).toHomeomorph)
    (Homeomorph.refl _)).continuous
  continuous_invFun := (Homeomorph.prodCongr (Homeomorph.piCongrRight fun p => (e p).toHomeomorph)
    (Homeomorph.refl _)).symm.continuous

section
variable [Finite P]

/-- Product coordinates using the given local models on the selected block. -/
def kpTestBlock : B →* D.cocycle.Extension :=
  (D.kpBlockCover v S).comp (D.kpBlockChange S e).toMulEquiv.toMonoidHom

variable {S} (hd : ∀ p, v p ∉ S)

include hd in
theorem kpTestBlock_finite_ker [Finite A] : ((D.kpTestBlock S e).ker : Set B).Finite :=
  Set.Finite.preimage (f := D.kpBlockChange S e) (D.kpBlockChange S e).injective.injOn
    (D.kpBlockCover_finite_ker hd)

theorem kpTestBlock_range : (D.kpTestBlock S e).range = (D.kpBlockCover v S).range := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨D.kpBlockChange S e z,rfl⟩
  rintro ⟨y,rfl⟩
  obtain ⟨z,rfl⟩ := (D.kpBlockChange S e).surjective y
  exact ⟨z,rfl⟩

variable [Nonempty I] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

include hd in
theorem kpTestBlock_maps (ho : ∀ i ∉ Set.range v ∪ S,
    IsOpen (L i : Set (D.localCocycle i).Extension)) :
    Continuous (D.kpTestBlock S e) ∧ IsOpenMap (D.kpTestBlock S e) := by
  obtain ⟨hc,hm⟩ := D.kpBlockCover_maps hd ho
  exact ⟨hc.comp (D.kpBlockChange S e).continuous,hm.comp (D.kpBlockChange S e).isOpenMap⟩

end

end
section
variable {n : ℕ} {v : Fin n ↪ I} {S : Set I} [Fintype S] (hd : ∀ p, v p ∉ S)
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {J : Fin n → Type} [∀ p, Group (J p)] [∀ p, TopologicalSpace (J p)]
  (e : ∀ p, J p ≃ₜ* (D.localCocycle (v p)).Extension)
  [DecidableEq I]

set_option hygiene false in
local notation "U" => D.liftedLevel
set_option hygiene false in
local notation "Y" => (∀ i : S, (D.localCocycle i.val).Extension)
set_option hygiene false in
local notation "Z" => KPBlockTail U v S
set_option hygiene false in
local notation "ι" => fun p => (RestrictedProduct.mulSingleMonoidHom U (v p)).comp (e p).toMulEquiv.toMonoidHom

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (R : D.cocycle.Extension →* (E →L[ℂ] E)) (hr : ∀ g x, ‖R g x‖ = ‖x‖)

set_option hygiene false in
local notation "π" => (R.comp (D.coverMap.comp (D.restrictIn Sᶜ)))

include hd in
theorem kpTestBlock_single (p : Fin n) (g : J p) :
    R (D.kpTestBlock S e (Pi.mulSingle p g,1,1)) = π (ι p g) := by
  have h : (fun q => e q (Pi.mulSingle p g q)) = Pi.mulSingle p (e p g) := by
    funext q
    by_cases h : q = p
    · subst q; simp
    simp [Pi.mulSingle_eq_of_ne h]
  change R (D.coverMap (kpBlockMap U v S ((fun q => e q (Pi.mulSingle p g q)),1,1))) =
    R (D.coverMap (D.restrictIn Sᶜ (RestrictedProduct.mulSingle U (v p) (e p g))))
  rw [h,kpBlockMap_single U hd,D.restrictIn_single,ite_eq_left (Set.mem_compl (hd p))]

omit [DecidableEq I] in
include hd in
theorem kpTestBlock_tail (z : Z) : R (D.kpTestBlock S e (1,1,z)) = π (kpTailIn U v S z) := by
  have h : (fun q => e q 1) = 1 := funext fun _ => map_one _
  change R (D.coverMap (kpBlockMap U v S ((fun q => e q 1),1,z))) =
    R (D.coverMap (D.restrictIn Sᶜ (kpTailIn U v S z)))
  rw [h,D.restrictIn_kpTailIn hd]
  rfl

variable [CompleteSpace E]
  [Nonempty I]
  [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  [∀ i, SecondCountableTopology (D.localCocycle i).Extension]
  [∀ p, IsTopologicalGroup (J p)] [∀ p, MeasurableSpace (J p)] [∀ p, BorelSpace (J p)]
  [∀ p, SecondCountableTopology (J p)] [∀ p, LocallyCompactSpace (J p)]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] [CompactSpace Z]
  (μ : ∀ p, Measure (J p)) [∀ p, (μ p).IsHaarMeasure]
  (α : Measure Y) [SigmaFinite α] (ν : Measure Z) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {V : Fin n → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ (J i) (V i)} (hρ : ∀ i, IsSmooth (ρ i))
  (hn : ∀ a x, ‖π a x‖ = ‖x‖) (hc : ∀ i x, Continuous fun g => π (ι i g) x)
  (hsep : ∀ i, OccurrencesSeparate π (ι i) (ρ i))
  (hcomm : ∀ i l, i ≠ l → ∀ g h, Commute (π (ι i g)) (π (ι l h)))

include hd hr hsep hcomm in
/-- The factorization in the local models uses the fixed projection outside
exactly the selected places for the action away from the second block. -/
theorem kpTestBlock_action
    (hR : ∀ x, Continuous (fun z => R (D.kpTestBlock S e z) x))
    {χ : A →* ℂˣ} {F : ∀ i, (D.localCocycle i).Extension → ℂ}
    (hF : D.IsGenuineLocalFactors χ F)
    (ht : ∀ i ∉ Set.range v ∪ S, ∀ g ∈ U i, F i g = 1)
    (f : ∀ p, SchwartzBruhat (J p)) (hf : ∀ p g, F (v p) (e p g) = f p g)
    (b : Y → ℂ) (hb : Integrable b α) (he : ∀ y, b y = ∏ i : S, F i.val (y i))
    (X : E →L[ℂ] E) (hX : ∀ x, X x = ∫ y, b y • R (D.kpTestBlock S e (1,y,1)) x ∂α) (x : E) :
    (∫ z, D.restrictedTensor F (D.kpTestBlock S e z) • R (D.kpTestBlock S e z) x
        ∂(Measure.pi μ).prod (α.prod ν)) =
      (localProd μ π ι hn hc hρ Finset.univ.toList
        (fun i => Hecke.integratedAction (μ i) (ρ i) (hρ i) (f i)) ∘L
        (X ∘L (fixedSpace π (kpOutsideLevel U (Set.range v))).starProjection)) x := by
  have hw (z : (∀ p, J p) × Y × Z) : D.restrictedTensor F (D.kpTestBlock S e z) =
      kpBlockWeight f b z := by
    change D.restrictedTensor F (D.kpBlockCover v S ((fun p => e p (z.1 p)),z.2)) = _
    rw [D.restrictedTensor_kpBlockCover hd hF ht,kpBlockWeight,he]
    simp only [hf]
  simp_rw [hw]
  have h := kpBlockWeight.action π hn (kpTailIn U v S) ν μ ι hc hρ hsep hcomm α
    (R.comp (D.kpTestBlock S e)) (fun z => hr _) hR (D.kpTestBlock_single hd e R)
    (D.kpTestBlock_tail hd e R) f b hb X hX x
  have heq : fixedSpace π (kpTailIn U v S).range = fixedSpace π (kpOutsideLevel U (Set.range v)) :=
    D.fixedSpace_kpTailIn hd (R.comp D.coverMap)
  have hproj : ∀ (M N : Submodule ℂ E) [CompleteSpace M] [CompleteSpace N],
      M = N → M.starProjection = N.starProjection := by
    rintro M N _ _ rfl
    rfl
  rw [hproj _ _ heq] at h
  exact h

end
end Langlands.KazhdanPatterson.RestrictedProductCocycleData
