import Langlands.Covering.KazhdanPatterson.KPProductAssociativityStatement
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionNonzeroMaps
import Langlands.Covering.KazhdanPatterson.KPRefinedPowerCentral
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionWeakSupport
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Langlands.Covering.KazhdanPatterson.KPSteinbergExponentUniqueness
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter
import Langlands.Representation.Clifford.Twist
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Representation.Parabolic.FlattenedTensorOccurrences
import Langlands.Representation.Derivative.ShortExactFunctorLaws
import Langlands.Representation.Filtration.ExactSmoothTransport
import Langlands.Representation.Classification.SupercuspidalSupport

/-! # Associativity of products of genuine representations

Proof of `KPProductAssociativityStatement` (Kaplan–Lapid–Zou, Proposition 5.2(4), relation (5.3)).
On the covered Levi `M` of `C`, the modules `KPRefinedInductionNonzeroMaps` and
`KPRefinedInductionEndCount` give a nonzero intertwiner, in the needed direction, between the
metaplectic tensor product `τC` and the relative normalized induction of `τB` to `M`, or an
equivalence. Induction in stages through the standard covered Levis and exactness of normalized
induction then carry it to the normalized inductions to the whole cover.
-/
noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear.Iwasawa (diagonalUnits)

universe u

attribute [local instance] trivialCoefficientAction

section Unpull

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (e : H ≃ₜ* G)

/-- A morphism between the pullbacks of two smooth representations along a continuous group
isomorphism, read as a morphism between the representations themselves. -/
def unpullbackHom {A B : SmoothRep.{0, u, u} ℂ G}
    (Φ : SmoothRep.pullback e A ⟶ SmoothRep.pullback e B) : A ⟶ B :=
  (SmoothRep.pullbackSymmIso e A).inv ≫ (SmoothRep.pullbackFunctor e.symm).map Φ ≫
    (SmoothRep.pullbackSymmIso e B).hom

theorem unpullbackHom_apply {A B : SmoothRep.{0, u, u} ℂ G}
    (Φ : SmoothRep.pullback e A ⟶ SmoothRep.pullback e B) (v : A) :
    SmoothRep.hom (unpullbackHom e Φ) v = SmoothRep.hom Φ v :=
  rfl

end Unpull

section Stages

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (B : BlockShape r) (S : BlockRefinement B)

set_option quotPrecheck false

local notation "I₀" => BlockShape.leviRootSubsetEquiv r (B.flatten S)
local notation "J₀" => BlockShape.leviRootSubsetEquiv r B

set_option maxHeartbeats 1600000 in
/-- **Induction in stages through the relative induction.** A morphism `f` from a genuine
representation `τ` of the covered Levi of `B` to the relative normalized induction of a genuine
representation `τ'` of the covered Levi of `B.flatten S` induces a morphism from the normalized
induction of `τ` to that of `τ'`, which is injective if `f` is and surjective if `f` is. -/
theorem exists_refinedInductionStages_map
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (τ' : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (B.flatten S))
    (f : letI := D.topology
      τ.obj ⟶ (refinedCoveredInductionFunctor.{u, u} B S σ D hn).obj τ'.obj) :
    letI := D.topology
    ∃ g : ((kpNormalizedInduction σ D hn ε B).obj τ).obj ⟶
        ((kpNormalizedInduction σ D hn ε (B.flatten S)).obj τ').obj,
      (Function.Injective (SmoothRep.hom f) → Function.Injective (SmoothRep.hom g)) ∧
      (Function.Surjective (SmoothRep.hom f) → Function.Surjective (SmoothRep.hom g)) := by
  let : TopologicalSpace σ.Extension := D.topology
  have hI₀ : I₀ ⊆ J₀ := leviRootSubsetEquiv_flatten_subset B S
  have hJ₀ : J₀ ⊆ Finset.univ := Finset.subset_univ J₀
  obtain ⟨st⟩ := (kpLeviParabolicStages F r n σ D hn).2 I₀ J₀ Finset.univ hI₀ hJ₀
  let IndJ := kpLeviInduction.{u, u} σ D hn hJ₀
  let X' := SmoothRep.pullback
    (kpShapeLeviEquiv σ D I₀ (kpRootShape_leviRootSubsetEquiv r (B.flatten S))) τ'.obj
  let eB := kpNormalizedInductionShapeIso σ D hn ε J₀ (kpRootShape_leviRootSubsetEquiv r B) τ
  let eC := kpNormalizedInductionShapeIso σ D hn ε I₀
    (kpRootShape_leviRootSubsetEquiv r (B.flatten S)) τ'
  let eR := refinedCoveredInductionKPLeviIso σ D hn B S hI₀
    (kpRootShape_leviRootSubsetEquiv r (B.flatten S)) (kpRootShape_leviRootSubsetEquiv r B) τ'.obj
  let f' : SmoothRep.pullback (kpShapeLeviEquiv σ D J₀ (kpRootShape_leviRootSubsetEquiv r B))
      τ.obj ⟶ (kpLeviInduction.{u, u} σ D hn hI₀).obj X' :=
    (SmoothRep.pullbackFunctor
      (kpShapeLeviEquiv σ D J₀ (kpRootShape_leviRootSubsetEquiv r B))).map f ≫ eR.hom
  let s : IndJ.obj ((kpLeviInduction.{u, u} σ D hn hI₀).obj X') ⟶
      (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I₀)).obj X' := (st.app X').hom
  let Φ := eB.hom ≫ IndJ.map f' ≫ s ≫ eC.inv
  have hInd := kpLeviInduction_mapsShortExactIntertwiners σ D hn hJ₀
    ((kpLeviParabolicGeometry F r n σ D hn).2.2.1 J₀ Finset.univ hJ₀)
  refine ⟨unpullbackHom (kpWholeLeviEquiv σ D) Φ, fun hf => ?_, fun hf => ?_⟩
  · change Function.Injective (SmoothRep.hom Φ)
    have hf' : Function.Injective (SmoothRep.hom f') := by
      change Function.Injective (SmoothRep.hom eR.hom ∘ SmoothRep.hom f)
      exact (SmoothRep.hom_hom_injective eR).comp hf
    change Function.Injective (SmoothRep.hom eC.inv ∘ SmoothRep.hom s ∘
      SmoothRep.hom (IndJ.map f') ∘ SmoothRep.hom eB.hom)
    exact (SmoothRep.hom_hom_injective eC.symm).comp ((SmoothRep.hom_hom_injective (st.app X')).comp
      ((ExactSmoothTransport.map_injective IndJ hInd f' hf').comp
        (SmoothRep.hom_hom_injective eB)))
  · change Function.Surjective (SmoothRep.hom Φ)
    have hf' : Function.Surjective (SmoothRep.hom f') := by
      change Function.Surjective (SmoothRep.hom eR.hom ∘ SmoothRep.hom f)
      exact (SmoothRep.hom_hom_surjective eR).comp hf
    change Function.Surjective (SmoothRep.hom eC.inv ∘ SmoothRep.hom s ∘
      SmoothRep.hom (IndJ.map f') ∘ SmoothRep.hom eB.hom)
    exact (SmoothRep.hom_hom_surjective eC.symm).comp ((SmoothRep.hom_hom_surjective (st.app X')).comp
      ((Derivative.LevelCalculus.map_surjective_of_exact hInd f' hf').comp
        (SmoothRep.hom_hom_surjective eB)))

set_option maxHeartbeats 1600000 in
/-- **Induction in stages through the relative induction, reverse direction.** A morphism `f`
from the relative normalized induction of a genuine representation `τ'` of the covered Levi of
`B.flatten S` to a genuine representation `τ` of the covered Levi of `B` induces a morphism from
the normalized induction of `τ'` to that of `τ`, which is injective if `f` is and surjective if
`f` is. -/
theorem exists_refinedInductionStages_map_symm
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (τ' : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (B.flatten S))
    (f : letI := D.topology
      (refinedCoveredInductionFunctor.{u, u} B S σ D hn).obj τ'.obj ⟶ τ.obj) :
    letI := D.topology
    ∃ g : ((kpNormalizedInduction σ D hn ε (B.flatten S)).obj τ').obj ⟶
        ((kpNormalizedInduction σ D hn ε B).obj τ).obj,
      (Function.Injective (SmoothRep.hom f) → Function.Injective (SmoothRep.hom g)) ∧
      (Function.Surjective (SmoothRep.hom f) → Function.Surjective (SmoothRep.hom g)) := by
  let : TopologicalSpace σ.Extension := D.topology
  have hI₀ : I₀ ⊆ J₀ := leviRootSubsetEquiv_flatten_subset B S
  have hJ₀ : J₀ ⊆ Finset.univ := Finset.subset_univ J₀
  obtain ⟨st⟩ := (kpLeviParabolicStages F r n σ D hn).2 I₀ J₀ Finset.univ hI₀ hJ₀
  let IndJ := kpLeviInduction.{u, u} σ D hn hJ₀
  let X' := SmoothRep.pullback
    (kpShapeLeviEquiv σ D I₀ (kpRootShape_leviRootSubsetEquiv r (B.flatten S))) τ'.obj
  let eB := kpNormalizedInductionShapeIso σ D hn ε J₀ (kpRootShape_leviRootSubsetEquiv r B) τ
  let eC := kpNormalizedInductionShapeIso σ D hn ε I₀
    (kpRootShape_leviRootSubsetEquiv r (B.flatten S)) τ'
  let eR := refinedCoveredInductionKPLeviIso σ D hn B S hI₀
    (kpRootShape_leviRootSubsetEquiv r (B.flatten S)) (kpRootShape_leviRootSubsetEquiv r B) τ'.obj
  let f' : (kpLeviInduction.{u, u} σ D hn hI₀).obj X' ⟶
      SmoothRep.pullback (kpShapeLeviEquiv σ D J₀ (kpRootShape_leviRootSubsetEquiv r B)) τ.obj :=
    eR.inv ≫ (SmoothRep.pullbackFunctor
      (kpShapeLeviEquiv σ D J₀ (kpRootShape_leviRootSubsetEquiv r B))).map f
  let s : (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I₀)).obj X' ⟶
      IndJ.obj ((kpLeviInduction.{u, u} σ D hn hI₀).obj X') := (st.app X').inv
  let Φ := eC.hom ≫ s ≫ IndJ.map f' ≫ eB.inv
  have hInd := kpLeviInduction_mapsShortExactIntertwiners σ D hn hJ₀
    ((kpLeviParabolicGeometry F r n σ D hn).2.2.1 J₀ Finset.univ hJ₀)
  refine ⟨unpullbackHom (kpWholeLeviEquiv σ D) Φ, fun hf => ?_, fun hf => ?_⟩
  · change Function.Injective (SmoothRep.hom Φ)
    have hf' : Function.Injective (SmoothRep.hom f') := by
      change Function.Injective (SmoothRep.hom f ∘ SmoothRep.hom eR.inv)
      exact hf.comp (SmoothRep.hom_hom_injective eR.symm)
    change Function.Injective (SmoothRep.hom eB.inv ∘ SmoothRep.hom (IndJ.map f') ∘
      SmoothRep.hom s ∘ SmoothRep.hom eC.hom)
    exact (SmoothRep.hom_hom_injective eB.symm).comp
      ((ExactSmoothTransport.map_injective IndJ hInd f' hf').comp
        ((SmoothRep.hom_hom_injective (st.app X').symm).comp (SmoothRep.hom_hom_injective eC)))
  · change Function.Surjective (SmoothRep.hom Φ)
    have hf' : Function.Surjective (SmoothRep.hom f') := by
      change Function.Surjective (SmoothRep.hom f ∘ SmoothRep.hom eR.inv)
      exact hf.comp (SmoothRep.hom_hom_surjective eR.symm)
    change Function.Surjective (SmoothRep.hom eB.inv ∘ SmoothRep.hom (IndJ.map f') ∘
      SmoothRep.hom s ∘ SmoothRep.hom eC.hom)
    exact (SmoothRep.hom_hom_surjective eB.symm).comp
      ((Derivative.LevelCalculus.map_surjective_of_exact hInd f' hf').comp
        ((SmoothRep.hom_hom_surjective (st.app X').symm).comp (SmoothRep.hom_hom_surjective eC)))

end Stages

set_option maxHeartbeats 1600000 in
/-- **Associativity of products of genuine representations** (Kaplan–Lapid–Zou, Proposition
5.2(4), relation (5.3)). Let `τC` be the metaplectic tensor product of irreducible genuine
representations `X i` on the covered Levi of `C`, and `τB` that of the flattened family `φ` on
the covered Levi of `C.flatten S`, for the same central character. If every `X i` is a
subrepresentation (a quotient, isomorphic to) the normalized induction of the metaplectic tensor
product `τS i` of the row `φ i`, then the normalized induction of `τC` is a subrepresentation
(a quotient, isomorphic to) the normalized induction of `τB`. -/
theorem kpProductAssociativity : KPProductAssociativityStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r C hC S hS φ hφ X hX mS ωS τS hτS mC hB
    mB ω τC τB hτC hτB IS IC IB
  let : TopologicalSpace (G r).Extension := (D r).topology
  have hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹ := hilbertParameter_skew hζ hH
  have hrad := hilbertParameter_radical hζ hA hH
  have hskew' (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    simp only [MonoidHom.inv_apply]
    rw [hskew a b, inv_inv, inv_mul_cancel]
  have hg (s : ℕ) : steinbergKPCocycle (hc s) (ψ s) n hn hA H c = G s :=
    steinbergKPCocycle_eq_twist_zero (hc s) (ψ s) hn hA H c
  have hdiag (s : ℕ) (t v : Fin s → Fˣ) :
      (G s) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v := by
    rw [← hg s]
    exact steinbergKPCocycle_diagonal (hc s) (ψ s) n hn hA H c
      (fun i x y => hψ s (TypeARoot.simple i) x y) hskew' t v
  have hr : 0 < r := by
    rw [← C.sum_eq]
    exact Finset.sum_pos (fun i _ => C.positive i) ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  -- comparison data with cochain one
  let m := kpSteinbergBlockMapData hn hA H c hc ψ hψ hskew hr C
  let m₀ := kpSteinbergBlockMapData hn hA H c hc ψ hψ hskew hr (C.flatten S)
  let mᵢ := fun i => kpSteinbergBlockMapData hn hA H c hc ψ hψ hskew (C.positive i) (S i)
  have hm : ∀ g, m.cochain g = 1 := fun _ => rfl
  have hm₀ : ∀ g, m₀.cochain g = 1 := fun _ => rfl
  have hmᵢ : ∀ i g, (mᵢ i).cochain g = 1 := fun _ _ => rfl
  -- the flattened family and its rows
  let α : ∀ k : Fin (C.flatten S).length, KPFamilyRep K H c ε D ((C.flatten S).size k) :=
    fun k => φ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  have hα : ∀ k, letI := (D ((C.flatten S).size k)).topology; (α k).obj.IsIrreducible :=
    fun k => hφ _ _
  have hnest : ∀ i, nestedRankRep C S K H c ε D α i = φ i := by
    intro i
    funext j
    apply eq_of_heq
    refine (nestedRankRep_heq C S K H c ε D α i j).trans ?_
    have key : ∀ p : (i : Fin C.length) × Fin (S i).length,
        HEq (φ (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).1
          (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).2) (φ p.1 p.2) := by
      intro p
      rw [Equiv.symm_apply_apply]
    exact key ⟨i, j⟩
  -- the metaplectic data for the comparison data with cochain one
  have hτS' : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n (G (C.size i)) hn (D (C.size i)) ε
      (fun l => K ((S i).size l)) H c (mᵢ i) hA (fun l => D ((S i).size l)) (hS i)
      (nestedRankRep C S K H c ε D α i) (ωS i) (τS i) := by
    intro i
    rw [hnest i]
    exact (isGenuineMetaplecticTensorProduct_iff_of_comparison (S i) n (G (C.size i)) hn
      (D (C.size i)) ε _ H c (mS i) (mᵢ i) hA _ (hS i) (φ i) (ωS i) (τS i)).mp (hτS i)
  have hτB' := (isGenuineMetaplecticTensorProduct_iff_of_comparison (C.flatten S) n (G r) hn
    (D r) ε _ H c mB m₀ hA _ hB α ω τB).mp hτB
  have hτC' := (isGenuineMetaplecticTensorProduct_iff_of_comparison C n (G r) hn
    (D r) ε _ H c mC m hA _ hC X ω τC).mp hτC
  have hτCirr : τC.obj.representation.IsIrreducible := hτC'.1
  -- central characters
  have hISω : ∀ i (z : Subgroup.center (G (C.size i)).Extension) (v : (IS i).obj),
      letI := (D (C.size i)).topology
      (IS i).obj.representation z v = (ωS i z : ℂ) • v := fun i =>
    kpNormalizedInduction_hasCentralCharacter (G (C.size i)) (D (C.size i)) hn ε (S i) (ωS i)
      (τS i) (hτS i).2.1
  have hcompat (hXω : ∀ i (z : Subgroup.center (G (C.size i)).Extension) (v : (X i).obj),
      letI := (D (C.size i)).topology
      (X i).obj.representation z v = (ωS i z : ℂ) • v) :
      RefinedPowerCentralCompatible C S K H c m hC ε D τS ω :=
    refinedPowerCentralCompatible_of_isGenuineMetaplecticTensorProduct C S K H c m hC hn ε D τS
      ωS (fun i => (hτS i).2.1) X hXω ω τC hτC'
  have hXω_of_inj (ι : ∀ i, letI := (D (C.size i)).topology
      (X i).obj.representation.IntertwiningMap (IS i).obj.representation)
      (hι : ∀ i, Function.Injective (ι i)) :
      ∀ i (z : Subgroup.center (G (C.size i)).Extension) (v : (X i).obj),
        letI := (D (C.size i)).topology
        (X i).obj.representation z v = (ωS i z : ℂ) • v := by
    intro i z v
    apply hι i
    rw [map_smul]
    exact (Representation.IntertwiningMap.isIntertwining _ _ (ι i) z v).trans (hISω i z _)
  have hXω_of_surj (p : ∀ i, letI := (D (C.size i)).topology
      (IS i).obj.representation.IntertwiningMap (X i).obj.representation)
      (hp : ∀ i, Function.Surjective (p i)) :
      ∀ i (z : Subgroup.center (G (C.size i)).Extension) (v : (X i).obj),
        letI := (D (C.size i)).topology
        (X i).obj.representation z v = (ωS i z : ℂ) • v := by
    intro i z v
    obtain ⟨w, rfl⟩ := hp i v
    rw [← Representation.IntertwiningMap.isIntertwining _ _ (p i) z w, hISω i z w, map_smul]
  refine ⟨fun hsub => ?_, fun hquot => ?_, fun hiso => ?_⟩
  · -- subrepresentations
    choose ι hι using hsub
    let ι' : ∀ i, letI := (D (C.size i)).topology
        (X i).obj.representation.IntertwiningMap (IS i).obj.representation := fun i =>
      letI := (D (C.size i)).topology; SmoothRep.hom (ι i)
    obtain ⟨f, hf⟩ := exists_intertwiningMap_refinedInduction_ne_zero_of_injective C S K H c hn D
      ε m hC mᵢ m₀ hS hB hm hmᵢ hm₀ τS α hr hdiag hskew hrad ωS hτS' hα ω τB hτB'
      (hcompat (hXω_of_inj ι' hι)) X hX τC hτC' ι' hι
    have hfi := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
    obtain ⟨g, hg, -⟩ := exists_refinedInductionStages_map (G r) (D r) hn ε C S τC τB
      (SmoothRep.ofHom f)
    exact ⟨g, hg hfi⟩
  · -- quotients
    choose p hp using hquot
    let p' : ∀ i, letI := (D (C.size i)).topology
        (IS i).obj.representation.IntertwiningMap (X i).obj.representation := fun i =>
      letI := (D (C.size i)).topology; SmoothRep.hom (p i)
    obtain ⟨f, hf⟩ := exists_intertwiningMap_refinedInduction_ne_zero_of_surjective C S K H c hn D
      ε m hC mᵢ m₀ hS hB hm hmᵢ hm₀ τS α hr hdiag hskew hrad ωS hτS' hα ω τB hτB'
      (hcompat (hXω_of_surj p' hp)) X τC hτC' p' hp
    have hfs := (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf
    obtain ⟨g, -, hg⟩ := exists_refinedInductionStages_map_symm (G r) (D r) hn ε C S τC τB
      (SmoothRep.ofHom f)
    exact ⟨g, hg hfs⟩
  · -- isomorphisms
    let e : ∀ i, letI := (D (C.size i)).topology; (X i).obj ≅ (IS i).obj := fun i =>
      letI := (D (C.size i)).topology; (ObjectProperty.ι _).mapIso (hiso i).some
    let ι : ∀ i, letI := (D (C.size i)).topology
        (X i).obj.representation.IntertwiningMap (IS i).obj.representation := fun i =>
      letI := (D (C.size i)).topology; SmoothRep.hom (e i).hom
    have hι : ∀ i, Function.Injective (ι i) := fun i =>
      letI := (D (C.size i)).topology; SmoothRep.hom_hom_injective (e i)
    let p : ∀ i, letI := (D (C.size i)).topology
        (IS i).obj.representation.IntertwiningMap (X i).obj.representation := fun i =>
      letI := (D (C.size i)).topology; SmoothRep.hom (e i).symm.hom
    have hp : ∀ i, Function.Surjective (p i) := fun i =>
      letI := (D (C.size i)).topology; SmoothRep.hom_hom_surjective (e i).symm
    have hIS : ∀ i, letI := (D (C.size i)).topology; (IS i).obj.representation.IsIrreducible :=
      fun i => letI := (D (C.size i)).topology
        Clifford.isIrreducible_of_equiv (SmoothRep.equivOfIso (e i)) (hX i)
    have hc := hcompat (hXω_of_inj ι hι)
    obtain ⟨f, hf⟩ := exists_intertwiningMap_refinedInduction_ne_zero_of_injective C S K H c hn D
      ε m hC mᵢ m₀ hS hB hm hmᵢ hm₀ τS α hr hdiag hskew hrad ωS hτS' hα ω τB hτB' hc X hX τC
      hτC' ι hι
    obtain ⟨g, hg⟩ := exists_intertwiningMap_refinedInduction_ne_zero_of_surjective C S K H c hn D
      ε m hC mᵢ m₀ hS hB hm hmᵢ hm₀ τS α hr hdiag hskew hrad ωS hτS' hα ω τB hτB' hc X τC hτC'
      p hp
    let E := refinedInductionEquivOfNeZero C S K H c hn D ε m hC mᵢ m₀ hS hB hm hmᵢ hm₀ τS α hr
      hdiag hskew hrad ωS hτS' hα ω τB hτB' hc hIS hISω τC hτCirr f hf g hg
    let eE := SmoothRep.mkIso E
    obtain ⟨g', hi, hs⟩ := exists_refinedInductionStages_map (G r) (D r) hn ε C S τC τB eE.hom
    have hbij : Function.Bijective (SmoothRep.hom g') :=
      ⟨hi (SmoothRep.hom_hom_injective eE), hs (SmoothRep.hom_hom_surjective eE)⟩
    exact ⟨ObjectProperty.isoMk _
      (SmoothRep.mkIso (Representation.IntertwiningMap.ofBijective (SmoothRep.hom g') hbij))⟩

end Langlands.KazhdanPatterson
