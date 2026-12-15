import Langlands.Covering.KazhdanPatterson.KPTraceTensorConvolution
import Langlands.Covering.KazhdanPatterson.KPArchimedeanTensorSmooth
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy
import Langlands.Covering.CentralCoverLocalFinitenessStatement

/-! # Smooth restricted tensors on the adelic cover -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Global GeneralLinear Covering.CentralCover Covering.GenuineAutomorphic
open Filter _root_.Topology NumberField Set
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction

section Local
variable {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] {b : Y → ℂ}

theorem kpTrace_local_right_level (hl : IsLocallyConstant b) (hk : HasCompactSupport b) :
    ∃ N : Set Y, IsOpen N ∧ (1 : Y) ∈ N ∧ ∀ g, ∀ k ∈ N, b (g * k) = b g := by
  have ho : IsOpen {p : Y × Y | b (p.1 * p.2) = b p.1} :=
    ((hl.comp_continuous continuous_mul).prodMk (hl.comp_continuous continuous_fst))
      {p : ℂ × ℂ | p.1 = p.2}
  have hs : tsupport b ×ˢ ({1} : Set Y) ⊆ {p : Y × Y | b (p.1 * p.2) = b p.1} := by
    rintro ⟨g,k⟩ ⟨-,hk⟩
    change k = 1 at hk
    simp [hk]
  obtain ⟨U,W,_,hw,hu,h1,he⟩ := generalized_tube_lemma hk isCompact_singleton ho hs
  have h (g : Y) (hg : b g ≠ 0) (k : Y) (hk : k ∈ W) : b (g*k) = b g :=
    he (show (g,k) ∈ U ×ˢ W from ⟨hu (subset_tsupport b hg),hk⟩)
  refine ⟨W ∩ Inv.inv ⁻¹' W,hw.inter (hw.preimage continuous_inv),
    ⟨h1 rfl,by simpa using h1 (mem_singleton 1)⟩,fun g k hk => ?_⟩
  by_cases hg : b g = 0
  · by_cases h' : b (g*k) = 0
    · exact h'.trans hg.symm
    simpa using (h _ h' k⁻¹ hk.2).symm
  exact h _ hg _ hk.1

omit [TopologicalSpace Y] [IsTopologicalGroup Y] in
theorem kpTraceLevelUnit.right {A : Type*} [CommGroup A] {j : A →* Y} {χ : A →* ℂˣ}
    {L : Subgroup Y} (hb : kpTraceLevelUnit L j χ b) (g : Y) (k : Y) (hk : k ∈ L) :
    b (g * k) = b g := by
  have h (x : Y) (hx : b x ≠ 0) (y : Y) (hy : y ∈ L) : b (x*y) = b x := by
    obtain ⟨a,l,hl,rfl⟩ := hb.2.2 x hx
    rw [mul_assoc,hb.1,hb.1,hb.2.1 _ (L.mul_mem hl hy),hb.2.1 _ hl]
  by_cases hg : b g = 0
  · by_cases h' : b (g*k) = 0
    · exact h'.trans hg.symm
    simpa using (h _ h' _ (L.inv_mem hk)).symm
  exact h _ hg k hk

end Local

section Left
open _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
variable {F : Type*} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  {π : Y →* AdelicGroupPoints F G} {b : Y → ℂ}

theorem kpTrace_test_of_smooth (hs : IsSmoothFunction π b) (hk : HasCompactSupport b) :
    IsCoverTestFunction π b := by
  obtain ⟨L,hL,hb⟩ := hs.2.2
  let M := L ⊓ ⨅ g : tsupport b, L.comap (MulAut.conj (g : Y)⁻¹).toMonoidHom
  have hm (y : Y) : y ∈ M ↔ y ∈ L ∧ ∀ g : tsupport b, (g : Y)⁻¹ * y * g ∈ L := by
    simp only [M,Subgroup.mem_inf,Subgroup.mem_iInf,Subgroup.mem_comap,
      MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv,mul_assoc]
  obtain ⟨W,hW,hl⟩ := hL.2
  obtain ⟨U,hu,ho,h1⟩ := mem_nhds_iff.mp hW
  let c (p : Y × Y) := p.1⁻¹ * p.2 * p.1
  have hc : Continuous c := (continuous_fst.inv.mul continuous_snd).mul continuous_fst
  have hsub : tsupport b ×ˢ ({1} : Set Y) ⊆ c ⁻¹' U := by
    rintro ⟨x,y⟩ ⟨-,hy⟩
    change y = 1 at hy
    simpa [c,hy] using h1
  obtain ⟨V,O,_,hO,hV,hO1,ht⟩ := generalized_tube_lemma hk isCompact_singleton (ho.preimage hc) hsub
  refine ⟨hs,hk,M,⟨fun y hy => hL.1 y ((hm y).mp hy).1,W ∩ O,
    inter_mem hW (hO.mem_nhds (hO1 rfl)),?_⟩,?_⟩
  · intro y hy hi
    refine (hm y).mpr ⟨hl y hy.1 hi,fun g => hl _ (hu (ht (show ((g : Y),y) ∈ V ×ˢ O from
      ⟨hV g.property,hy.2⟩))) ?_⟩
    simp [hi]
  · have h (x : Y) (hx : b x ≠ 0) (y : Y) (hy : y ∈ M) : b (y*x) = b x := by
      have he := hb _ (((hm y).mp hy).2 ⟨x,subset_tsupport b hx⟩) x
      simpa [← mul_assoc] using he
    intro y hy x
    by_cases hx : b x = 0
    · by_cases h' : b (y*x) = 0
      · exact h'.trans hx.symm
      simpa using (h _ h' _ (M.inv_mem hy)).symm
    exact h _ hx _ hy
end Left
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
variable {A : Type} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
variable {ε : A →* ℂˣ}
  {f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear r (KTheory.placeCompletion K w) → ℂ}
  {u : ∀ w : KTheory.NumberFieldPlace K, (D.localCocycle w).Extension → ℂ}
local notation:max "B" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)

/-- Local constancy at finite places and smooth slices at infinite places. -/
def kpTraceSmoothFactors (u : ∀ i : V, B i → ℂ) : Prop :=
  (∀ v : Global.FinitePlace K, IsLocallyConstant (u (.inl v))) ∧
  ∀ (w : NumberField.InfinitePlace K) (g : B (.inr w)),
    ∃ h ∈ ArchimedeanGL.smoothFunctions K r, ∀ᶠ y in 𝓝 (1 : B (.inr w)),
      ∀ x : InfiniteAdelicGL K r,
        projection (D.localCocycle (.inr w)) y =
          Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) x →
        u (.inr w) (g * y) = h x

include hOpen hπ in
theorem kpTraceTensorFactors.coverTest (hu : kpTraceTensorFactors D ε f u)
    (hs : kpTraceSmoothFactors D u) :
    IsCoverTestFunction (kpCoverProjection D) (D.restrictedTensor u) := by
  let := D.adelic_isTopologicalGroup hOpen
  have hr := hu.restrictedCover D hOpen hπ
  have hg := hu.2.2.2.1
  apply kpTrace_test_of_smooth _ hr.compact
  apply isSmoothFunction_of_generalLinear (kpCoverProjection D) hr.cont
  · rw [generalLinearMatrixProjection_kpCoverProjection]
    exact IsGenuineLocalFactors.isArchimedeanSmooth_restrictedTensor D hOpen hg hπ hs.2
  rw [generalLinearMatrixProjection_kpCoverProjection]
  let P (v : V) := IsOpen (D.liftedLevel v : Set (B v)) ∧
    kpTraceLevelUnit (D.liftedLevel v) (NormalizedTwoCocycle.Extension.inl (D.localCocycle v)) ε⁻¹ (u v)
  have hex (v : V) : ∃ N : Set (B v), IsOpen N ∧ (1 : B v) ∈ N ∧
      (P v → (D.liftedLevel v : Set (B v)) ⊆ N) ∧
      ∀ g, ∀ k ∈ N, (∀ w : NumberField.InfinitePlace K, v = .inr w → k.right = 1) →
        u v (g*k) = u v g := by
    by_cases hp : P v
    · exact ⟨_,hp.1,(D.liftedLevel v).one_mem,fun _ => Subset.rfl,fun g k hk _ => hp.2.right g k hk⟩
    rcases v with v|w
    · obtain ⟨N,ho,h1,hinv⟩ := kpTrace_local_right_level (hs.1 v) (hr.localCompact (.inl v))
      exact ⟨N,ho,h1,fun h => (hp h).elim,fun g k hk _ => hinv g k hk⟩
    · obtain ⟨N,ho,h1,hinv⟩ := exists_isOpen_eq_one_of_right_eq_one D hπ (.inr w)
      refine ⟨N,ho,h1,fun h => (hp h).elim,fun g k hk hi => ?_⟩
      rw [hinv k hk (hi w rfl),mul_one]
  choose N ho h1 hsub hinv using hex
  exact IsGenuineLocalFactors.hasFiniteLevel_restrictedTensor D hOpen hg N ho h1
    ((hOpen.and (hu.levelUnit D)).mono hsub) hinv

end Langlands.KazhdanPatterson
