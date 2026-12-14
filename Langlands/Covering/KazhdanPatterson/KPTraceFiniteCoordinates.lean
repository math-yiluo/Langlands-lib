import Langlands.Covering.KazhdanPatterson.KPTameWordTrace
import Langlands.Covering.KazhdanPatterson.KPLocalIntegralSplittingProof
import Langlands.Covering.KazhdanPatterson.KPOutsideLevelCompressionStatement
import Langlands.Covering.KazhdanPatterson.KPComplexSplittingFactors

/-! # Finite coordinates and the outside level on the KP trace cover -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Restricted

variable {I : Type} [DecidableEq I] {G : I → Type} [∀ i, Group (G i)] (U : ∀ i, Subgroup (G i))
  {S : Set I}

/-- A single coordinate outside the selected set contributes its local level. -/
theorem kpOutsideLevel_single {i : I} (hi : i ∉ S) {g : G i} (hg : g ∈ U i) :
    RestrictedProduct.mulSingle U i g ∈ kpOutsideLevel U S := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j
      rwa [RestrictedProduct.mulSingle_eq_same]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h]
      exact (U j).one_mem
  · exact fun j hj => RestrictedProduct.mulSingle_eq_of_ne _ _ (fun h => hi (h ▸ hj))

/-- A selected coordinate commutes with the entire outside level. -/
theorem kpOutsideLevel_commute_single {x : Πʳ i, [G i, U i]} (hx : x ∈ kpOutsideLevel U S)
    {i : I} (hi : i ∈ S) (g : G i) : Commute x (RestrictedProduct.mulSingle U i g) := by
  apply RestrictedProduct.ext
  intro j
  change x j * RestrictedProduct.mulSingle U i g j = RestrictedProduct.mulSingle U i g j * x j
  by_cases h : j = i
  · subst j
    rw [hx.2 i hi, one_mul, mul_one]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h, one_mul, mul_one]

end Restricted

private theorem normalized_map_range {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {m n : ℕ} (hn : (n : F) ≠ 0)
    {σ τ : CentralTwoCocycle (GeneralLinear m F) (rootsOfUnity n F)}
    (he : ∀ a b, σ (a,b) = τ (a,b)) (e : σ.Extension ≃* τ.Extension)
    (hl : ∀ x, (e x).left = x.left) (hr : ∀ x, (e x).right = x.right)
    {D : LocalSplitData (projection σ)} {D' : LocalSplitData (projection τ)}
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hD' : IsKPNormalizedIntegralSplitData τ D' hn) :
    D.lift.range.map e.toMonoidHom = D'.lift.range := by
  have h : σ = τ := by
    have heq : σ.toFun = τ.toFun := funext fun p => he p.1 p.2
    cases σ
    cases τ
    cases heq
    rfl
  subst τ
  have hid : e.toMonoidHom = MonoidHom.id _ := MonoidHom.ext fun x =>
    NormalizedTwoCocycle.Extension.ext (hl x) (hr x)
  rw [hid, Subgroup.map_id, eq_of_isKPNormalizedIntegralSplitData σ hn hD hD']

private theorem map_coord {G H L : Type} [Group G] [Group H] [Group L]
    (e : G ≃* H) (f : L ≃* H) (U : Subgroup G) (V : Subgroup H) (W : Subgroup L)
    (he : ∀ y, e.symm y ∈ U ↔ y ∈ V) (hf : W.map f.toMonoidHom = V) (x : L) :
    (f.trans e.symm) x ∈ U ↔ x ∈ W := by
  rw [MulEquiv.trans_apply, he, ← hf]
  exact Subgroup.mem_map_iff_mem f.injective

private theorem factor_coord {G H L P : Type} [Group G] [Group H] [Group L] [Group P]
    (e : G ≃* H) (f : L ≃* H) (ι : G →* P) (j : H →* P) (he : ∀ y, j y = ι (e.symm y))
    (x : L) : ι ((f.trans e.symm) x) = j (f x) := (he _).symm

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "E" => C.datum.RestrictedLocalCovers
local notation "L" => C.datum.liftedLevel
local notation "Φ" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "ψ" => kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ

/-- Twisted coordinates for a finite factor of the restricted product. -/
def traceLocalEquiv : (σ).Extension ≃* (C.datum.localCocycle (.inl v)).Extension :=
  (ψ).trans (Φ).symm

private theorem twisted_left (x : (σ).Extension) : (ψ x).left = x.left := mul_one x.left

private theorem coord_right {G A : Type} [Group G] [CommGroup A]
    {u u' : CentralTwoCocycle G A} (m : NormalizedTwoCocycle.MapData u u'
      (MulEquiv.refl A).toMonoidHom (MulEquiv.refl G).toMonoidHom) (x : u.Extension) :
    (NormalizedTwoCocycle.MapData.equivOfEquivs (MulEquiv.refl _) (MulEquiv.refl _) m x).right =
      x.right := rfl

private theorem twisted_right (x : (σ).Extension) : (ψ x).right = x.right := by
  unfold kpFinitePlaceTwistedCoverEquiv
  apply coord_right

private theorem twisted_level (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) :
    (C.tameSplit v hv).lift.range.map (ψ).toMonoidHom =
      (WeilHilbertSymbol.kpFinitePlaceIntegralSplitData hζ v c C.hc C.ρ C.hJ C.s C.hs hv).lift.range :=
  normalized_map_range (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlaceTwistedCocycle_apply hζ v c C.hc C.ρ) ψ
    (C.twisted_left v) (C.twisted_right v) (C.tameSplit_normalized v hv)
    (WeilHilbertSymbol.isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData
      hζ v c C.hc C.ρ C.hJ C.s C.hs hv)

theorem traceLocalEquiv_level (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (x : (σ).Extension) :
    C.traceLocalEquiv v x ∈ L (.inl v) ↔ x ∈ (C.tameSplit v hv).lift.range := by
  unfold traceLocalEquiv
  exact map_coord Φ ψ _ _ _
    (WeilHilbertSymbol.kpFinitePlaceCoverEquiv_symm_mem_integralLevel_iff
      hζ v c C.hc C.ρ C.hJ C.s C.hs hv) (C.twisted_level v hv) x

/-- The selected finite action before descent to the adelic cover. -/
def traceFiniteInclusion : (σ).Extension →* E :=
  (RestrictedProduct.mulSingleMonoidHom L (.inl v)).comp (C.traceLocalEquiv v).toMonoidHom

/-- Discard infinite coordinates and descend to the adelic cover. -/
def traceFiniteMap : E →* C.datum.cocycle.Extension :=
  C.datum.coverMap.comp (C.datum.restrictIn (kpArchimedeanPlaces K)ᶜ)

theorem traceFiniteMap_mem (x : E) : C.traceFiniteMap x ∈ kpFiniteAdelicCover C.datum :=
  coverMap_restrictIn_compl_mem_kpFiniteAdelicCover C.datum x

theorem traceFiniteMap_inclusion (x : (σ).Extension) :
    C.traceFiniteMap (C.traceFiniteInclusion v x) =
      kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs x := by
  let y := RestrictedProduct.mulSingle L (.inl v) (C.traceLocalEquiv v x)
  have he : C.datum.restrictIn (kpArchimedeanPlaces K)ᶜ y = y := by
    apply RestrictedProduct.ext
    rintro (w|w)
    · exact C.datum.restrictIn_apply_of_mem y (by simp [kpArchimedeanPlaces])
    · rw [C.datum.restrictIn_apply_of_notMem y
        (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces w))]
      exact (RestrictedProduct.mulSingle_eq_of_ne L (C.traceLocalEquiv v x)
        (show (Sum.inr w : KTheory.NumberFieldPlace K) ≠ .inl v by simp)).symm
  refine (congrArg C.datum.coverMap he).trans ?_
  exact factor_coord Φ ψ (C.datum.localEmbedding (.inl v))
    (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs)
    (kpFinitePlaceAdelicEmbedding_apply hζ c C.hc C.ρ C.hJ C.s C.hs v) x

theorem traceFiniteInclusion_commute {w : HeightOneSpectrum (𝓞 K)} (h : v ≠ w)
    (x : (σ).Extension) (y : (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ).Extension) :
    Commute (C.traceFiniteInclusion v x) (C.traceFiniteInclusion w y) := by
  have h' : (Sum.inl v : KTheory.NumberFieldPlace K) ≠ .inl w := fun he => h (Sum.inl.inj he)
  exact RestrictedProduct.ext _ _ fun i => congrFun
    (Pi.mulSingle_commute (f := fun z => (C.datum.localCocycle z).Extension) h'
      (C.traceLocalEquiv v x) (C.traceLocalEquiv w y)).eq i

end KPTraceCoverData
end Langlands.KazhdanPatterson
