import Langlands.Covering.KazhdanPatterson.KPLeviCutWord
import Langlands.Covering.KazhdanPatterson.KPCoverHaarRowsProof
import Langlands.Covering.KazhdanPatterson.KPFixedCentreMatchedWord

/-! # Comparison of covered word insertions with the tame selectors -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open scoped Classical ComplexConjugate
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Haar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n r : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
  [LocallyCompactSpace σ.Extension] [SecondCountableTopology σ.Extension]
  [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
  (μ ν : Measure σ.Extension) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
  (J : OpenSubgroup σ.Extension) (hJ : IsCompact (J : Set σ.Extension))
  (ϖ : Fˣ) {Y : Type} [Group Y] (j : σ.Extension → Y)
local notation "Letter" => Fin (r+2) × Bool
local notation "ins" => fun (m : Measure σ.Extension) [m.IsHaarMeasure] =>
  kpTraceInsertWord (X := fun _ : Letter => σ.Extension) (fun _ => m) (fun _ => j)
    (fun z => kpTraceCornerLetter (kpCoverStandardTest σ m J hJ ϖ z.1) z.2)

/-- Haar independence holds before imposing any invariance on the input. -/
theorem kpTraceInsertWord.standard_haar (l : List Letter) (b : Y → ℂ) :
    (ins) μ l b = (ins) ν l b := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change kpTraceInsert μ j _ ((ins) μ l b) = kpTraceInsert ν j _ ((ins) ν l b)
    rw [ih]
    funext y
    let a := kpStandardTuple r ϖ t.1
    let c : ℂ := (kpDiagonalHalfModulus F (a ^ n) : ℂ) / (kpDiagonalHalfModulus F a : ℂ)
    have hc : conj c = c := by simp [c]
    exact kpTraceCornerLetter.integral_haar μ ν J hJ
      (NormalizedTwoCocycle.Extension.sectionMap σ (GeneralLinear.Iwasawa.diagonalUnits (a ^ n)))
      t.2 hc (fun x => (ins) ν l b ((j x)⁻¹ * y))
end Haar

namespace KPTraceCoverData
open private tameDiagonal from Langlands.Covering.KazhdanPatterson.KPTameSeriesPair
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)
local notation "L" => Fin (r+2) × Bool
set_option allowUnsafeReducibility true in
attribute [local irreducible] kpFinitePlaceTwistedCocycle tameSplit

section Place
variable (v : Global.FinitePlace K) (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "D" => C.tameSplit v hv
local notation "X" => (σ).Extension
local notation "Y" => (C.datum.localCocycle (.inl v)).Extension
local notation "J" => kpLiftOpenSubgroup σ D
local notation "hJ" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
local notation "j" => C.traceLocalEquiv v

/-- Ordered insertion on the original local factor using the fixed uniformizer
and Haar measure of the outside Hecke letters. -/
def standardWordInsert (l : List L) (b : Y → ℂ) : Y → ℂ := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := (D).t2Space
  have := (D).locallyCompactSpace
  let : MeasurableSpace X := borel _
  have : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := Measure.haar
  exact kpTraceInsertWord («X» := fun _ : L => X) (fun _ => μ) (fun _ => ⇑j)
    (fun z => kpTraceCornerLetter (kpCoverStandardTest σ μ J hJ (kpFiniteUniformizer v) z.1) z.2) l b

/-- A tame word operator agrees on left invariant factors with successive
application of the chosen letters, for every choice allowed by the selector. -/
theorem IsTameWordOperator.eq_standardWordInsert {T : List L → (Y → ℂ) → Y → ℂ}
    (hT : C.IsTameWordOperator v T) (l : List L) (b : Y → ℂ)
    (hb : ∀ k ∈ C.datum.liftedLevel (.inl v), ∀ x, b (k * x) = b x) :
    T l b = C.standardWordInsert v hv l b := by
  obtain ⟨_, ϖ, hϖ, _, μ, hμ, rfl⟩ := hT
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace X := borel _
  have : BorelSpace X := ⟨rfl⟩
  let e := C.traceLocalHomeomorph v D
  have hinv : ∀ k ∈ J, ∀ y, b (e.symm k * y) = b y :=
    fun k hk => hb ((j) k) ((C.traceLocalEquiv_level v hv k).mpr hk)
  have he := kpTwistedConvolution_word μ J hJ e b hinv (kpCoverStandardTest σ μ J hJ ϖ) l
  refine he.trans ?_
  have heq : kpCoverStandardTest σ μ J hJ ϖ = kpCoverStandardTest σ μ J hJ (kpFiniteUniformizer v) :=
    funext fun i => kpCoverStandardTest_uniformizer (C.tameSplit_normalized v hv) (tameDiagonal C v)
      (kpFiniteUniformizer_isUniformizingElement v) hϖ μ i
  rw [heq]
  exact kpTraceInsertWord.standard_haar σ μ Measure.haar J hJ (kpFiniteUniformizer v) (⇑j) l b
end Place

open private letterMeasure letterTest from Langlands.Covering.KazhdanPatterson.KPLeviCutWord
variable {C} {V : Finset (Global.FinitePlace K)} (hV : C.IsUniformOutside V)
local notation "W" => {v // v ∉ V}
local notation "P" => KTheory.NumberFieldPlace K
local notation "Y" => fun t => (C.datum.localCocycle t).Extension
local notation "X" => fun w : W => (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension
local notation "i" => (⟨fun w : W => Sum.inl w.val, Sum.inl_injective.comp Subtype.val_injective⟩ : W ↪ P)

variable {f : ∀ t : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K t) → ℂ}
  {F : ∀ t, (C.datum.localCocycle t).Extension → ℂ}
  {T : ∀ w : {v // v ∉ V}, List (Fin (r+2) × Bool) →
    ((C.datum.localCocycle (.inl w.val)).Extension → ℂ) → (C.datum.localCocycle (.inl w.val)).Extension → ℂ}

/-- The finite set specifying the factors may include extra places.
The empty local word acts as the identity there. -/
theorem IsUniformOutside.insertWord_eq_of_places (hu : C.HasOutsideUnits V f F)
    (hT : ∀ w : W, C.IsTameWordOperator w.val (T w)) (l : List (W × L))
    (S : Finset W) (hs : ∀ z ∈ l, z.1 ∈ S) {F' : ∀ t, (Y) t → ℂ}
    (hoff : ∀ t ∉ S.map i, F' t = F t)
    (hon : ∀ w ∈ S, F' (i w) = T w (kpWordAt w l) (F (i w))) :
    hV.insertWord l F = F' := by
  let : ∀ w : W, TopologicalSpace ((X) w) := fun w => (C.tameSplit w.val (hV w).1).topology
  let : ∀ w : W, MeasurableSpace ((X) w) := fun w => borel _
  let m (w : W) : Measure ((X) w) := letterMeasure hV (w,0,false)
  let a (w : W) : (X) w → (Y) (i w) := C.traceLocalEquiv w.val
  let b (w : W) (z : L) : (X) w → ℂ := fun x => letterTest hV (w,z) x
  funext t
  by_cases ht : t ∈ S.map i
  · obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp ht
    rw [hon w hw, kpWordAt_eq_placeWord]
    refine Eq.trans ?_ (IsTameWordOperator.eq_standardWordInsert C w.val (hV w).1 (hT w)
      _ _ (hu.cover C w)).symm
    exact kpTraceInsertWordAt.place («X» := X) (G := Y) m i (i).injective a b l F w
  rw [hoff t ht]
  exact kpTraceInsertWordAt.away («X» := fun z : W × L => (X) z.1) (G := Y)
    (fun z => m z.1) (fun z => (i) z.1) (fun z => a z.1) (fun z => b z.1 z.2)
    l F t (fun z hz he => ht (Finset.mem_map.mpr ⟨z.1,hs z hz,he.symm⟩))

/-- The ordered insertion used for the central cut gives exactly the same
family of local factors as the outside selectors. -/
theorem IsUniformOutside.insertWord_eq_coverWordInsert (hu : C.HasOutsideUnits V f F)
    (hT : ∀ w : W, C.IsTameWordOperator w.val (T w)) (l : List (W × L)) :
    hV.insertWord l F = C.coverWordInsert T l F := by
  let S := (l.map Prod.fst).toFinset
  refine hV.insertWord_eq_of_places hu hT l S ?_ ?_ ?_
  · exact fun z hz => List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)
  · exact fun t ht => kpReplaceFactors.away i S F _ ht
  · exact fun w hw => kpReplaceFactors.at_place i S F _ hw

end KPTraceCoverData
end Langlands.KazhdanPatterson
