import Langlands.Covering.KazhdanPatterson.KPTraceDegreeOneMatchedPowers
import Langlands.Covering.KazhdanPatterson.KPTraceLinearUnitary
import Langlands.Covering.KazhdanPatterson.KPSplitCentreAutomorphicQuotient

/-! # Unitary transport from the canonical automorphic quotient in degree one -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints
open scoped _root_.CategoryTheory.MonObj NNReal Classical
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open Langlands.QuotientIntegration Langlands.NormalizedL2Pullback _root_.Topology
namespace KPTraceCoverData
attribute [local instance] trivialCoefficientAction
set_option synthInstance.maxHeartbeats 150000
variable {hζ : (primitiveRoots 1 K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "B" => (D).cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "A" => AdelicGL K (r+1)
local notation "j" => adelicHomeomorph K (r+1)
local notation "Γ" => canonicalRationalSubgroup K GLG
local notation "Δ" => kpAutomorphicSubgroup D C.rationalLift
local notation "Q" => KPAutomorphicQuotient D C.rationalLift
local notation "R" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace ((D).localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup ((D).localCocycle i).Extension := C.group i
private local instance : TopologicalSpace B := (D).adelicTopology
private local instance : IsTopologicalGroup B := (D).adelic_isTopologicalGroup C.levels

theorem degreeOne_adelic_bijective : Function.Bijective P := by
  refine ⟨?_,kpNumberFieldAdelicProjection_surjective D⟩
  intro x y h
  exact NormalizedTwoCocycle.Extension.ext
    ((rootsOfUnity_one_eq_one x.left).trans (rootsOfUnity_one_eq_one y.left).symm)
    ((kpNumberFieldAdelicLinearHomeomorph (K := K) 1 (r+1)).injective h)

/-- The degree-one projection in adelic group scheme coordinates. -/
def degreeOneAdelicEquiv : B ≃ₜ* AdelicGroupPoints K GLG :=
  let h := kpNumberFieldAdelicProjection_isLocalHomeomorph D C.levels C.proj
  let e : B ≃ₜ* A := { MulEquiv.ofBijective P C.degreeOne_adelic_bijective with
    continuous_toFun := h.continuous
    continuous_invFun := (h.toHomeomorphOfBijective C.degreeOne_adelic_bijective).continuous_invFun }
  e.trans (j).symm

theorem degreeOneAdelicEquiv_apply (g : B) : C.degreeOneAdelicEquiv g = (j).symm (P g) := rfl

theorem degreeOne_map_automorphic : (Δ).map P = AdelicGL.splitCentreRationalSubgroup K (r+1) := by
  rw [kpAutomorphicSubgroup,Subgroup.map_sup,AdelicGL.splitCentreRationalSubgroup]
  congr 1
  · apply le_antisymm
    · rw [Subgroup.map_le_iff_le_comap,kpSplitCentreLift,Subgroup.closure_le]
      rintro _ ⟨x,hx,rfl⟩
      rw [pow_one]
      exact hx
    · intro y hy
      obtain ⟨x,rfl⟩ := C.degreeOne_adelic_bijective.surjective y
      exact ⟨x,Subgroup.subset_closure ⟨x,hy,pow_one _⟩,rfl⟩
  · have hp (g : RationalGL K (r+1)) : P (C.rationalLift g) = AdelicGL.rational K (r+1) g :=
      WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
        C.hcoeff C.hTor g
    ext x
    constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨g,(hp g).symm⟩
    · rintro ⟨g,rfl⟩
      exact ⟨_,⟨g,rfl⟩,hp g⟩

theorem degreeOneAdelicEquiv_mem (x : B) : C.degreeOneAdelicEquiv x ∈ Γ ↔ x ∈ Δ := by
  have h := Subgroup.mem_map_iff_mem (K := Γ) (f := (j).toMonoidHom) (j).injective
    (x := C.degreeOneAdelicEquiv x)
  rw [map_canonicalRationalSubgroup K (r+1) (Nat.succ_pos _),← C.degreeOne_map_automorphic] at h
  rw [← h]
  change (j) ((j).symm (P x)) ∈ (Δ).map P ↔ _
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact Subgroup.mem_map_iff_mem C.degreeOne_adelic_bijective.injective

/-- The projection on representatives identifies the degree-one covered
quotient with the canonical quotient by the split centre and rational points. -/
def degreeOneQuotientEquiv : Q ≃ₜ CanonicalQuotient K GLG :=
  Homeomorph.Quotient.congr C.degreeOneAdelicEquiv.toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply,QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ Δ ↔ C.degreeOneAdelicEquiv y * (C.degreeOneAdelicEquiv x)⁻¹ ∈ Γ
    rw [← map_inv,← map_mul,C.degreeOneAdelicEquiv_mem])

theorem degreeOneQuotientEquiv_translate (g : B) (a : Q) :
    LeftCosetSpace.rightTranslate Γ (C.degreeOneAdelicEquiv g) (C.degreeOneQuotientEquiv a) =
      C.degreeOneQuotientEquiv (LeftCosetSpace.rightTranslate Δ g a) := by
  obtain ⟨y,rfl⟩ := LeftCosetSpace.mk_surjective Δ a
  exact congrArg (LeftCosetSpace.mk Γ) (map_mul C.degreeOneAdelicEquiv y g).symm

variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
local notation "μ" => canonicalMeasure K GLG
local notation "s" => canonicalSubgroupHaarMeasure K GLG centralSplitTorusCharacter hGL
local notation "q" => C.degreeOneQuotientEquiv

include hδ in
/-- The projection transports any nonzero finite invariant measure to a
positive multiple of the canonical measure. -/
theorem degreeOneQuotientEquiv_measure [IsFiniteMeasure δ] (hn : δ ≠ 0) :
    ∃ t : ℝ≥0, t ≠ 0 ∧ δ.map q = t • μ := by
  let : BorelSpace Q := ⟨rfl⟩
  let := canonicalQuotient_borelSpace K GLG centralSplitTorusCharacter hGL
  have hq := (q).continuous.measurable
  have hne := (Measure.map_eq_zero_iff hq.aemeasurable).not.mpr hn
  have hi (g : AdelicGroupPoints K GLG) : MeasurePreserving (LeftCosetSpace.rightTranslate Γ g)
      (δ.map q) (δ.map q) := by
    obtain ⟨x,rfl⟩ := C.degreeOneAdelicEquiv.surjective g
    have ht := (LeftCosetSpace.continuous_rightTranslate Γ (C.degreeOneAdelicEquiv x)).measurable
    refine ⟨ht,?_⟩
    rw [Measure.map_map ht hq,show LeftCosetSpace.rightTranslate Γ (C.degreeOneAdelicEquiv x) ∘ q =
      q ∘ LeftCosetSpace.rightTranslate Δ x from funext (C.degreeOneQuotientEquiv_translate x),
      ← Measure.map_map hq (hδ x).measurable,(hδ x).map_eq]
  have hcl := isClosed_canonicalRationalSubgroup K GLG centralSplitTorusCharacter hGL
  let := leftQuotient_t2Space Γ hcl
  let := leftQuotient_locallyCompactSpace Γ
  let := (leftQuotient_isOpenQuotientMap Γ).secondCountableTopology
  let : LocallyCompactSpace Γ := hcl.locallyCompactSpace
  let : SecondCountableTopology Γ := TopologicalSpace.Subtype.secondCountableTopology _
  let := canonicalSubgroupHaarMeasure_isHaarMeasure K GLG centralSplitTorusCharacter hGL
  have hμ := canonicalMeasure_isCompatible K GLG centralSplitTorusCharacter hGL
  let := hμ.regular
  obtain ⟨t,ht,he⟩ := exists_pos_smul_eq_of_rightInvariant_quotient Γ hcl s
    (δ.map q) μ hne hμ.nonzero hi (canonicalMeasure_rightInvariant K GLG centralSplitTorusCharacter hGL)
  exact ⟨t.toNNReal,(Real.toNNReal_pos.mpr ht).ne',he⟩

/-- The canonical linear right action pulls back unitarily to the
covered quotient with the specified invariant measure. -/
theorem exists_degreeOne_intertwiner [IsFiniteMeasure δ] (hn : δ ≠ 0) :
    ∃ U : H ≃ₗᵢ[ℂ] Lp ℂ 2 δ, ∀ (g : B) (x : H),
      U (R (C.degreeOneAdelicEquiv g) x) = kpL2RightAction δ hδ g (U x) := by
  let : BorelSpace Q := ⟨rfl⟩
  let := canonicalQuotient_borelSpace K GLG centralSplitTorusCharacter hGL
  let e := (q).toMeasurableEquiv
  obtain ⟨t,ht,he⟩ := C.degreeOneQuotientEquiv_measure hδ hn
  change δ.map e = t • μ at he
  let U := isometryEquiv e t ht he
  refine ⟨U,?_⟩
  intro g x
  let y := C.degreeOneAdelicEquiv g
  have hy := canonicalMeasure_rightInvariant K GLG centralSplitTorusCharacter hGL y
  change U (Lp.compMeasurePreserving _ hy x) = Lp.compMeasurePreserving _ (hδ g) (U x)
  apply Lp.ext
  filter_upwards [coeFn_isometryEquiv e t ht he (Lp.compMeasurePreserving _ hy x),
    QuasiMeasurePreserving.ae_eq_comp (quasiMeasurePreserving e t he) (Lp.coeFn_compMeasurePreserving x hy),
    Lp.coeFn_compMeasurePreserving (U x) (hδ g),
    (hδ g).quasiMeasurePreserving.ae_eq_comp (coeFn_isometryEquiv e t ht he x)] with a h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  exact congrArg (fun z => normalization t • x z) (C.degreeOneQuotientEquiv_translate g a)

end KPTraceCoverData
end Langlands.KazhdanPatterson
