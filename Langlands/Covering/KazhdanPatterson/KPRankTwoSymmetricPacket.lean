import Langlands.Covering.KazhdanPatterson.KPRankTwoLineCoefficient
import Langlands.Global.LocalWavePacketMainTermFamilyProof

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsAffine U.X.left] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  [IsClosedImmersion (iU ≫ p).hom.hom.left] {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hG : IsConnectedReductive G) {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure] {n : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ)
  (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)

local notation "H" => AdelicGroupPoints F G
local notation "X₁" => (Fin 1 → ℝ)
local notation "V" => inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β
local notation "dV" => inducedL2Measure K hK.isCompact l μM e β

attribute [local irreducible] inducedHilbertSpace

variable {π : P ⟶ M} (w : Bool → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
  (cw : Bool → (M ⟶ M)) (Mop : Bool → (Fin n → ℝ) →
    inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β →L[ℂ]
    inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β)

/-- The two imaginary operators evaluated on the relative line. -/
def lineIntertwiner (b : Bool) (x : X₁) : V →L[ℂ] V :=
  Mop b (e.symm (er x : RealCharacterParameter F P))

local notation "L" => lineIntertwiner (iU := iU) (l := l) hK rho hs hc μM e β er Mop

variable (hu : LeviSubgroup.IsGeometricUnipotentRadical iU) (hi : IsIso (subgroupMultiplication l iU))
  (hπ : l ≫ π = 𝟙 M) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
  (hμ : IsIwasawaCompatibleMeasure K hK.isCompact p iU l μM)
  (hb : Continuous β ∧ HasCompactSupport β ∧ (∀ y, 0 ≤ β y) ∧ ∫ y, β y = 1)
  (hw : ∀ t, IsWeylConjugation p l p l (w t) (cw t))
  (hinj : Function.Injective (fun t => weylParameter l (cw t) π))
  (hsur : ∀ s ∈ weylParameterSet p l p l π, ∃ t, weylParameter l (cw t) π = s)
  (ht : ∀ t y, (er (lineAction t y) : RealCharacterParameter F P) = realWeylParameter l (cw t) π (er y))
  (hop : ∀ t, IsImaginaryIntertwiningOperator hK hK rho hs hc iU l a r hA hT iU l π
    (w t) (cw t) μM μM e e β β (Mop t))

include hG hu hi hπ hr hk hμ hb hw hop

theorem lineIntertwiner_inner (b : Bool) (x : X₁) (u v : V) :
    inner ℂ (L b x u) (L b x v) = inner ℂ u v := by
  exact inner_map_map_of_isImaginaryIntertwiningOperator (r' := r) (hA' := hA) (hT' := hT)
    intertwiningImaginaryUnitarity inducedRestrictionMemLp intertwiningSquareIntegrableExpansion
    hG hu hu hi hπ hk hr hμ hμ hb hb (hw b) (measurePreserving_realWeylParameter r hπ (hw b) e)
    (Mop b) (hop b) _ u v

omit hG hu hi hπ hr hk hμ hb hw hop in
private theorem lineAction_inv (s : Bool) (x : X₁) : lineAction s (lineAction s x) = x := by
  cases s <;> simp [lineAction]

include hinj hsur ht in
theorem reflectedTest_intertwines {v : H → ℂ}
    (hv : IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l v)
    (h : V) (hh : ⇑(h : Lp ℂ 2 dV) =ᵐ[dV] inducedRestriction K p l v)
    (c : X₁ → ℂ) (t : Bool) (y : X₁) :
    reflectedTest L h c (lineAction t y) = L t y (reflectedTest L h c y) := by
  obtain ⟨φ, hφ⟩ := exists_equiv_postcomp (P := fun _ : Unit => P) (M := fun _ => M)
    (p := fun _ => p) (l := fun _ => l) (π := fun _ => π) (fun _ => hπ) (fun _ _ => Bool)
    (fun _ _ => w) (fun _ _ => cw) (fun _ _ => hw) (fun _ _ => hinj) (fun _ _ => hsur)
    () (i' := ()) (i'' := ()) t
  have hco (s : Bool) (x : X₁) : lineAction (φ s) x = lineAction t (lineAction s x) := by
    have hreal := realWeylParameter_eq_comp_of_weylParameter <| (hφ s).trans
      (weylParameter_comp l (cw s) π l (cw t) π hπ).symm
    apply er.injective
    apply Subtype.ext
    rw [ht, ht, ht, hreal]
    rfl
  have he (s : Bool) : lineAction (φ s) (lineAction t y) = lineAction s y := by
    rw [← lineAction_inv (φ s) (lineAction s y), hco s (lineAction s y), lineAction_inv]
  have heq (s : Bool) (x : X₁) : L (φ s) x h = L t (lineAction s x) (L s x h) := by
    have hx := map_comp_of_isImaginaryIntertwiningOperator (r := r) (r' := r) (r'' := r)
      (hA := hA) (hT := hT) (hA' := hA) (hT' := hT) (hA'' := hA) (hT'' := hT)
      intertwiningSquareIntegrableExpansion intertwiningCocycle.{0}
      intertwiningRepresentativeIndependence inducedRestrictionMemLp hG hu hu hu hi hi hi hπ hπ
      hk hr hμ hμ hb hb (hw s) (hw t) (hw (φ s)) (hφ s) (Mop s) (hop s) (Mop t) (hop t)
      (Mop (φ s)) (hop (φ s)) hv h hh (e.symm (er x : RealCharacterParameter F P))
    unfold lineIntertwiner
    rw [hx, LinearEquiv.apply_symm_apply, ← ht]
  unfold reflectedTest
  rw [← φ.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [he, heq, lineAction_inv, map_smul]

local notation "Λ" => ComplexCharacterParameter F P
local notation "σ" => spectralMeasure 1
local notation "nP" => (fun _ : Unit => ∑ _ : Unit, Fintype.card Bool)
local notation "S" => relativeSymmetricFamilySpace (P := fun _ : Unit => P)
  (M := fun _ => M) (U := fun _ => U) (p := fun _ => p) (fun _ => hK) rho hs hc
  (fun _ => iU) (fun _ => l) (fun _ => μM) (fun _ => n) (fun _ => e) (fun _ => β)
  (fun _ => 1) nP 1 one_ne_zero (fun _ _ => Bool) (fun _ => er) (fun _ _ => lineAction)
  (fun _ _ => measurePreserving_lineAction) (fun _ _ => Mop)
local notation "SmoothFamily" => IsRelativeSmoothCompactFamily (P := fun _ : Unit => P)
  (M := fun _ => M) (U := fun _ => U) (p := fun _ => p) (fun _ => hK) rho hs hc
  (fun _ => iU) (fun _ => l) (fun _ => μM) (fun _ => n) (fun _ => e) (fun _ => β)
  (fun _ => 1) nP 1

include hinj hsur ht in
set_option maxHeartbeats 4500000 in
/-- The two-sign test gives a symmetric smooth compact family whose unweighted
Eisenstein integral is twice that of the initial inducing vector. -/
theorem exists_reflectedPacket {v : H → ℂ}
    (hv : IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l v)
    (h : V) (hh : ⇑(h : Lp ℂ 2 dV) =ᵐ[dV] inducedRestriction K p l v)
    {c : X₁ → ℂ} (hcd : ContDiff ℝ (⊤ : ℕ∞) c) (hcc : HasCompactSupport c)
    (E : Λ → H → ℂ) (D : Set Λ) (hD : Set.range (imaginaryParameter F P) ⊆ D)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hre : ∃ b : ℝ, ∀ lam, r.IsRegularParameter hA hT b lam → E lam = hK.eisensteinSeries v lam) :
    ∃ (Φ : S) (k : ℕ) (u : Fin k → H → ℂ) (d : Fin k → X₁ → ℂ) (E' : Fin k → Λ → H → ℂ) (D' : Set Λ),
      (Φ.val () =ᵐ[σ] reflectedTest L h c) ∧
      SmoothFamily (fun _ => k) (fun _ => u) (fun _ => d) Φ.val ∧
      IsEisensteinContinuation hK r hA hT u E' D' ∧
      ∀ g, (∫ y, ∑ q, d q y * E' q (imaginaryParameter F P (er y : RealCharacterParameter F P)) g ∂σ) =
        (Fintype.card Bool : ℂ) * ∫ x, c x * E (imaginaryParameter F P (er x : RealCharacterParameter F P)) g ∂σ := by
  choose τ hτ using fun t => exists_relativeWeylCoordinate_linearEquiv r r hπ (hw t) er er
    (lineAction t) (ht t)
  have hτ' (t : Bool) (x : X₁) : (τ t).symm x = lineAction t x := by
    apply (τ t).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hτ, lineAction_inv]
  have hτm (t : Bool) : MeasurePreserving (τ t) σ σ := by
    have he : ⇑((τ t).toLinearEquiv.toLinearMap) = lineAction t := funext (hτ t)
    apply measurePreserving_spectralMeasure_of_linearMap (τ t).toLinearEquiv.toLinearMap
    rw [he]
    exact measurePreserving_lineAction t
  have hcomp := @exists_relativeSymmetrizedComponent F inferInstance inferInstance G
      inferInstance inferInstance inferInstance Unit (fun _ => P) (fun _ => M) (fun _ => U) (fun _ => A)
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => p) (fun _ => inferInstance)
      (fun _ => iU) (fun _ => l) (fun _ => inferInstance) (fun _ => a) (fun _ => r)
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => π)
      K N d (fun _ => μM) (fun _ => inferInstance) (fun _ => n) (fun _ => e) (fun _ => β) 1
      (fun _ => 1) (fun _ => er) (fun _ _ => Bool) (fun _ _ => inferInstance) (fun _ _ => w) (fun _ _ => cw)
      (fun _ => hA) (fun _ => hT) hG (fun _ => hu) (fun _ => hi) (fun _ => hπ) (fun _ => hK)
      rho hs hc hk hr (fun _ => hμ) (fun _ => hb) one_ne_zero (fun _ _ => hw)
      (fun _ _ => Mop) (fun _ _ => hop) (fun _ _ => τ)
      (fun _ _ t x => by rw [hτ]; exact ht t x) (fun _ _ => hτm) () () v hv h hh c hcd hcc E D hD hE hre
  refine hcomp.elim fun k hk₁ => hk₁.elim fun u hu₁ => hu₁.elim fun d hd₁ => ?_
  refine hd₁.elim fun hm hm₁ => hm₁.elim fun E' hE₁ => hE₁.elim fun D' hD₁ => ?_
  have hu' := hD₁.1
  have hd := hD₁.2.1
  have hcont := hD₁.2.2.1
  have hrep := hD₁.2.2.2.1
  have hθ := hD₁.2.2.2.2
  have he (y : X₁) : (reflectedTest (E := V) L h c y : Lp ℂ 2 dV) = ∑ q, d q y • (hm q).toLp _ := by
    simpa only [reflectedTest, lineIntertwiner, hτ', NNReal.coe_one, Complex.ofReal_one,
      inv_one, one_smul] using hrep y
  let ν := ((nP () : ℝ≥0∞)⁻¹ * ((1 : ℝ≥0) : ℝ≥0∞)) • σ
  have hmem : MemLp (reflectedTest L h c) 2 ν := by
    let b (q : Fin k) : V := ⟨(hm q).toLp _,
      toLp_mem_inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β (hu' q) (hm q)⟩
    have heq : reflectedTest L h c = fun y => ∑ q, d q y • b q := by
      funext y
      apply Subtype.ext
      refine (he y).trans ?_
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rfl
    rw [heq]
    exact memLp_finsetSum (f := fun q y => d q y • b q) Finset.univ fun q _ =>
      memLp_smul_spectralMeasure (by simp) ((hd q).1.continuous.smul continuous_const)
        (HasCompactSupport.smul_right (f' := fun _ => b q) (hd q).2)
  let Φ := WithLp.toLp 2 fun _ : Unit => hmem.toLp _
  have hae : hmem.toLp _ =ᵐ[σ] reflectedTest L h c :=
    ae_spectralMeasure_le_smul 1 (c := (nP () : ℝ≥0∞)⁻¹ * ((1 : ℝ≥0) : ℝ≥0∞))
      (by simp) hmem.coeFn_toLp
  have hsym : Φ ∈ S := by
    intro _ _ t
    have ht' := (tendsto_ae_smul_spectralMeasure (measurePreserving_lineAction t)
      (c := (nP () : ℝ≥0∞)⁻¹ * ((1 : ℝ≥0) : ℝ≥0∞)) (by simp)).eventually hmem.coeFn_toLp
    filter_upwards [ht', hae] with y hy hy'
    exact hy.trans ((reflectedTest_intertwines r hA hT hG hK rho hs hc μM e β er w cw Mop
      hu hi hπ hr hk hμ hb hw hinj hsur ht hop hv h hh c t y).trans (congrArg (L t y) hy'.symm))
  refine ⟨⟨Φ, hsym⟩, k, u, d, E', D', hae, ⟨fun _ => hu', fun _ => hd, ?_⟩, hcont, ?_⟩
  · intro i
    filter_upwards [hmem.coeFn_toLp] with y hy
    have hval : (Φ i y : Lp ℂ 2 dV) = ∑ q, d q y • (hm q).toLp _ :=
      (congrArg Subtype.val hy).trans (he y)
    rw [hval]
    exact (sum_smul_toLp_mem_inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β hu' hm
      (fun q => d q y)).2
  · intro g
    simpa only [ENNReal.coe_one, one_smul] using hθ g

end Langlands.KazhdanPatterson.RankTwoMoments
