import Langlands.HarmonicAnalysis.SmoothWeakFubini
import Langlands.Representation.Aubert.General.CorrectedOrbitJacquet
import Langlands.Representation.NormalizedIntertwining.CocycleHaar
import Langlands.Representation.NormalizedIntertwining.CocycleInputs
import Langlands.Representation.Tensor.FiniteRegrouping
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Composition of convergent intertwining integrals -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
variable {N : ℕ} {B : BlockShape N} {T : F.TopologicalData}

/-- Reindex the inducing tensor in the order of the permuted blocks. -/
def tensorReindex (π : Blocks.{uF, uV} T B) (σ : Equiv.Perm (Fin B.length)) :
    BlockTensor T B π ≃ₗ[ℂ] BlockTensor T (permutedShape B σ) (permutedBlocks σ π) :=
  PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ

/-- The point of the source induced function in inversion coordinates. -/
def inversionArgument (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    (x : InversionCoordinates B σ → F.Carrier) (g : GeneralLinear N F.Carrier) :
    GeneralLinear N F.Carrier :=
  (weylRepresentative B σ)⁻¹ * inversionRadical B σ x * g

/-- Pull back a convergent weak intertwining integral to the product measure of
its inversion coordinates and reindex its output into the source tensor. -/
theorem intertwiningIntegral_coordinates
    (μ : @Measure F.Carrier (@borel F.Carrier T.topology))
    (σ : Equiv.Perm (Fin B.length)) (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)
    {A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)} :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    IsIntertwiningIntegral μ σ π s A →
      ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier),
        SmoothWeakIntegral.HasIntegral (embeddedInducing T B π s).representation
          (Measure.pi fun _ : InversionCoordinates B σ => μ)
          (fun x => inducedEval (T := T) (B := B) (π := π) (s := s) f
            (inversionArgument B σ x g))
          ((tensorReindex π σ).symm (inducedEval (π := permutedBlocks σ π)
            (s := permutedParameter σ s) (A f) g)) := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let Q := StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier)
    (targetRadical F B σ)
  let : MeasurableSpace Q := borel Q
  intro h f g ℓ
  let w : GeneralLinear N F.Carrier := weylRepresentative B σ
  let q : (InversionCoordinates B σ → F.Carrier) → Q := inversionQuotientPoint B σ
  let ν := Measure.pi fun _ : InversionCoordinates B σ => μ
  let φ : Q → ℂ := fun z => ℓ.val
    (StandardIntertwining.integrand B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
      (embeddedInducing T B π s) (w⁻¹ * g) (toLeviTwisted f) z)
  have hi := h f (w⁻¹ * g) ℓ
  have hφ : Integrable φ (Measure.map q ν) := hi.1
  have hq : Measurable q := measurable_inversionQuotientPoint_borel B σ T
  let ev := inducedEval (T := T) (B := B) (π := π) (s := s) f
  let ev' := inducedEval (T := T) (B := permutedShape B σ) (π := permutedBlocks σ π)
    (s := permutedParameter σ s) (A f)
  have he : φ ∘ q = fun x => ℓ.val (ev (inversionArgument B σ x g)) := by
    funext x
    have ha : (w⁻¹ * inversionRadical B σ x * (w⁻¹)⁻¹) * (w⁻¹ * g) =
        inversionArgument B σ x g := by
      rw [inv_inv, mul_assoc (w⁻¹ * inversionRadical B σ x), mul_inv_cancel_left]
      rfl
    exact congrArg (fun y => ℓ.val (ev y)) ha
  refine ⟨he ▸ hφ.comp_measurable hq, ?_⟩
  calc
    _ = ∫ x, (φ ∘ q) x ∂ν := by rw [he]
    _ = ∫ z, φ z ∂Measure.map q ν :=
      (integral_map hq.aemeasurable hφ.aestronglyMeasurable).symm
    _ = _ := by
      change (∫ z, φ z ∂Measure.map q ν) =
        ℓ.val ((tensorReindex π σ).symm (ev' g))
      have hv : (∫ z, φ z ∂Measure.map q ν) =
          ℓ.val ((tensorReindex π σ).symm (ev' (w * (w⁻¹ * g)))) := hi.2
      exact hv.trans (congrArg (fun x => ℓ.val ((tensorReindex π σ).symm (ev' x)))
        (mul_inv_cancel_left w g))

private def reindexSmoothDual
    (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ) (σ : Equiv.Perm (Fin B.length))
    (ℓ : letI := T.topology; SmoothDual (embeddedInducing T B π s).representation) :
    letI := T.topology
    SmoothDual (embeddedInducing T (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ s)).representation := by
  letI := T.topology
  letI := isTopologicalRing T
  let C := permutedShape B σ
  let E := B.leviEquivContinuous F.Carrier
  let E' := C.leviEquivContinuous F.Carrier
  let e := FiniteTensor.reindexGroupContinuous
    (fun i => GeneralLinear (B.size i) F.Carrier) σ.symm
  let θ := (E'.symm.trans e.symm).trans E
  let r := tensorReindex π σ
  let R := FiniteTensor.reindexEquiv σ.symm (fun i => (twistedBlocks T B π s i).representation)
  have hR (m : C.leviSubgroup F.Carrier) (v : BlockTensor T C (permutedBlocks σ π)) :
      r.symm ((embeddedInducing T C (permutedBlocks σ π)
        (permutedParameter σ s)).representation m v) =
        (embeddedInducing T B π s).representation (θ m) (r.symm v) := by
    change _ = (leviTensor T B π s).representation (E.symm (θ m)) (r.symm v)
    have hθ : E.symm (θ m) = e.symm (E'.symm m) := E.symm_apply_apply _
    rw [hθ]
    exact LinearMap.congr_fun (R.symm.isIntertwining' (E'.symm m)) v
  refine ⟨ℓ.val.comp r.symm.toLinearMap, ?_⟩
  obtain ⟨K, hK⟩ := ℓ.property
  let K' := K.comap θ.toMonoidHom θ.continuous
  refine ⟨K', ?_⟩
  intro k
  apply LinearMap.ext
  intro v
  change ℓ.val (r.symm ((embeddedInducing T C (permutedBlocks σ π)
    (permutedParameter σ s)).representation (k : C.leviSubgroup F.Carrier)⁻¹ v)) =
    ℓ.val (r.symm v)
  calc
    _ = ℓ.val ((embeddedInducing T B π s).representation (θ (k : C.leviSubgroup F.Carrier)⁻¹)
        (r.symm v)) := congrArg ℓ.val (hR (k : C.leviSubgroup F.Carrier)⁻¹ v)
    _ = _ := by
      rw [map_inv]
      exact LinearMap.congr_fun (hK ⟨θ k, k.property⟩) (r.symm v)

set_option maxHeartbeats 850000 in
private theorem integral_comp_of_length_additive
    (μ : @Measure F.Carrier (@borel F.Carrier T.topology))
    (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)
    (σ τ : Equiv.Perm (Fin B.length))
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (A₁ : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s))
    (A₂ : InducedMap T (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) τ (permutedParameter σ s)))
    (A₃ : InducedMap T B π s (permutedBlocks (τ * σ) π) (permutedParameter (τ * σ) s)) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    ∀ [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant],
    IsIntertwiningIntegral (T := T) (B := B) μ σ π s A₁ →
    IsIntertwiningIntegral (T := T) (B := permutedShape B σ) μ τ
      (permutedBlocks σ π) (permutedParameter σ s) A₂ →
    IsIntertwiningIntegral (T := T) (B := B) μ (τ * σ) π s A₃ →
    A₂.comp A₁ = A₃ := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.secondCountableTopology
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro _ _ _ h₁ h₂ h₃
  let C := permutedShape B σ
  let D := permutedShape B (τ * σ)
  let π₁ := permutedBlocks σ π
  let s₁ := permutedParameter σ s
  let π₂ := permutedBlocks (τ * σ) π
  let s₂ := permutedParameter (τ * σ) s
  let X := InversionCoordinates B σ → F.Carrier
  let Y := InversionCoordinates C τ → F.Carrier
  let Z := InversionCoordinates B (τ * σ) → F.Carrier
  let μ₁ : Measure X := Measure.pi fun _ => μ
  let μ₂ : Measure Y := Measure.pi fun _ => μ
  let μ₃ : Measure Z := Measure.pi fun _ => μ
  let r₁ := tensorReindex π σ
  let r₂ := tensorReindex (T := T) (B := C) π₁ τ
  let r₃ := tensorReindex π (τ * σ)
  have hr : r₁.trans r₂ = r₃ :=
    PiTensorProduct.reindex_trans (R := ℂ) (s := fun i => (π i : Type uV)) σ τ
  obtain ⟨c, hc, hrad⟩ := exists_inversionProduct B hlen μ
  have hw := weylRepresentative_mul_of_length_additive (F := F) B hlen
  have harg (xy : X × Y) (g : GeneralLinear N F.Carrier) :
      inversionArgument B (τ * σ) (c xy) g =
        inversionArgument B σ xy.1 (inversionArgument C τ xy.2 g) := by
    unfold inversionArgument
    rw [hw, hrad xy, mul_inv_rev]
    dsimp only [C]
    group
  let M := B.leviSubgroup F.Carrier
  let : LocallyCompactSpace M := (B.isClosed_leviSubgroup F.Carrier).locallyCompactSpace
  let : NonarchimedeanGroup M :=
    Aubert.General.CorrectedFiltration.nonarchimedeanGroup_of_isInducing M.subtype
      Topology.IsInducing.subtypeVal
  let ρ := (embeddedInducing T B π s).representation
  let hρ : IsSmooth ρ := (embeddedInducing T B π s).isSmooth
  have hcofinal := Aubert.General.compactOpenCofinal_of_nonarchimedean M
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let ev := inducedEval (T := T) (B := B) (π := π) (s := s) f
  let ev₁ := inducedEval (T := T) (B := C) (π := π₁) (s := s₁) (A₁ f)
  let ev₂ := inducedEval (T := T) (B := D) (π := π₂) (s := s₂) (A₂ (A₁ f))
  let ev₃ := inducedEval (T := T) (B := D) (π := π₂) (s := s₂) (A₃ f)
  change ev₂ g = ev₃ g
  let fib (xy : X × Y) := ev (inversionArgument B σ xy.1 (inversionArgument C τ xy.2 g))
  let total (z : Z) := ev (inversionArgument B (τ * σ) z g)
  let j (y : Y) := r₁.symm (ev₁ (inversionArgument C τ y g))
  have hinner (y : Y) : SmoothWeakIntegral.HasIntegral ρ μ₁ (fun x => fib (x, y)) (j y) :=
    intertwiningIntegral_coordinates μ σ π s h₁ f (inversionArgument C τ y g)
  have houter : SmoothWeakIntegral.HasIntegral ρ μ₂ j (r₁.symm (r₂.symm (ev₂ g))) := by
    intro ℓ
    exact intertwiningIntegral_coordinates (T := T) (B := C) μ τ π₁ s₁ h₂ (A₁ f) g
      (reindexSmoothDual π s σ ℓ)
  have htotal : SmoothWeakIntegral.HasIntegral ρ μ₃ total (r₃.symm (ev₃ g)) :=
    intertwiningIntegral_coordinates μ (τ * σ) π s h₃ f g
  have hprod : SmoothWeakIntegral.HasIntegral ρ (μ₁.prod μ₂) fib (r₃.symm (ev₃ g)) := by
    intro ℓ
    let φ (z : Z) := ℓ.val (total z)
    have hφ : Integrable φ μ₃ := (htotal ℓ).1
    have hφc : (φ ∘ c) = fun xy => ℓ.val (fib xy) :=
      funext fun xy => congrArg (fun a => ℓ.val (ev a)) (harg xy g)
    have hc' : MeasurePreserving c (μ₁.prod μ₂) μ₃ := hc
    refine ⟨hφc ▸ hc'.integrable_comp_of_integrable hφ, ?_⟩
    have hmap : (∫ z, φ z ∂μ₃) = ∫ xy, (φ ∘ c) xy ∂(μ₁.prod μ₂) := by
      rw [← hc'.map_eq] at hφ ⊢
      exact integral_map hc'.measurable.aemeasurable hφ.aestronglyMeasurable
    rw [hφc] at hmap
    exact hmap.symm.trans (htotal ℓ).2
  have hcomp := houter.prod (fun ℓ => (hprod ℓ).1) (Filter.Eventually.of_forall hinner)
  have hval := SmoothWeakIntegral.HasIntegral.unique hcofinal hρ hcomp hprod
  apply r₃.symm.injective
  exact (congrArg (fun r : BlockTensor T B π ≃ₗ[ℂ] BlockTensor T D π₂ => r.symm (ev₂ g))
    hr).symm.trans hval

private theorem inversionArgument_one
    (x : InversionCoordinates B (1 : Equiv.Perm (Fin B.length)) → F.Carrier)
    (g : GeneralLinear N F.Carrier) : inversionArgument B 1 x g = g := by
  have hc : permutationInversionCount B.length (1 : Equiv.Perm (Fin B.length)) = 0 := by
    have he : permutationInversions B.length (1 : Equiv.Perm (Fin B.length)) = ∅ := by
      ext ⟨i, j⟩
      rw [mem_permutationInversions_iff]
      simp only [Equiv.Perm.one_apply, Finset.notMem_empty, iff_false]
      exact fun hij => lt_asymm hij.1 hij.2
    rw [permutationInversionCount_eq_card_permutationInversions, he, Finset.card_empty]
  have hw := weylRepresentative_mul_of_length_additive (F := F) B (σ := 1) (τ := 1)
    (by rw [one_mul, hc, zero_add])
  rw [one_mul] at hw
  have hw' : weylRepresentative (F := F) B 1 = 1 := mul_eq_left.mp hw.symm
  have hx : inversionRadical (F := F) B 1 x = 1 := by
    unfold inversionRadical BlockShape.radicalMatrix
    rw [← map_one (GeneralLinear.reindex (R := F.Carrier) B.indexEquiv)]
    congr 1
    apply Units.ext
    ext a b
    change (if a = b then (1 : F.Carrier) else if h : a.1 < b.1 then
      if h' : b.1 < a.1 then x ⟨⟨⟨(a.1, b.1), h⟩, h'⟩, (a.2, b.2)⟩ else 0
      else 0) = (if a = b then 1 else 0)
    split_ifs with hab hlt hgt
    · rfl
    · exact (lt_asymm hlt hgt).elim
    · rfl
    · rfl
  simp only [inversionArgument, hw', hx, inv_one, one_mul]

/-- The weak integral for the identity permutation is the identity operator. -/
theorem intertwiningIntegral_one
    (μ : @Measure F.Carrier (@borel F.Carrier T.topology))
    (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)
    (A : InducedMap T B π s π s) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    IsIntertwiningIntegral (T := T) (B := B) μ 1 π s A →
      A = Representation.IntertwiningMap.id (induced T B π s).representation := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let X := InversionCoordinates B (1 : Equiv.Perm (Fin B.length))
  let : IsEmpty X := ⟨fun x => lt_asymm x.1.1.2 x.1.2⟩
  let ν := Measure.pi fun _ : X => μ
  have hν : ν Set.univ = 1 := by
    calc
      ν Set.univ = ∏ i : X, μ Set.univ :=
        @Measure.pi_univ X (fun _ => F.Carrier) _ _ (fun _ => μ) (fun i => isEmptyElim i)
      _ = 1 := by rw [Finset.univ_eq_empty, Finset.prod_empty]
  let M := B.leviSubgroup F.Carrier
  let : LocallyCompactSpace M := (B.isClosed_leviSubgroup F.Carrier).locallyCompactSpace
  let : NonarchimedeanGroup M :=
    Aubert.General.CorrectedFiltration.nonarchimedeanGroup_of_isInducing M.subtype
      Topology.IsInducing.subtypeVal
  let ρ := (embeddedInducing T B π s).representation
  have hsep := Aubert.General.compactOpenCofinal_of_nonarchimedean M
  have hr : tensorReindex (T := T) (B := B) π 1 = LinearEquiv.refl ℂ (BlockTensor T B π) :=
    PiTensorProduct.reindex_refl (R := ℂ) (s := fun i => (π i : Type uV))
  intro h
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let ev := inducedEval (T := T) (B := B) (π := π) (s := s)
  change ev (A f) g = ev f g
  have hf : SmoothWeakIntegral.HasIntegral ρ ν (fun _ => ev f g) (ev (A f) g) := by
    have hv := intertwiningIntegral_coordinates (T := T) (B := B) μ 1 π s (A := A) h f g
    rw [hr] at hv
    have ha : (fun x : X → F.Carrier => ev f (inversionArgument B 1 x g)) = fun _ => ev f g :=
      funext fun x => congrArg (ev f) (inversionArgument_one x g)
    rw [ha] at hv
    exact hv
  have hg : SmoothWeakIntegral.HasIntegral ρ ν (fun _ => ev f g) (ev f g) := by
    intro ℓ
    exact ⟨(hf ℓ).1, by rw [integral_const, Measure.real, hν, ENNReal.toReal_one, one_smul]⟩
  have hval := SmoothWeakIntegral.HasIntegral.unique (ρ := ρ) (μ := ν)
    hsep (embeddedInducing T B π s).isSmooth hf hg
  exact hval

/-- Convergent intertwining integrals compose along a length-additive product. -/
theorem integralCocycle : IntegralCocycleStatement.{uF, uV} := by
  intro p hp F ψ ν N B π _ σ τ hlen s A₁ A₂ A₃
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := isTopologicalRing T
  let := T.secondCountableTopology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := ν.val.isAddHaar
  let := ν.val.regular
  have hl : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ := by
    simpa only [permutationInversionCount_eq_card_permutationInversions, Nat.add_comm] using hlen
  exact integral_comp_of_length_additive (T := T) (B := B) ν.val.measure π s σ τ hl A₁ A₂ A₃

end Langlands.NormalizedIntertwining
