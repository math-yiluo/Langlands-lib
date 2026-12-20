import Langlands.Endoscopy.TwistedGL.RightRectangleStatement
import Langlands.Representation.NormalizedIntertwining.SubblockUnnormalizedComparison
import Langlands.Representation.NormalizedIntertwining.RefinedLocalImage
import Langlands.Correspondence.AutomorphicPairFactors

/-! # Transport of normalized operators along block equivalences -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining HarmonicAnalysis
  MeasureTheory

universe u v uF uV

section InducedEquiv

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π' π : Blocks.{uF, uV} T B}

/-- Inducing the inverse block equivalences undoes inducing the block equivalences. -/
theorem inducedBlockMap_symm_apply
    (e : ∀ i, letI := T.topology; (π' i).representation.Equiv (π i).representation)
    (s : Fin B.length → ℂ) (f : induced T B π' s) :
    inducedBlockMap (fun i => (e i).symm.toIntertwiningMap) s
      (inducedBlockMap (fun i => (e i).toIntertwiningMap) s f) = f := by
  let := T.topology
  apply induced_ext
  intro g
  rw [inducedEval_inducedBlockMap, inducedEval_inducedBlockMap, ← LinearMap.comp_apply,
    ← PiTensorProduct.map_comp]
  have h : (fun i => (e i).symm.toIntertwiningMap.toLinearMap ∘ₗ
      (e i).toIntertwiningMap.toLinearMap) = fun i => LinearMap.id :=
    funext fun i => LinearMap.ext fun x => (e i).symm_apply_apply x
  rw [h, PiTensorProduct.map_id]
  rfl

/-- Inducing the block equivalences undoes inducing their inverses. -/
theorem inducedBlockMap_apply_symm
    (e : ∀ i, letI := T.topology; (π' i).representation.Equiv (π i).representation)
    (s : Fin B.length → ℂ) (f : induced T B π s) :
    inducedBlockMap (fun i => (e i).toIntertwiningMap) s
      (inducedBlockMap (fun i => (e i).symm.toIntertwiningMap) s f) = f := by
  let := T.topology
  apply induced_ext
  intro g
  rw [inducedEval_inducedBlockMap, inducedEval_inducedBlockMap, ← LinearMap.comp_apply,
    ← PiTensorProduct.map_comp]
  have h : (fun i => (e i).toIntertwiningMap.toLinearMap ∘ₗ
      (e i).symm.toIntertwiningMap.toLinearMap) = fun i => LinearMap.id :=
    funext fun i => LinearMap.ext fun x => (e i).apply_symm_apply x
  rw [h, PiTensorProduct.map_id]
  rfl

/-- The equivalence of induced representations obtained by inducing block equivalences. -/
def inducedBlockEquiv
    (e : ∀ i, letI := T.topology; (π' i).representation.Equiv (π i).representation)
    (s : Fin B.length → ℂ) :
    letI := T.topology
    (induced T B π' s).representation.Equiv (induced T B π s).representation :=
  letI := T.topology
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap
      (inducedBlockMap (fun i => (e i).toIntertwiningMap) s).toLinearMap
      (inducedBlockMap (fun i => (e i).symm.toIntertwiningMap) s).toLinearMap
      (LinearMap.ext fun f => inducedBlockMap_apply_symm e s f)
      (LinearMap.ext fun f => inducedBlockMap_symm_apply e s f))
    (inducedBlockMap (fun i => (e i).toIntertwiningMap) s).isIntertwining'

theorem inducedBlockEquiv_apply
    (e : ∀ i, letI := T.topology; (π' i).representation.Equiv (π i).representation)
    (s : Fin B.length → ℂ) (f : induced T B π' s) :
    inducedBlockEquiv e s f = inducedBlockMap (fun i => (e i).toIntertwiningMap) s f :=
  rfl

theorem inducedBlockEquiv_symm_apply
    (e : ∀ i, letI := T.topology; (π' i).representation.Equiv (π i).representation)
    (s : Fin B.length → ℂ) (f : induced T B π s) :
    (inducedBlockEquiv e s).symm f =
      inducedBlockMap (fun i => (e i).symm.toIntertwiningMap) s f :=
  rfl

end InducedEquiv

section IntegralTransport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} {B : BlockShape N} {π' π : Blocks.{uF, uV} T B}

set_option maxHeartbeats 1000000 in
/-- A convergent intertwining integral for `π`, conjugated by induced block equivalences
`π' ≅ π`, is the convergent intertwining integral for `π'`. -/
theorem isIntertwiningIntegral_conj [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (σ : Equiv.Perm (Fin B.length))
    (e : ∀ i, letI := T.topology; (π' i).representation.Equiv (π i).representation)
    (s : Fin B.length → ℂ)
    {A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)} :
    letI := T.topology
    ∀ [BorelSpace F.Carrier], IsIntertwiningIntegral μ σ π s A →
      IsIntertwiningIntegral μ σ π' s
        ((inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
          (π' := permutedBlocks σ π') (fun i => (e (σ⁻¹ i)).symm.toIntertwiningMap)
          (permutedParameter σ s)).comp
          (A.comp (inducedBlockMap (fun i => (e i).toIntertwiningMap) s))) := by
  let := T.topology
  intro _ hA
  let := T.leviTopology B
  let := T.leviTopologicalGroup B
  have hcA := (isIntertwiningIntegral_iff_coordinates T σ μ A).mp hA
  apply (isIntertwiningIntegral_iff_coordinates T σ μ _).mpr
  intro f g
  let Φ := inducedBlockMap (fun i => (e i).toIntertwiningMap) s
  let m := FiniteTensor.externalMap (H := fun i => GeneralLinear (B.size i) F.Carrier)
    (fun i => (e i).symm.toIntertwiningMap)
  have h := (hcA (Φ f) g).map m
  have hm (y : GeneralLinear N F.Carrier) : m (inducedEval (Φ f) y) = inducedEval f y := by
    change PiTensorProduct.map (fun i => (e i).symm.toIntertwiningMap.toLinearMap)
      (PiTensorProduct.map (fun i => (e i).toIntertwiningMap.toLinearMap) (inducedEval f y)) = _
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have hid : (fun i => (e i).symm.toIntertwiningMap.toLinearMap ∘ₗ
        (e i).toIntertwiningMap.toLinearMap) = fun i => LinearMap.id :=
      funext fun i => LinearMap.ext fun x => (e i).symm_apply_apply x
    rw [hid, PiTensorProduct.map_id]
    rfl
  simp only [hm] at h
  have hv := PiTensorProduct.map_reindex_symm
    (fun i => (e i).symm.toIntertwiningMap.toLinearMap) σ (inducedEval (A (Φ f)) g)
  change SmoothWeakIntegral.HasIntegral _ _ _ (m _) at h
  rw [show m _ = _ from hv] at h
  exact h

end IntegralTransport

section FamilyTransport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π' π : Blocks.{uF, uV} T B}

/-- A rational family for `π`, conjugated by the induced block equivalences `π' ≅ π`
on both sides, as a rational family for `π'` with the same denominator. -/
def conjFamilyByBlockEquiv
    (e : ∀ i, letI := T.topology; (π' i).representation.Equiv (π i).representation)
    (σ : Equiv.Perm (Fin B.length))
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) :
    RationalFamily π' (permutedBlocks σ π') id (permutedParameter σ) :=
  letI := T.topology
  (P.precompChart (θ₀ := id) (fun t => inducedBlockMap (fun i => (e i).toIntertwiningMap) t)
    (compactBlockMap (fun i => (e i).toIntertwiningMap))
    (fun _ f => compactRestriction_inducedBlockMap _ _ f)).postcompChart
    (fun t => inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
      (π' := permutedBlocks σ π') (fun i => (e (σ⁻¹ i)).symm.toIntertwiningMap)
      (permutedParameter σ t))
    (compactBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
      (π' := permutedBlocks σ π') (fun i => (e (σ⁻¹ i)).symm.toIntertwiningMap))
    (fun _ f => compactRestriction_inducedBlockMap _ _ f)

theorem conjFamilyByBlockEquiv_denAt
    (e : ∀ i, letI := T.topology; (π' i).representation.Equiv (π i).representation)
    (σ : Equiv.Perm (Fin B.length))
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) (t : Fin B.length → ℂ) :
    (conjFamilyByBlockEquiv e σ P).denAt t = P.denAt t :=
  rfl

theorem conjFamilyByBlockEquiv_value
    (e : ∀ i, letI := T.topology; (π' i).representation.Equiv (π i).representation)
    (σ : Equiv.Perm (Fin B.length))
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) (t : Fin B.length → ℂ) :
    letI := T.topology
    (conjFamilyByBlockEquiv e σ P).value t =
      (inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
        (π' := permutedBlocks σ π') (fun i => (e (σ⁻¹ i)).symm.toIntertwiningMap)
        (permutedParameter σ t)).comp
        ((P.value t).comp (inducedBlockMap (fun i => (e i).toIntertwiningMap) t)) := by
  let := T.topology
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change (P.denAt t)⁻¹ • inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
      (π' := permutedBlocks σ π') (fun i => (e (σ⁻¹ i)).symm.toIntertwiningMap)
      (permutedParameter σ t) (P.num t (inducedBlockMap (fun i => (e i).toIntertwiningMap) t f)) =
    inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
      (π' := permutedBlocks σ π') (fun i => (e (σ⁻¹ i)).symm.toIntertwiningMap)
      (permutedParameter σ t)
      ((P.denAt t)⁻¹ • P.num t (inducedBlockMap (fun i => (e i).toIntertwiningMap) t f))
  rw [map_smul]

/-- A presentation of the unnormalized operator of `π`, conjugated by the induced block
equivalences, presents the unnormalized operator of `π'`. -/
theorem isUnnormalizedPresentation_conj [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (σ : Equiv.Perm (Fin B.length))
    (e : ∀ i, letI := T.topology; (π' i).representation.Equiv (π i).representation)
    {P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)} :
    letI := T.topology
    ∀ [BorelSpace F.Carrier], IsUnnormalizedPresentation μ σ π P →
      IsUnnormalizedPresentation μ σ π' (conjFamilyByBlockEquiv e σ P) := by
  let := T.topology
  intro _ hP
  obtain ⟨c, hc⟩ := hP
  refine ⟨c, fun s hs => ?_⟩
  obtain ⟨hreg, hint⟩ := hc s hs
  refine ⟨hreg, ?_⟩
  rw [conjFamilyByBlockEquiv_value]
  exact isIntertwiningIntegral_conj T μ σ e s hint

end FamilyTransport

section NormalizedTransport

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} {B : BlockShape N} {π' π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}

theorem isSelfDualUnnormalizedPresentation_conj (σ : Equiv.Perm (Fin B.length))
    (e : ∀ i, letI := F.canonicalTopologicalData.topology;
      (π' i).representation.Equiv (π i).representation)
    {P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)} :
    IsSelfDualUnnormalizedPresentation.{uF, uV} F ψ ν σ π P →
      IsSelfDualUnnormalizedPresentation.{uF, uV} F ψ ν σ π' (conjFamilyByBlockEquiv e σ P) := by
  let := F.canonicalTopologicalData.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  exact isUnnormalizedPresentation_conj ν.val.measure σ e

theorem isBlockPairLPolynomial_congr {n t : ℕ}
    {ρ ρ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {κ κ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    (a : letI := F.canonicalTopologicalData.topology; ρ.representation.Equiv ρ'.representation)
    (b : letI := F.canonicalTopologicalData.topology; κ.representation.Equiv κ'.representation)
    {P : Polynomial ℂ} :
    IsBlockPairLPolynomial.{uF, uV} F ψ ν ρ κ P ↔
      IsBlockPairLPolynomial.{uF, uV} F ψ ν ρ' κ' P := by
  cases n with
  | zero => exact Iff.rfl
  | succ _ =>
    cases t with
    | zero => exact Iff.rfl
    | succ _ => exact RankinSelberg.IsLanglandsPairLPolynomial.congr_equiv a b

theorem isBlockPairEpsilonFactor_congr {n t : ℕ}
    {ρ ρ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {κ κ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    (a : letI := F.canonicalTopologicalData.topology; ρ.representation.Equiv ρ'.representation)
    (b : letI := F.canonicalTopologicalData.topology; κ.representation.Equiv κ'.representation)
    {ε : ℂˣ × ℤ} :
    IsBlockPairEpsilonFactor.{uF, uV} F ψ ν ρ κ ε ↔
      IsBlockPairEpsilonFactor.{uF, uV} F ψ ν ρ' κ' ε := by
  cases n with
  | zero => exact Iff.rfl
  | succ _ =>
    cases t with
    | zero => exact Iff.rfl
    | succ _ => exact RankinSelberg.IsLanglandsPairEpsilonFactor.congr_equiv a b

theorem isInversionPairFactors_conj (σ : Equiv.Perm (Fin B.length))
    (e : ∀ i, letI := F.canonicalTopologicalData.topology;
      (π' i).representation.Equiv (π i).representation)
    {L : Fin B.length → Fin B.length → Polynomial ℂ} {ε : Fin B.length → Fin B.length → ℂˣ × ℤ} :
    IsInversionPairFactors.{uF, uV} F ψ ν σ π L ε →
      IsInversionPairFactors.{uF, uV} F ψ ν σ π' L ε := by
  intro h ij hij
  obtain ⟨h₁, h₂⟩ := h ij hij
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.generalLinearTopologicalGroup (B.size ij.2)
  let c : (contragredientBlock π ij.2).representation.Equiv
      (contragredientBlock π' ij.2).representation :=
    SmoothRep.equivOfIso (SmoothRep.contragredientIso (SmoothRep.mkIso (e ij.2)))
  exact ⟨(isBlockPairLPolynomial_congr F ψ ν (e ij.1).symm c).mp h₁,
    (isBlockPairEpsilonFactor_congr F ψ ν (e ij.1).symm c).mp h₂⟩

theorem isNormalizedPresentation_conj (σ : Equiv.Perm (Fin B.length))
    (e : ∀ i, letI := F.canonicalTopologicalData.topology;
      (π' i).representation.Equiv (π i).representation)
    {P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)} :
    IsNormalizedPresentation.{uF, uV} F ψ ν σ π P →
      IsNormalizedPresentation.{uF, uV} F ψ ν σ π' (conjFamilyByBlockEquiv e σ P) := by
  let := F.canonicalTopologicalData.topology
  rintro ⟨L, ε, P₀, hL, hP₀, hc⟩
  refine ⟨L, ε, conjFamilyByBlockEquiv e σ P₀, isInversionPairFactors_conj F ψ ν σ e hL,
    isSelfDualUnnormalizedPresentation_conj F ψ ν σ e hP₀, fun s => ?_⟩
  let Φ := inducedBlockMap (fun i => (e i).toIntertwiningMap) s
  let Ψ := inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
    (π' := permutedBlocks σ π') (fun i => (e (σ⁻¹ i)).symm.toIntertwiningMap)
    (permutedParameter σ s)
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  have h := congrArg (fun A => A (Φ f)) (hc s)
  change (normalizingNumerator F.canonicalTopologicalData σ L s * P₀.denAt s) •
      Ψ (P.num s (Φ f)) =
    (P.denAt s * normalizingDenominator F.canonicalTopologicalData σ L ε s) •
      Ψ (P₀.num s (Φ f))
  exact (map_smul Ψ _ _).symm.trans ((congrArg Ψ h).trans (map_smul Ψ _ _))

theorem isNormalizedValue_conj (σ : Equiv.Perm (Fin B.length))
    (e : ∀ i, letI := F.canonicalTopologicalData.topology;
      (π' i).representation.Equiv (π i).representation)
    (s : Fin B.length → ℂ)
    {R : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π)
      (permutedParameter σ s)} :
    letI := F.canonicalTopologicalData.topology
    IsNormalizedValue.{uF, uV} F ψ ν σ π s R →
      IsNormalizedValue.{uF, uV} F ψ ν σ π' s
        ((inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
          (π' := permutedBlocks σ π') (fun i => (e (σ⁻¹ i)).symm.toIntertwiningMap)
          (permutedParameter σ s)).comp
          (R.comp (inducedBlockMap (fun i => (e i).toIntertwiningMap) s))) := by
  let := F.canonicalTopologicalData.topology
  rintro ⟨P, hP, hreg, rfl⟩
  exact ⟨conjFamilyByBlockEquiv e σ P, isNormalizedPresentation_conj F ψ ν σ e hP, hreg,
    (conjFamilyByBlockEquiv_value e σ P s).symm⟩

/-- Naturality of the normalized operators under induced block equivalences. -/
theorem normalizedValue_naturality (σ : Equiv.Perm (Fin B.length))
    (e : ∀ i, letI := F.canonicalTopologicalData.topology;
      (π' i).representation.Equiv (π i).representation)
    (s : Fin B.length → ℂ)
    {R : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π)
      (permutedParameter σ s)}
    {R' : InducedMap F.canonicalTopologicalData B π' s (permutedBlocks σ π')
      (permutedParameter σ s)}
    (hR : IsNormalizedValue.{uF, uV} F ψ ν σ π s R)
    (hR' : IsNormalizedValue.{uF, uV} F ψ ν σ π' s R') (f : induced F.canonicalTopologicalData B π' s) :
    letI := F.canonicalTopologicalData.topology
    R (inducedBlockMap (fun i => (e i).toIntertwiningMap) s f) =
      inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π')
        (π' := permutedBlocks σ π) (fun i => (e (σ⁻¹ i)).toIntertwiningMap)
        (permutedParameter σ s) (R' f) := by
  let := F.canonicalTopologicalData.topology
  have h := IsNormalizedValue.unique (isNormalizedValue_conj F ψ ν σ e s hR) hR'
  rw [← h]
  exact (inducedBlockMap_apply_symm (B := permutedShape B σ) (π' := permutedBlocks σ π')
    (π := permutedBlocks σ π) (fun i => e (σ⁻¹ i)) (permutedParameter σ s) _).symm

end NormalizedTransport

end Langlands.Endoscopy.TwistedGL
