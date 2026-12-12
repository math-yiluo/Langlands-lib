import Langlands.Covering.KazhdanPatterson.KPSphericalAveragingIwahori
import Langlands.Covering.KazhdanPatterson.KPIwahoriLongestIntertwiner

/-! # Spherical averaging in the canonical tame scalar model -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)

local notation "B" => singletons (m + 1)
local notation "K" => D.lift.range
local notation "N₀" => (kpBorelRadical D hn ⊓ K : Subgroup σ.Extension)
local notation "I" => @OpenSubgroup.toSubgroup σ.Extension _ D.topology (kpLiftedUpperIwahori σ D)

include hA hσ hskew in
private theorem eq_of_spherical_scalarValue_eq (Q : KPPrincipalSeriesCharacter σ D ε)
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hQ : Q.IsCanonicalTame σ D c)
    {x y : letI := D.topology; (Q.principalSeries hn).obj}
    (hx : letI := D.topology; x ∈ fixedVectors (Q.principalSeries hn).obj.representation K)
    (hy : letI := D.topology; y ∈ fixedVectors (Q.principalSeries hn).obj.representation K)
    (h : Q.scalarValue hn x 1 = Q.scalarValue hn y 1) : x = y := by
  let : TopologicalSpace σ.Extension := D.topology
  apply Q.eq_of_scalarValue_permutation hA hσ hskew hD hQ
  · exact fun i => hx ⟨i.val, i.property.1⟩
  · exact fun i => hy ⟨i.val, i.property.1⟩
  · intro w
    have hw := permutationSection_mem_range hD w
    simpa only [one_mul] using (Q.scalarValue_mul_of_mem_fixedVectors hn hx 1 hw).trans
      (h.trans (Q.scalarValue_mul_of_mem_fixedVectors hn hy 1 hw).symm)

include hA hσ hskew in
/-- In the canonical tame model, the Iwahori-fixed orbit mean is spherical by the
longest intertwiner. Evaluation at the identity gives its scalar on the spherical line. -/
theorem sphericalAveraging_canonical
    (hunit : ∀ a b : Fˣ, a ∈ FML.unitGroup F → b ∈ FML.unitGroup F → H a b = 1)
    (htest : ∀ (a : Fˣ) (z : ℤ), FML.ord F (a : F) = z → ¬ (n : ℤ) ∣ z →
      ∃ b ∈ FML.unitGroup F, H b a ≠ 1)
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (P : KPPrincipalSeriesCharacter σ D ε) (hP : P.IsCanonicalTame σ D c)
    (hexc : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (μ : @Measure F (borel F)) (hμ : letI := borel F; μ.IsAddHaarMeasure)
    {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F Fin.revPerm)
    (hgK : g ∈ K) (J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hJ : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μ) J) :
    letI := D.topology
    letI : MeasurableSpace N₀ := borel N₀
    ∀ (μN : Measure N₀), μN.IsHaarMeasure → IsProbabilityMeasure μN →
    let E := kpPrincipalSeriesIntertwinerImage hn J
    ∀ (v : E.obj), v ∈ fixedVectors E.obj.representation K →
    ∀ (z : Subgroup.center (leviPreimage B σ)),
      (∀ i j, i < j → LocalField.residueNormalizedAbsoluteValue F
        ((kpTorusCoordinates σ z.val i : F) / (kpTorusCoordinates σ z.val j : F)) ≤ 1) →
    ∀ (ℓ : Module.Dual ℂ E.obj),
      (∫ k : N₀, ℓ (E.obj.representation (k.val * z.val.val) v) ∂μN) =
        ((P.weylTwist hg).centralCharacter z : ℂ) * (kpBorelHalfModulus D hn z.val : ℂ) * ℓ v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear (m + 1) F) := LocalFieldTopology.generalLinear_t2Space F (m + 1)
  let : T2Space σ.Extension := D.t2Space
  let : MeasurableSpace N₀ := borel N₀
  let : BorelSpace N₀ := ⟨rfl⟩
  have hN : IsCompact ((N₀ : Subgroup σ.Extension) : Set σ.Extension) :=
    hD.compact_open.1.inter_left (kpParabolicTriple σ D hn B).closed_U
  let : CompactSpace N₀ := isCompact_iff_compactSpace.mp hN
  intro μN hμN hprob
  dsimp only
  intro v hv z hz ℓ
  let Q := P.weylTwist hg
  let V := (P.principalSeries hn).obj
  let W := (Q.principalSeries hn).obj
  let E := (kpPrincipalSeriesIntertwinerImage hn J).obj
  let ρ := E.representation
  let j : ρ.IntertwiningMap W.representation := SmoothRep.hom (W.subtype J.range)
  let w := Compact.orbitMean (ρ.comp (N₀).subtype) (ρ z.val.val v)
  let a := (Q.centralCharacter z : ℂ) * (kpBorelHalfModulus D hn z.val : ℂ)
  have hmap (k : σ.Extension) (u : E) : j (ρ k u) = W.representation k (j u) :=
    j.isIntertwining _ _ k u
  have hIw : w ∈ fixedVectors ρ I :=
    orbitMean_integralBorelRadical_mem_fixedVectors hD ρ z hz E.isSmooth hv
  have hI : j w ∈ fixedVectors W.representation I := fun k =>
    (hmap k.val w).symm.trans (congrArg j (hIw k))
  have hK : j w ∈ fixedVectors W.representation K := by
    obtain ⟨f, hf⟩ : ∃ f : V, J f = j w := w.property
    let A := Compact.averageMap V.representation V.isSmooth (kpLiftedUpperIwahori σ D)
      (isCompact_kpLiftedUpperIwahori hD)
    let C := Compact.averageMap W.representation W.isSmooth (kpLiftedUpperIwahori σ D)
      (isCompact_kpLiftedUpperIwahori hD)
    have hAI : A f ∈ fixedVectors V.representation I :=
      Compact.averageMap_mem_fixedVectors _ _ _ _ f
    have hCW : C (j w) = j w := Compact.averageMap_id _ _ _ _ (j w) hI
    have hJf : J (A f) = C (J f) := LinearMap.congr_fun
      (Compact.averageMap_commute V.representation W.representation V.isSmooth W.isSmooth
        (kpLiftedUpperIwahori σ D) (isCompact_kpLiftedUpperIwahori hD) J) f
    rw [hf, hCW] at hJf
    rw [← hJf]
    exact P.longestIntertwiner_mem_fixedVectors hA hσ hskew hunit htest hD hP hexc hπ μ hμ
      hg hgK J hJ (A f) hAI
  have hloc (u : E) : IsLocallyConstant (fun k : N₀ => (ρ.comp (N₀).subtype) k u) :=
    (Hecke.orbitMap_locallyConstant ρ (E.isSmooth u)).comp_continuous continuous_subtype_val
  let ev : Module.Dual ℂ W :=
    { toFun := fun f => Q.scalarValue hn f 1
      map_add' f f' := congrFun (Q.scalarValue_add hn f f') 1
      map_smul' t f := congrFun (Q.scalarValue_smul hn t f) 1 }
  have hEv : ev (j w) = a * ev (j v) := by
    have hInt := integral_apply_eq_apply_orbitMean (ρ.comp (N₀).subtype) hloc
      μN (ρ z.val.val v) (ev.comp j.toLinearMap)
    change (∫ k : N₀, ev (j (ρ k.val (ρ z.val.val v))) ∂μN) = ev (j w) at hInt
    rw [← hInt]
    have hk (k : N₀) : ev (j (ρ k.val (ρ z.val.val v))) = a * ev (j v) := by
      let z₀ : Q.subgroup := ⟨z.val, Q.maximal.center_le z.property⟩
      change Q.scalarValue hn (j (ρ k.val (ρ z.val.val v))) 1 = _
      rw [← Module.End.mul_apply, ← map_mul, hmap, Q.scalarValue_action hn, one_mul,
        Q.scalarValue_radical_mul hn (j v) k.property.1,
        ← mul_one z.val.val, Q.scalarValue_mul_of_rank hn (j v) z₀ 1]
      change (kpBorelHalfModulus D hn z.val : ℂ) * (Q.centralCharacter z : ℂ) *
        Q.scalarValue hn (j v) 1 = _
      exact congrArg (· * Q.scalarValue hn (j v) 1) (mul_comm _ _)
    simp [hk]
  have hvK : j v ∈ fixedVectors W.representation K := fun k =>
    (hmap k.val v).symm.trans (congrArg j (hv k))
  have hw : w = a • v := by
    apply W.subtype_injective J.range
    change j w = j (a • v)
    rw [map_smul]
    apply eq_of_spherical_scalarValue_eq hA hσ hskew Q hD (hP.weylTwist hg hgK) hK
      (Submodule.smul_mem _ a hvK)
    rw [Q.scalarValue_smul, Pi.smul_apply, smul_eq_mul]
    exact hEv
  simp_rw [map_mul, Module.End.mul_apply]
  change (∫ k : N₀, ℓ ((ρ.comp (N₀).subtype) k (ρ z.val.val v)) ∂μN) = a * ℓ v
  rw [integral_apply_eq_apply_orbitMean _ hloc, show Compact.orbitMean _ _ = w from rfl, hw]
  simp only [map_smul, smul_eq_mul]

end Langlands.KazhdanPatterson
