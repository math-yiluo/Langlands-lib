import Langlands.Covering.KazhdanPatterson.KPFixedCentreMatchedWindows
import Langlands.Covering.KazhdanPatterson.KPFixedCentreDetectingWeak
import Langlands.Covering.KazhdanPatterson.KPFixedCentreMatching
import Langlands.Covering.KazhdanPatterson.KPLiftCentralCharacters

/-! # Cuspidal local targets and orbital detection in the adelic coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option Elab.async false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl projection)
open JacquetLanglands BaseChange KTheory Global
open scoped NNReal Classical

theorem IsKPInverseCoefficient.comp {A G H : Type} [AddCommGroup A] [Module ℂ A]
    [Group G] [Group H] {π : Representation ℂ G A} {u : G → ℂ}
    (h : IsKPInverseCoefficient π u) (j : H ≃* G) :
    IsKPInverseCoefficient (π.comp j.toMonoidHom) (u ∘ j) := by
  obtain ⟨v,L,hv⟩ := h
  refine ⟨v,L,fun x => ?_⟩
  change u (j x) = L (π (j (x⁻¹)) v)
  rw [map_inv, hv]

namespace KPTraceCoverData
set_option maxRecDepth 7000
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "B" => ((D).localCocycle (.inl v)).Extension
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "W" => (T).Extension
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
open kpTraceCentreCoordinates
open TraceFormula AdelicBlockDeterminantCharacter
local notation "ξ" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r)
  (kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom) w
local notation "η" => fun Ω => kpTraceCoverRestriction D Ω w
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance : MeasurableSpace G := borel _
private local instance : BorelSpace G := ⟨rfl⟩

open GeneralLinear.Iwasawa Classification
open private map_inl from Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v

variable [CompactSpace (AdeleQuotient K)]

/-- A supercuspidal source component and a quasicuspidal character lift with
prescribed central character in the twisted coordinates at the same place. -/
def HasCuspidalTarget (e : FiniteCompletion K v ≃+* F) (R : CuspidalOperatorRealization K r)
    (Ω : Z →* ℂˣ) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℂ A) (π : Representation ℂ G A)
    (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (ρ : Representation ℂ W U)
    (S : LocalSplitData (projection T)),
    IsCuspidalRealizationLocalComponent R v (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) ∧
    IsKPCharacterLiftWithCentre hn κ H c S εᵥ (Ωᵥ Ω) ρ π ∧
    GeneralLinear.IsSupercuspidal π ∧ IsKPQuasicuspidal T S hn ρ

/-- The covered central average in adelic coordinates is an inverse coefficient
of the transported lift. Any consequence of this fact may be retained in the pair. -/
theorem detectingLocalPairWith_of_cuspidal {e : FiniteCompletion K v ≃+* F}
    {R : CuspidalOperatorRealization K r} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ}
    {A U : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ G A} {ρ : Representation ℂ W U} {S : LocalSplitData (projection T)}
    (ht : IsCuspidalRealizationLocalComponent R v (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)))
    (hL : IsKPCharacterLiftWithCentre hn κ H c S εᵥ (Ωᵥ Ω) ρ π)
    (hsc : GeneralLinear.IsSupercuspidal π) (hqc : IsKPQuasicuspidal T S hn ρ)
    (he : Continuous e.symm)
    (heK : ∀ a : K, e (algebraMap K (FiniteCompletion K v) a) = algebraMap K F a)
    (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R) (hχ : R.HasCentralCharacter χ)
    (hΩ : Compat χ Ω) {b : Global.FinitePlace K} (hb : b ≠ v)
    {Q : (B → ℂ) → Prop}
    (hq : ∀ g, IsKPInverseCoefficient (ρ.comp (C.traceLocalEquiv v).symm.toMonoidHom) g → Q g) :
    C.HasDetectingLocalPairWith v v b χ Ω π hsc.1 Q := by
  have hi := hL.2.2.2.1
  obtain ⟨ω,hω⟩ := JacquetLanglands.exists_hasScalarCharacter_generalLinear π hsc.1 hi
  have hpos := centralIdeleCharacter_positive_of_splitCentre hχ hR
  have hc (a : Fˣ) : ((ξ) χ) (scalarCenterContinuousEquiv (Nat.succ_pos r) a) = ω a :=
    (linearRestriction_scalar (r := r) v hpos a).trans (ht.scalar_eq_place v hχ hω he heK a).symm
  have hπ : HasCentralCharacterRep π ((ξ) χ) := by
    intro z u
    obtain ⟨a,rfl⟩ := (scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)).surjective z
    exact (hω a u).trans (congrArg (fun z : ℂˣ => (z : ℂ) • u) (hc a).symm)
  have hu (z) : ‖(((ξ) χ) z : ℂ)‖ = 1 := by
    obtain ⟨a,rfl⟩ := (scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)).surjective z
    exact (congrArg (fun z : ℂˣ => ‖(z : ℂ)‖)
      ((hc a).trans (ht.scalar_eq_place v hχ hω he heK a))).trans (hΩ.1 _)
  have hu' (z) : ‖(Ωᵥ Ω z : ℂ)‖ = 1 := hΩ.2.2.1 _
  have hp (a : Fˣ) : Ωᵥ Ω ⟨scalarPowerLift T n a,
      scalarPowerLift_mem_center T n (kpFinitePlace_rootsOfUnity_pow v) a⟩ = ω a :=
    (hΩ.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v a
      (scalarPowerLift_mem_center T n (kpFinitePlace_rootsOfUnity_pow v) a)).trans
      (ht.scalar_eq_place v hχ hω he heK a).symm
  have htr (z : rootsOfUnity n F) : ω z = 1 :=
    eq_one_of_scalarPowerLift_compatibility T (kpFinitePlace_rootsOfUnity_pow v) hp z.val z.property
  intro _ _ _ _ m p hm hp'
  let := S.topology
  have := S.isTopologicalGroup
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  have := S.t2Space
  have := S.locallyCompactSpace
  have hclosed : IsClosed (Subgroup.center W : Set W) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center W) := hclosed.locallyCompactSpace
  let : MeasurableSpace (Subgroup.center W) := borel _
  have : BorelSpace (Subgroup.center W) := ⟨rfl⟩
  let ν : Measure (Subgroup.center W) := Measure.haar
  have : ν.IsHaarMeasure := by unfold ν; infer_instance
  let α : Measure G := Measure.haar
  have hα : α.IsHaarMeasure := by unfold α; infer_instance
  have hd (x y : Fin (r+1) → Fˣ) : (T) (diagonalUnits x,diagonalUnits y) = torusPairing H c x y := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v x y
  obtain ⟨l,y,htrace,hinv,hl,hy,hk,hs,hg,hmatch⟩ := hL.exists_selectingWindowPair
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (Nat.succ_pos r) (Or.inr rfl) hd
    hω htr hπ hu hu' hsc hqc α m ν
  obtain ⟨_,_,_,h₂,hcount,hlc,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have : T2Space B := h₂ w
  have : SecondCountableTopology B := hcount w
  have : LocallyCompactSpace B := hlc w
  have hj : IsHomeomorph j := C.isHomeomorph_twisted v S
  obtain ⟨d,_,hscale⟩ := exists_kpTrace_cover_rescaling j hj p ν
  have hη : ((η) Ω).comp (Subgroup.centerCongr (j).symm).toMonoidHom = Ωᵥ Ω :=
    MonoidHom.ext (fun z => C.coverRestriction_local v z)
  have hj' : Continuous (j).symm := ((Equiv.isHomeomorph_iff (j).toEquiv).mp hj).2
  let e' : B ≃ₜ W := { (j).toEquiv with continuous_toFun := hj.continuous, continuous_invFun := hj' }
  refine ⟨α,hα,l,(d : ℂ) • (y ∘ j),?_,htrace,⟨l.continuous,l.hasCompactSupport,
    continuous_const.smul (hy.continuous.comp hj.continuous),
    (hk.comp_homeomorph e').comp_left (mul_zero (d : ℂ)),?_⟩,
    (hy.comp_continuous hj.continuous).comp (fun x => (d : ℂ) * x),?_,
    fun hv => (hv rfl).elim,fun hv => (hb hv.symm).elim⟩
  · apply hq
    rw [hscale _ _ hη y]
    exact hinv.comp j
  · intro a x
    have he' : j (inl ((D).localCocycle w) a) = inl T (kpFinitePlaceCoefficientEquiv hζ v a) :=
      map_inl C v a
    have hε : (εᵥ).val (kpFinitePlaceCoefficientEquiv hζ v a) = C.ε.val a := by
      simp only [kpFinitePlaceCoefficientCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul, he', hg, hε,
      MonoidHom.inv_apply]
    rw [mul_left_comm]
  · intro _
    refine ⟨?_,fun I hI μ hμ => (hl I hI μ hμ).2,S,(d : ℂ) • y,rfl,?_⟩
    · rw [hscale _ _ hη y]
      intro x hx
      have he' : (centerAverage ν (Ωᵥ Ω) y ∘ j) ∘ (j).symm = centerAverage ν (Ωᵥ Ω) y := by
        funext z
        simp only [Function.comp_apply, MulEquiv.apply_symm_apply]
      rw [he']
      exact hmatch x hx
    · intro I hI N hm' hi' vol hvol x z
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hs I hI N hm' hi' vol hvol, mul_zero]

/-- The local cuspidal pair supplies the orbital witness for any distinct
auxiliary place. The ordinary trace is measured before central averaging. -/
theorem HasCuspidalTarget.orbitalCuspWitness {e : FiniteCompletion K v ≃+* F}
    {R : CuspidalOperatorRealization K r} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ}
    (h : C.HasCuspidalTarget v e R Ω) (he : Continuous e.symm)
    (heK : ∀ a : K, e (algebraMap K (FiniteCompletion K v) a) = algebraMap K F a)
    (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R) (hχ : R.HasCentralCharacter χ)
    (hΩ : Compat χ Ω) {b : Global.FinitePlace K} (hb : b ≠ v) : C.HasOrbitalCuspWitness v b e R χ Ω := by
  obtain ⟨A,_,_,π,U,_,_,ρ,S,ht,hL,hsc,hqc⟩ := h
  have hi := hL.2.2.2.1
  refine ⟨hb,A,_,_,π,hsc.1,ht,hi,?_⟩
  exact HasDetectingLocalPairWith.forget C v (Q := fun _ => True)
    (C.detectingLocalPairWith_of_cuspidal v (e := e) (π := π) (S := S) (ρ := ρ)
      ht hL hsc hqc he heK hR hχ hΩ hb (fun _ _ => trivial))

end KPTraceCoverData
end Langlands.KazhdanPatterson
