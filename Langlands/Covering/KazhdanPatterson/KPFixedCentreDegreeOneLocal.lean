import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeakExistence
import Langlands.Covering.KazhdanPatterson.KPDegreeOneLiftExistence
import Langlands.BaseChange.SigmaInducedIntertwiner
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # The finite local targets for the degree-one cover -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open NormalizedTwoCocycle.Extension (inl projection)
open Classification (HasScalarCharacter)
attribute [local instance] trivialCoefficientAction

section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Admissibility follows from the blocks even if the product is reducible. -/
theorem IsKPMeticRepresentation.isAdmissible {n : ℕ} {π : Representation ℂ (GeneralLinear r F) W}
    (h : IsKPMeticRepresentation n π) : IsAdmissible π := by
  obtain ⟨B,V,_,_,ρ,ω,hρ,⟨E⟩⟩ := h
  exact isAdmissible_of_equiv E.symm (BaseChange.isAdmissible_normalizedProductInduced B ρ
    fun i => (hρ i).2.1.isAdmissible)

/-- In degree one use the original space with action through projection. -/
def kpDegreeOnePullback (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
    (π : Representation ℂ (GeneralLinear r F) W) : Representation ℂ G.Extension W :=
  π.comp (projection G)

/-- The projection gives the character identity and the prescribed central
character for every irreducible admissible representation in degree one. -/
theorem kpDegreeOnePullback_lift [CharZero F] (hn : ((1 : ℕ) : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity 1 F, a ^ 1 = 1) (H : Fˣ →* Fˣ →* rootsOfUnity 1 F)
    (c : ℤ) (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F)) :
    let G := K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
      (ω : Fˣ →* ℂˣ) (ωt : Subgroup.center G.Extension →* ℂˣ),
    (∀ z : Fˣ, ωt ⟨scalarPowerLift G 1 z, scalarPowerLift_mem_center G 1 hA z⟩ = ω z) →
    ∀ (π : Representation ℂ (GeneralLinear r F) W), π.IsIrreducible → IsAdmissible π →
      HasScalarCharacter π GeneralLinear.scalar ω →
      IsKPCharacterLiftWithCentre hn K H c D ε ωt (kpDegreeOnePullback G π) π := by
  classical
  intro G D ε ω ωt hcomp π hi hπ hact
  let : TopologicalSpace G.Extension := D.topology
  let : IsTopologicalGroup G.Extension := D.isTopologicalGroup
  let e := orderOneCoverEquiv G D
  have hadm := isAdmissible_comp_continuousMulEquiv π e hπ
  have hirr := (isIrreducible_comp_continuousMulEquiv_iff π e).mpr hi
  constructor
  · intro z v
    have hz := G.right_mem_center z.property
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨a, ha⟩ := hz
    have he : (⟨scalarPowerLift G 1 a, scalarPowerLift_mem_center G 1 hA a⟩ :
        Subgroup.center G.Extension) = z := by
      apply Subtype.ext
      apply e.injective
      change projection G (scalarPowerLift G 1 a) = projection G z.val
      rw [projection_scalarPowerLift, pow_one]
      exact ha
    change π (projection G z.val) v = (ωt z : ℂ) • v
    rw [← he, hcomp]
    change π (projection G (scalarPowerLift G 1 a)) v = _
    rw [projection_scalarPowerLift, pow_one]
    exact hact a v
  · let : T2Space F := LocalFieldTopology.t2Space F
    let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
    let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    let : TotallyDisconnectedSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    let : T2Space G.Extension := D.t2Space
    let : LocallyCompactSpace G.Extension := D.locallyCompactSpace
    let : TotallyDisconnectedSpace G.Extension := D.totallyDisconnectedSpace
    have hg := GenuineSmoothRep.property_of_subsingleton (inl G) ε
      (SmoothRep.of (π.comp e.toMonoidHom) hadm.1)
    refine ⟨hirr, hg, hi, hadm, hπ, ?_⟩
    intro x hx
    have hrx : JacquetLanglands.IsRegularSemisimple x := by simpa only [pow_one] using hx
    obtain ⟨a, ha⟩ := BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero F r π
      hπ hi x hrx
    refine ⟨a, fun _ => a, ?_, ?_, ?_⟩
    · apply JacquetLanglands.HasCharacterValue.comp_equiv e
      change JacquetLanglands.HasCharacterValue π hπ
        (projection G (kpTwistedStarMap hn K H c x)) a
      rw [projection_kpTwistedStarMap, pow_one]
      exact ha
    · intro t ht
      have he : t = x := by simpa only [pow_one] using ht
      exact he.symm ▸ ha
    · rw [finsum_cond_eq_sum_of_cond_iff _ (t := {x}) (fun {_} _ => by simp),
        Finset.sum_singleton, kpCharacterLiftConstant_one]
      have hrati : kpTwistedStarLiftRatio hn K H c x x = 1 := Subsingleton.elim _ _
      simp only [pow_one, hrati, map_one, Units.val_one, mul_one, Complex.ofReal_one,
        inv_one, one_mul]

end Local

namespace KPTraceCoverData
open _root_.MeasureTheory Global NumberField IsDedekindDomain Automorphic KTheory
open GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r : ℕ} {hζ : (primitiveRoots 1 K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "P" => HeightOneSpectrum (𝓞 K)
local notation "F" => fun v : P => (HeightOneSpectrum.adicAbv K v).Completion
local notation "T" => fun v : P => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
    (e : ∀ v : HeightOneSpectrum (𝓞 K), FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) = algebraMap K ((HeightOneSpectrum.adicAbv K v).Completion) x)
    (S : CuspidalOperatorRealization K r) (hω : S.HasCentralCharacter ω)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val ω Ω)

include he heK hω hΩ in
/-- The global compatibility condition gives exactly the scalar action of
the projected model at each finite place, for any choice of splitting. -/
theorem degreeOneTarget (v : P) (D : LocalSplitData (projection ((T) v)))
    {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear (r+1) ((F) v)) W)
    (ht : IsCuspidalRealizationLocalComponent S v (π.comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)))
    (hi : π.IsIrreducible) (ha : IsAdmissible π) :
    C.IsFixedCentreTarget v e S D Ω (kpDegreeOnePullback ((T) v) π) π := by
  have : CharZero ((F) v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨χ,hχ⟩ := JacquetLanglands.exists_hasScalarCharacter_generalLinear π ha hi
  refine ⟨ht,kpDegreeOnePullback_lift (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ) D
    (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property) χ
    (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω) ?_ π hi ha hχ⟩
  intro z
  exact (hΩ.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v z
    (scalarPowerLift_mem_center ((T) v) 1 (kpFinitePlace_rootsOfUnity_pow v) z)).trans
    (ht.scalar_eq_place v hω hχ (he v) (heK v) z).symm

include he heK hω hΩ in
/-- All finite targets exist in covering degree one from the local witnesses. -/
theorem finiteCharacterLifts_degreeOne (hm : ∀ v, IsKPIrreducibleMeticLocalComponent 1 S v (e v)) :
    C.HasFiniteCharacterLifts e S Ω := by
  intro v
  obtain ⟨W,_,_,π,hπ,hmet,hi⟩ := hm v
  obtain ⟨D⟩ := C.exists_twistedSplitting v
  exact ⟨D,W,_,_,W,_,_,kpDegreeOnePullback ((T) v) π,π,
    C.degreeOneTarget e he heK S hω hΩ v D π hπ hi hmet.isAdmissible⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
