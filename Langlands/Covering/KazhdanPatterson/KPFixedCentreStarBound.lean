import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticWeak
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorTests

/-! # Elliptic character values and an orthogonality condition -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option Elab.async false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open JacquetLanglands BaseChange KTheory Global
open scoped Classical _root_.InnerProductSpace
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
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "W" => (T).Extension
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance : MeasurableSpace G := borel _
private local instance : BorelSpace G := ⟨rfl⟩
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
local notation "P" => Global.FinitePlace K
local notation "Ell" => fun w => IsKPFinitePlaceEllipticComponent hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property

variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  {J : Submodule ℂ (Lp ℂ 2 δ)}

/-- A lift to any essentially square-integrable ordinary representation
implies character nonvanishing at the normalized star of an elliptic power. -/
theorem star_of_elliptic (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (hj : IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val J) (hz : HasKPCentralAction δ hδ Ω J)
    (he : (Ell) v δ hδ J) : C.HasEllipticStarComponent v Ω hδ J := by
  obtain ⟨U,V,_,_,_,_,ρ,τ,his,⟨S,_,hl⟩,hsq⟩ := he
  let := S.topology
  have := S.isTopologicalGroup
  have := S.t2Space
  have := S.locallyCompactSpace
  have := S.totallyDisconnectedSpace
  let : MeasurableSpace W := borel _
  have : BorelSpace W := ⟨rfl⟩
  let ν : Measure W := Measure.haar
  have hν : ν.IsHaarMeasure := by unfold ν; infer_instance
  have ha : IsAdmissible ρ := hl.2.2.2.choose
  have hc := hz.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v his hl.1
  obtain ⟨hunit,hgen⟩ := kpTraceIsotypic C v hj ρ his hl.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := LocalFieldTopology.t2Space F
  let := Fintype.ofFinite (rootsOfUnity n F)
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  let : MeasurableSpace (Subgroup.center W) := borel _
  have hzB : BorelSpace (Subgroup.center W) := ⟨rfl⟩
  let ω := kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω
  have hu' (z) : ‖(ω z : ℂ)‖ = 1 := hu ⟨_, kpFinitePlaceTwistedAdelicEmbedding_mem_center
    hζ c C.hc C.ρ C.hJ C.s C.hs v z⟩
  obtain ⟨μ,hμ,_,_,hall⟩ := @exists_kpEllipticIndicatorPair F _ _ _ _ _ (r+1) n _ _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) hn
    (kpFinitePlace_rootsOfUnity_pow v) H (Or.inr rfl) (Nat.succ_pos r) c (C.hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    S _ _ (borel (Subgroup.center W)) hzB (Measure.haar : Measure Fˣ) _ ν hν εᵥ
  obtain ⟨l,f,_,hf,_,_,he,hh⟩ := hall ω hu' (I := Unit) (fun _ => ρ) (fun _ => τ)
    (fun _ => ha) (fun _ => hsq.isAdmissible) (fun _ => ⟨hc,hl⟩) (fun _ => hsq) () Set.univ
    ⟨{()},fun _ _ => ⟨(),Finset.mem_singleton_self _,⟨Representation.Equiv.refl _⟩⟩⟩
  have hne : Character.distribution ν ρ ha f ≠ 0 := by
    refine (he ()).trans_ne (mul_ne_zero (kpTraceTransferFactor_ne_zero («F» := F) (n := n) (r+1) c)
      ((hh () (Set.mem_univ _)).trans_ne ?_))
    rw [ite_eq_left ⟨Representation.Equiv.refl _⟩]
    exact one_ne_zero
  refine ⟨S,U,_,_,ρ,⟨ha,hl.1,his,hunit,hc,hgen⟩,?_⟩
  exact @hasKPEllipticStarValue_of_trace F _ _ _ _ _ (r+1) n _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) hn (kpFinitePlace_rootsOfUnity_pow v)
    H (Or.inr rfl) (Nat.succ_pos r) c (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    S ν hν εᵥ U _ _ ρ ha hl.1 hgen f hf hne

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (R : CuspidalOperatorRealization K r)

/-- Lifting at a discrete series place supplies the square-integrable
ordinary witness required by the elliptic component condition. -/
theorem elliptic_of_auxiliary_lift (hd : HasKPAuxiliaryDiscreteSeries v (e v) R)
    (hl : IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e δ hδ R J) :
    (Ell) v δ hδ J := by
  obtain ⟨U,V,_,_,_,_,ρ,τ,his,ht,h⟩ := hl
  refine ⟨U,V,_,_,_,_,ρ,τ,his,h,?_⟩
  obtain ⟨_,_,h⟩ := h
  obtain ⟨A,_,_,π,hπ,hi,hsq⟩ := hd
  obtain ⟨i⟩ := hπ.nonempty_equiv (e v) ht hi h.2.2.1
  exact (isEssentiallySquareIntegrable_iff_of_equiv i).mp hsq

/-- Exclude orthogonal pairs of weak lifts with nonzero star values at
`b`, the first lifting at `a` and the second elliptic there. -/
def HasStarMultiplicityBound (Ω : Z →* ℂˣ) (a b : P) : Prop :=
  ∀ J J' : Submodule ℂ (Lp ℂ 2 δ),
    C.IsWeakLiftWithEllipticValues hδ e R Ω a {b} J →
    C.IsWeakFixedCentreLift e R hδ Ω J' → (Ell) a δ hδ J' →
    C.HasEllipticStarComponent b Ω hδ J' → ¬ J ⟂ J'

/-- In a single orthogonal family it suffices to compare two indices. -/
theorem HasStarMultiplicityBound.eq {a b : P}
    (hb : C.HasStarMultiplicityBound hδ e R Ω a b)
    {X : Set (Submodule ℂ (Lp ℂ 2 δ))} (hx : IsKPSectorExpansion hδ C.ε.val Ω X)
    (i j : X) (hi : C.IsWeakLiftWithEllipticValues hδ e R Ω a {b} i.val)
    (hj : C.IsWeakFixedCentreLift e R hδ Ω j.val) (he : (Ell) a δ hδ j.val)
    (hs : C.HasEllipticStarComponent b Ω hδ j.val) : i = j := by
  apply Subtype.ext
  by_contra hne
  exact hb i.val j.val hi hj he hs (hx.2.1 i.property j.property hne)

end Langlands.KazhdanPatterson.KPTraceCoverData
