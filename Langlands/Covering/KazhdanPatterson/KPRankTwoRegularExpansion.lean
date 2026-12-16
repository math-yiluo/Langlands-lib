import Langlands.Covering.KazhdanPatterson.KPRankTwoUnitarySums
import Langlands.Global.AdelicEisensteinFamilyJointContinuity
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyProof
import Langlands.Global.AdelicWavePacketConvolutionReduction
import Langlands.Global.AdelicSquareIntegrableEisensteinStandardization

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
local notation "H" => AdelicGroupPoints F G
open scoped Classical
variable (fam : StandardParabolicFamily F G) (I : Langlands.Global.StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
local notation "Λ" => ComplexCharacterParameter F (fam.P I)
local notation "im" => imaginaryParameter F (fam.P I)

/-- A finite minimal Eisenstein expansion valid on nonempty open subsets
arbitrarily far into the regular chamber. The parameter coordinates can be
chosen independently of the expansion. -/
def RegularExpansion {m : ℕ} (v : Fin m → H → ℂ) (b : Fin m → Λ → ℂ) (B : Λ → H → ℂ) : Prop :=
  I.val = ∅ ∧ (∀ j, IsMeromorphicInCoordinatesOn (b j) univ) ∧
  ∃ D : Set Λ, range im ⊆ D ∧
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => B lam g) D) ∧
    ∀ (R : ℝ) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] Λ), ∃ U : Set (Fin n → ℂ),
      IsOpen U ∧ U.Nonempty ∧ ∀ s ∈ U, r.IsRegularParameter hA hT R (e s) ∧
        ∀ g, B (e s) g = ∑ j, b j (e s) * hK.eisensteinSeries (v j) (e s) g

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
variable {fam I hK r hA hT} {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
  {hs : SmoothOfRelativeDimension d G.X.hom}
local notation "induced[" h "]" => IsSquareIntegrableInducedForm _ (IsIwasawaCompact.isCompact h)
  rho hs (adelicDifferentialCommutator_of_smooth F G hs) (fam.p I) (fam.iU I) (fam.l I)

/-- Transfer the normalized exponent condition from single series to a family. -/
theorem RegularExpansion.unitary {m : ℕ} {v : Fin m → H → ℂ} {b : Fin m → Λ → ℂ} {B : Λ → H → ℂ}
    (h : RegularExpansion fam I hK r hA hT v b B)
    (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho) (hv : ∀ j, induced[hK] (v j))
    (x : RealCharacterParameter F (fam.P I))
    (hu : ∀ j (E : Λ → H → ℂ), MinimalContinuation fam I hK r hA hT (v j) E →
      UnitaryFunction fam (E (im x))) : UnitaryFunction fam (B (im x)) := by
  obtain ⟨hI, hb, D, hD, hm, hreg⟩ := h
  have ht := fun j => exists_imaginary_eisensteinContinuation r hA hT hK
    eisensteinMeromorphicContinuation eisensteinImaginaryAxisHolomorphy eisensteinAbsoluteConvergence
    fam.connectedReductive (fam.isUnipotentRadical I) rho hs (adelicDifferentialCommutator_of_smooth F G hs)
    hk hr (v j) (hv j)
  choose E D' hd he R hR using ht
  have hE (j) := hu j (E j) ⟨hI, D' j, hd j, he j, R j, hR j⟩
  have hfin : FiniteDimensional ℂ Λ := (hm 1).1
  let e := (Module.finBasis ℂ Λ).equivFun.symm
  obtain ⟨R₀, hR₀⟩ := (finite_range R).bddAbove
  obtain ⟨U, hU, hne, hEq⟩ := hreg R₀ _ e
  have hsum : B (im x) = fun g => ∑ j, b j (im x) * E j (im x) g := by
    funext g
    refine eqOn_meromorphic_sum_of_eqOn_open e (hm g) (fun j => he j g) hb hU hne ?_
      ⟨hD ⟨x, rfl⟩, mem_iInter.mpr (fun j => hd j ⟨x, rfl⟩)⟩
    intro s hsu
    obtain ⟨hreg', hEq'⟩ := hEq s hsu.1
    rw [hEq' g]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hR j (e s) (fun a ha => (hR₀ (mem_range_self j)).trans_lt (hreg' a ha))]
  rw [hsum]
  exact UnitaryFunction.sum (fun j => b j (im x)) hE

/-- Individual continuations at a compact with maximal Levi intersections. -/
theorem MinimalContinuation.unitary_of_levi {v : H → ℂ} {E : Λ → H → ℂ}
    (h : MinimalContinuation fam I hK r hA hT v E)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hk : IsMaximalCompactSubgroup F G K)
    (hKM : ∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (K.comap (AdelicGroupPoints.map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom))
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hv : induced[hK] v)
    (x : RealCharacterParameter F (fam.P I)) : UnitaryFunction fam (E (im x)) := by
  refine ⟨?_, ?_, h.unitaryTerms hKmin hk hKM hr hv x⟩
  · obtain ⟨-, D, hD, he, hreg⟩ := h
    have := finiteDimensional_complexCharacterParameter r fam.connectedReductive
    have : FiniteDimensional ℝ (RealCharacterParameter F (fam.P I)) :=
      ImaginaryAxis.finiteDimensional_real («X» := rationalCharacters (fam.P I))
    let e := (Module.finBasis ℝ (RealCharacterParameter F (fam.P I))).equivFun.symm
    have hc := continuous_eisensteinContinuation_imaginary r hA hT hK eisensteinMeromorphicContinuation
      fam.connectedReductive (fam.isUnipotentRadical I) rho hN hr hs (adelicDifferentialCommutator_of_smooth F G hs)
      hk hv.1 he hreg hD e
    simpa only [Function.comp_def, id_eq, LinearEquiv.apply_symm_apply] using
      hc.comp ((continuous_const (y := e.symm x)).prodMk (continuous_id (X := H)))
  · obtain ⟨-, D, hD, he, hreg⟩ := h
    exact eisensteinContinuation_leftRationalInvariant hK hv.1.1 (fam.isUnipotentRadical I)
      r hA hT fam.connectedReductive he hreg (hD ⟨_, rfl⟩)

/-- Changing only the compact subgroup keeps the same standard family, so
all the constant term predicates live on the original parabolics. -/
theorem MinimalContinuation.unitary {φ : H → ℂ} {E : Λ → H → ℂ}
    (h : MinimalContinuation fam I hK r hA hT φ E)
    (hk : IsMaximalCompactSubgroup F G K)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hφ : induced[hK] φ)
    (x : RealCharacterParameter F (fam.P I)) : UnitaryFunction fam (E (im x)) := by
  let hBT := Langlands.Geometry.Building.bruhatTitsAvailabilityReduction
    Langlands.Geometry.Building.groupAxiomsExistence
  obtain ⟨L, hl, h₀, hlm⟩ := fam.exists_goodCompact hBT
  let hL := fam.isIwasawaCompact_of_minimal h₀ I
  obtain ⟨t, ht⟩ := InfiniteAdelicGroupPoints.infiniteAdelicMaximalCompactConjugacy F G
    (K.comap (ofInfinite F G).toMonoidHom) (L.comap (ofInfinite F G).toMonoidHom) fam.connectedReductive
    hk.isMaximalCompact_comap_ofInfinite hl.isMaximalCompact_comap_ofInfinite
  let hc := adelicDifferentialCommutator_of_smooth F G hs
  obtain ⟨m, v, ell, hv, htwist⟩ := fam.squareIntegrableCompactTwistComparison I K L hK hL
    hk hl t ht rho hs hc φ hφ
  let z := ofInfinite F G t
  let b (j : Fin m) (lam : Λ) := Complex.exp (ell j lam)
  let B (lam : Λ) (g : H) := E lam (g * z)
  suffices hB : RegularExpansion fam I hL r hA hT v b B by
    have hb := hB.unitary hl hr hv x (fun j E' hE' => hE'.unitary_of_levi
      (fam.isIwasawaCompact_of_minimal h₀ _) hl hlm hN hr (hv j) x)
    simpa only [B, inv_mul_cancel_right] using hb.right z⁻¹
  obtain ⟨hI, D, hD, he, R₀, heq⟩ := h
  have hfin : FiniteDimensional ℂ Λ := (he 1).1
  refine ⟨hI, ?_, D, hD, fun g => he (g * z), ?_⟩
  · intro j
    apply isMeromorphicInCoordinatesOn_univ
    intro n e
    exact Complex.differentiable_exp.comp
      (LinearMap.toContinuousLinearMap ((ell j).comp e.toLinearMap)).differentiable
  intro R n e
  have hconv (j : Fin m) := eisensteinAbsoluteConvergence F G (fam.P I) (fam.M I) (fam.U I)
    (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r hA hT fam.connectedReductive
    (fam.isUnipotentRadical I) L hL rho hs hc (v j) hl hr (hv j).1
  choose Rj hRj using hconv
  obtain ⟨R₁, hR₁⟩ := (finite_range Rj).bddAbove
  let M := max (max R R₀) R₁
  refine ⟨{s | r.IsRegularParameter hA hT M (e s)},
    Langlands.Global.isOpen_setOf_isRegularParameter r hA hT fam.connectedReductive M e, ?_, ?_⟩
  · obtain ⟨lam, hlam⟩ := r.regularParameter_nonempty hA hT M
    exact ⟨e.symm lam, by simpa only [mem_ofPred_eq, LinearEquiv.apply_symm_apply] using hlam⟩
  intro s hs'
  have hreg (R' : ℝ) (hR' : R' ≤ M) : r.IsRegularParameter hA hT R' (e s) :=
    fun a ha => hR'.trans_lt (hs' a ha)
  refine ⟨hreg _ (le_max_of_le_left (le_max_left _ _)), fun g => ?_⟩
  unfold B
  rw [heq _ (hreg _ (le_max_of_le_left (le_max_right _ _)))]
  have term (c : ParabolicRationalCosets F (fam.p I)) :
      hK.eisensteinTerm φ (e s) (g * z) c = ∑ j, b j (e s) * hL.eisensteinTerm (v j) (e s) g c := by
    unfold IsIwasawaCompact.eisensteinTerm
    rw [← mul_assoc]
    exact htwist (e s) _
  change (∑' c, hK.eisensteinTerm φ (e s) (g * z) c) =
    ∑ j, b j (e s) * ∑' c, hL.eisensteinTerm (v j) (e s) g c
  rw [tsum_congr term, Summable.tsum_finsetSum]
  · simp only [tsum_mul_left]
  · intro j _
    obtain ⟨d', hd', hbd⟩ := hRj j {g} isCompact_singleton n e {s} isCompact_singleton (by
      rintro y rfl
      exact hreg _ (le_max_of_le_right (hR₁ (mem_range_self j))))
    exact (hd'.of_norm_bounded (fun c => hbd c g rfl s rfl)).mul_left _

end Langlands.KazhdanPatterson.RankTwoMoments
