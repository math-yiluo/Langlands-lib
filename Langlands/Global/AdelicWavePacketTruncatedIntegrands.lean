import Langlands.Global.AdelicWavePacketTruncationPhase
import Langlands.Global.AdelicWavePacketTruncationQuotient
import Langlands.Global.ArthurTruncationFiniteSum
import Langlands.Global.AdelicInducedInnerProduct

/-! # Full truncation and the individual norm-one spectral integrands -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Module Set
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Global.ArthurTruncation

open GroupScheme RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces PositiveRealTorus Langlands.Analysis

local notation "Z[" n "]" => (Fin n → ℝ)

private theorem continuous_weighted_family {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set X} (hC : IsClosed C) {c : X → ℂ} {f : X → Y → ℂ} (hc : Continuous c)
    (hc0 : ∀ x ∉ C, c x = 0) (hf : ContinuousOn (Function.uncurry f) (C ×ˢ (univ : Set Y))) :
    Continuous (fun p : X × Y => c p.1 * f p.1 p.2) := by
  have hzero : ∀ x ∈ closure Cᶜ, c x = 0 :=
    fun x hx => (isClosed_eq hc continuous_const).closure_subset_iff.mpr hc0 hx
  have hleft := (hc.comp continuous_fst).continuousOn.mul hf
  have hright : ContinuousOn (fun p : X × Y => c p.1 * f p.1 p.2)
      (closure Cᶜ ×ˢ (univ : Set Y)) := by
    have hconst : ContinuousOn (fun _ : X × Y => (0 : ℂ)) (closure Cᶜ ×ˢ (univ : Set Y)) :=
      continuousOn_const
    refine hconst.congr fun p hp => ?_
    rw [hzero p.1 hp.1, zero_mul]
  have hunion : (C ×ˢ (univ : Set Y)) ∪ (closure Cᶜ ×ˢ (univ : Set Y)) = univ := by
    rw [eq_univ_iff_forall]
    intro p
    by_cases hp : p.1 ∈ C
    · exact Or.inl ⟨hp, mem_univ p.2⟩
    · exact Or.inr ⟨subset_closure hp, mem_univ p.2⟩
  exact continuousOn_univ.mp
    (hunion ▸ hleft.union_of_isClosed hright (hC.prod isClosed_univ) (isClosed_closure.prod isClosed_univ))

/-- A packet of finitely many locally continuous and centrally covariant families gives
the norm-one integrands for the Fourier calculation of its full truncation. -/
def WavePacketTruncatedIntegrandsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T A : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (_hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (Tp : V T)
    (J : Set (characterLattice T)) (f : A ⟶ T),
    IsSplitTorus A.toGrp → IsCentral (CommGroupScheme.groupHom f ≫ i) →
    ∀ {n m u k : ℕ} (b : Basis (Fin m) ℝ (relativeCentralDirections i))
      (a : Z[m] → AdelicGroupPoints F A.toGrp),
    (∀ y, characterLog F T.toGrp (map F A.toGrp T.toGrp (CommGroupScheme.groupHom f) (a y)) =
        cocharacterFunctional (∑ r, y r • (b r : V T))) →
    ∀ (e : Z[n] ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
      (B : (Z[u] × Z[m]) ≃ₗ[ℝ] Z[n]),
    (∀ u z r, pair T (restrictToTorus F i ν J (e (B (u, z)))) (b r : V T) = z r) →
    ∀ {C : Set Z[n]}, IsCompact C →
    ∀ (c : Fin k → Z[n] → ℂ) (E : Fin k → Z[n] → AdelicGroupPoints F G → ℂ),
    (∀ j, Continuous (c j)) → (∀ j, ∀ x ∉ C, c j x = 0) →
    (∀ j, ContinuousOn (Function.uncurry (E j)) (C ×ˢ univ)) →
    (∀ j, ∀ x ∈ C, ∀ d ∈ rationalSubgroup F G, ∀ g, E j x (d * g) = E j x g) →
    let z (y : Z[m]) := map F A.toGrp G (CommGroupScheme.groupHom f ≫ i) (a y)
    let s (x : Z[n]) (y : Z[m]) :=
      parameterPower F _ (imaginaryParameter F _ (e x))
        (map F _ _ (torusToParabolic F i ν J)
          (map F A.toGrp T.toGrp (CommGroupScheme.groupHom f) (a y)))
    (∀ j, ∀ x ∈ C, ∀ y g, E j x (g * z y) = s x y * E j x g) →
    let φ (x : Z[n]) (g : AdelicGroupPoints F G) := ∑ j, c j x * E j x g
    let packet (q : RationalQuotient F G) := ∫ x, φ x q.out ∂(spectralMeasure n)
    let full (x : Z[n]) (q : RationalQuotient F G) := truncation hG hi D hK hρ Tp (φ x) q.out
    let part (j : Fin k) (x : Z[n]) (q : NormOneRationalQuotient F G) :=
      normOneTruncation hG hi D hK hρ Tp (fun g => E j x g) q.out
    Continuous packet ∧
    (∀ q, truncation hG hi D hK hρ Tp
      (fun g => packet (LeftCosetSpace.mk (rationalSubgroup F G) g)) q.out =
        ∫ x, full x q ∂(spectralMeasure n)) ∧
    ∀ x y (q : NormOneRationalQuotient F G),
      full x (LeftCosetSpace.mk (rationalSubgroup F G) ((q.out : AdelicGroupPoints F G) * z y)) =
        coordinatePhase (B.symm x).2 y * ∑ j, c j x * part j x q

/-- Extend the weighted integrands by zero away from their support, descend and truncate
the packet, and use finite-sum linearity on the norm-one subgroup. -/
theorem wavePacketTruncatedIntegrands : WavePacketTruncatedIntegrandsStatement := by
  classical
  intro F _ _ G _ _ T A i _ ν hG hi hν D K hK hρ Tp J f hA hf n m u k b a hlog e B hB
    C hC c E hc hc0 hE hEinv z s hEcentral φ packet full part
  have hw (j : Fin k) : Continuous (fun p : Z[n] × AdelicGroupPoints F G => c j p.1 * E j p.1 p.2) :=
    continuous_weighted_family hC.isClosed (hc j) (hc0 j) (hE j)
  have hwx (x : Z[n]) (j : Fin k) : Continuous (fun g => c j x * E j x g) :=
    (hw j).comp (continuous_const.prodMk continuous_id)
  have hinv (x : Z[n]) (j : Fin k) (d : AdelicGroupPoints F G) (hd : d ∈ rationalSubgroup F G)
      (g : AdelicGroupPoints F G) :
      c j x * E j x (d * g) = c j x * E j x g := by
    by_cases hx : x ∈ C
    · rw [hEinv j x hx d hd g]
    · simp [hc0 j x hx]
  have hp : Continuous (Function.uncurry φ) :=
    continuous_finsetSum _ fun j _ => hw j
  have hpinv (x : Z[n]) (d : AdelicGroupPoints F G) (hd : d ∈ rationalSubgroup F G)
      (g : AdelicGroupPoints F G) : φ x (d * g) = φ x g :=
    Finset.sum_congr rfl fun j _ => hinv x j d hd g
  have hp0 (x : Z[n]) (hx : x ∉ C) (g : AdelicGroupPoints F G) : φ x g = 0 := by
    simp [φ, hc0 _ _ hx]
  let : IsLocallyFiniteMeasure (spectralMeasure n) := by
    unfold spectralMeasure
    exact Measure.isLocallyFiniteMeasure_smul volume (ENNReal.pow_ne_top (by simp [Real.pi_pos]))
  obtain ⟨hpacket, _, _, hfull⟩ := wavePacketTruncationQuotient hG hi hν D hK hρ Tp
    (spectralMeasure n) hC hp hpinv hp0
  refine ⟨hpacket, hfull, ?_⟩
  intro x y q
  have hcentre (g : AdelicGroupPoints F G) : φ x (g * z y) = s x y * φ x g := by
    by_cases hx : x ∈ C
    · simp only [φ, hEcentral _ x hx y, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp [hp0 x hx]
  have hfreq : wavePacketCentralFrequency b (restrictToTorus F i ν J (e x)) = (B.symm x).2 := by
    funext j
    rw [wavePacketCentralFrequency_apply]
    simpa only [Prod.mk.eta, LinearEquiv.apply_symm_apply] using hB (B.symm x).1 (B.symm x).2 j
  have hphase := wavePacketTruncationPhase hG hi hν D hK hρ Tp J f hA hf b y (a y) (hlog y)
    (e x) (φ x) (hpinv x) hcentre q
  rw [hfreq] at hphase
  change full x _ = _ at hphase
  rw [hphase, normOneTruncation_finsetSum hG hi hν D hK hρ Tp Finset.univ
    (fun j g => c j x * E j x g) (fun j _ => hwx x j) (fun j _ => hinv x j) q.out]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change normOneTruncation hG hi D hK hρ Tp (fun g => c j x * E j x g) q.out =
    c j x * normOneTruncation hG hi D hK hρ Tp (fun g => E j x g) q.out
  rw [normOneTruncation_restrict hG hi D hK hρ hν Tp (fun g => c j x * E j x g) q.out,
    normOneTruncation_restrict hG hi D hK hρ hν Tp (E j x) q.out, truncation_const_mul]

end Langlands.Global.ArthurTruncation
