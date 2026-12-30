import Langlands.Endoscopy.SimultaneousTransfer.ParabolicJacobian
import Langlands.Stabilization.Local.WeightedPadic.CofinalWeightedCharacter
import Langlands.Stabilization.Local.WeightedPadic.HeightSupportProof
import Langlands.Stabilization.Local.WeightedPadic.IntegratedPolynomialProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.WeightedPadic.WeightedCharacterProof
import Langlands.Stabilization.Local.Weighted.HeightLatticeProof
import Langlands.Stabilization.Local.AlmostCompactProof
import Langlands.Stabilization.Local.WeightedReal.RegularWeightProof
import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.Topology.LocallyProfiniteProof
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # The twisted weighted trace on smooth sections -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis Schwartz
open TraceFormula.Ordinary.WeightedCharacter WeightedReal JacquetLanglands
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ} {R : Finset B} {a : Submodule ℝ B}
  (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M)

namespace RationalChambers

set_option maxHeartbeats 800000

/-- The hypotheses at all levels give comparable blocks in every neighborhood. -/
theorem hasCofinalWeights [CharZero F] (hB : BlockRegularityStatement.{u,v,r})
    (hΛ : FullLattice Λ) : C.HasCofinalWeights τ := by
  intro U hU
  obtain ⟨hblocks, hlaws⟩ := hB C τ hΛ
  have h := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (rationalPoints X.G)).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2
  let K := C.baseChart.L.chart.K
  obtain ⟨N, -, hN⟩ := h (U ∩ K) (inter_mem hU (C.A.openCompact.mem_nhds K.one_mem))
  obtain ⟨D, S, hD⟩ := hblocks N (fun _ hx => (hN hx).2)
  exact ⟨N, D, S, fun _ hx => (hN hx).1, hD,
    fun s _ => (hlaws N D S hD).1 s, (hlaws N D S hD).2⟩

private theorem cover_levels {R₀ : ∀ s, C.Space τ ≃ₗ[ℂ] sections C.baseChart e τ s}
    {P : InducedAction Λ (rationalPoints X.G) (C.Space τ)} (hP : Induces C.baseChart e τ R₀ P)
    (N : ℕ → OpenSubgroup (rationalPoints X.G)) (D : ℕ → C.Block τ)
    (hN : ∀ U ∈ 𝓝 (1 : rationalPoints X.G), ∃ i, (N i : Set _) ⊆ U)
    (hD : ∀ i, FixedBlock C.baseChart e τ (N i) (D i).incl) : CoversFinite D := by
  intro U hU
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hU
  choose K hK using fun f : ↥s => (P.admissible 0).1 ((R₀ 0).symm f.val)
  have hne : (⋂ f, (K f : Set _)) ∈ 𝓝 (1 : rationalPoints X.G) := by
    rw [iInter_mem]
    exact fun f => (K f).isOpen.mem_nhds (K f).one_mem
  obtain ⟨i, hi⟩ := hN _ hne
  refine ⟨i, ?_⟩
  rw [← hs, Submodule.span_le]
  intro f hf
  let b : ↥s := ⟨f, hf⟩
  apply ((hD i).2 f).mpr
  intro x n
  have hn : n.val ∈ K b := Set.mem_iInter.mp (hi n.property) b
  have hfix : P.ρ 0 n.val ((R₀ 0).symm f) = (R₀ 0).symm f := hK b ⟨n.val, hn⟩
  have he := hP.1 0 n.val ((R₀ 0).symm f) x
  rw [hfix, LinearEquiv.apply_symm_apply] at he
  exact he.symm

private theorem cover_pair (D : ℕ → C.Block τ) (hD : CoversFinite D) (x y : C.Space τ) :
    ∃ i, x ∈ LinearMap.range (D i).incl ∧ y ∈ LinearMap.range (D i).incl := by
  obtain ⟨i, hi⟩ := hD (Submodule.span ℂ ({x, y} : Set (C.Space τ)))
    (Module.Finite.iff_fg.mpr (Submodule.fg_span (by simp)))
  exact ⟨i, hi (Submodule.subset_span (by simp)), hi (Submodule.subset_span (by simp))⟩

/-- A single countable family suffices for the trace. On intersections we have
compatibility at every parameter, so it suffices for the unrestricted weight as well. -/
private theorem common_blocks (hB : C.HasCofinalWeights τ) (hΛ : FullLattice Λ)
    {R₀ : ∀ s, C.Space τ ≃ₗ[ℂ] sections C.baseChart e τ s}
    {P : InducedAction Λ (rationalPoints X.G) (C.Space τ)} (hP : Induces C.baseChart e τ R₀ P) :
    ∃ (D : ℕ → C.Block τ) (S : Set (RealTorus Λ)), CoversFinite D ∧
      Dense S ∧ (∀ i, (D i).Regular R S) ∧ CompatibleBlocks D S ∧
      (∀ W, HasBlockWeights D W ↔ C.IsWeight τ W) ∧
      ∀ s ∈ S, ∀ t, C.Ambient t → s + t ∈ S ∧
        ∀ i, (D i).J (s + t) = (D i).J s ∧ (D i).opp (s + t) = (D i).opp s := by
  obtain ⟨V, hV⟩ := (𝓝 (1 : rationalPoints X.G)).exists_antitone_basis
  choose N D T hN hD hamb hcomp using fun i => hB (V i) (hV.mem i)
  have hcof : ∀ U ∈ 𝓝 (1 : rationalPoints X.G), ∃ i, (N i : Set _) ⊆ U := by
    intro U hU
    obtain ⟨i, -, hi⟩ := hV.toHasBasis.mem_iff.mp hU
    exact ⟨i, Set.Subset.trans (hN i) hi⟩
  have hcover := cover_levels C τ hP N D hcof (fun i => (hD i).2.1)
  have hpair := cover_pair C τ D hcover
  have hreg (i : ℕ) : (D i).Regular R (T i) := (hD i).2.2.2.2.2.2.2
  have : CompactSpace (RealTorus Λ) := hΛ.compact
  have : T2Space (RealTorus Λ) := (spectralMeasure Λ hΛ).2.1
  refine ⟨D, ⋂ i, T i, hcover, dense_iInter_of_isOpen (fun i => (hD i).2.2.1)
    (fun i => (hD i).2.2.2.1), ?_, ⟨hpair, ?_⟩, ?_, ?_⟩
  · exact fun i => ⟨(hreg i).1, fun s hs => (hreg i).2 s (Set.mem_iInter.mp hs i)⟩
  · exact fun s _ i j x y hxy => hcomp i _ _ _ (hD j) x y hxy s
  · intro W
    constructor
    · intro hW N' D' S' h' s x
      obtain ⟨i, ⟨y, hy⟩, -⟩ := hpair (D'.incl x) 0
      exact (congrArg (W s) hy.symm).trans ((hW s i y).trans
        (hcomp i _ _ _ h' y x hy s))
    · exact fun hW s i x => hW _ _ _ (hD i) s x
  · intro s hs t ht
    refine ⟨Set.mem_iInter.mpr (fun i => ?_), fun i => hamb i s (Set.mem_iInter.mp hs i) t ht⟩
    exact (hD i).2.2.2.2.1 s (Set.mem_iInter.mp hs i) t ht

private theorem block_limit (N : OpenSubgroup (rationalPoints X.G)) (D : C.Block τ)
    (S : Set (RealTorus Λ)) (h : C.IsWeightBlock τ N D S) (s : RealTorus Λ) (hs : s ∈ S) :
    Tendsto (BanachWeight.weightedSum R a (RegularWeight.chamber a (D.J s) (D.opp s)))
      (𝓝[BanachWeight.regular R a] 0) (𝓝 (D.weight s)) := by
  obtain ⟨hr, he⟩ := h.2.2.2.2.2.2.2.2 s hs
  rw [← he]
  exact (regularWeight R a C.A.roots C.A.flat (D.J s) (D.opp s) hr).2.2.2.1

private theorem same_origin : C.baseChart.L.z = L.L.z := by
  have h : C.baseChart.L.chart.j 1 = L.L.chart.j 1 := congrFun (C.origins C.A.base) 1
  simpa only [C.baseChart.L.origin, L.L.origin, map_one, one_mul] using h

private theorem untwisted_right (hX : X.α = Iso.refl _) (hz : L.L.z = 1)
    (x : rationalPoints X.G) :
    (rationalTwist X.α).right (C.baseChart.L.chart.j 1) x = x := by
  change C.baseChart.L.chart.j 1 * rationalPoints.mapEquiv X.α x = x
  rw [C.baseChart.L.origin, same_origin C, hz, map_one, one_mul, one_mul]
  rw [hX, rationalPoints.mapEquiv_apply, Iso.refl_hom]
  simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]

private theorem untwisted_root (hX : X.α = Iso.refl _) (hz : L.L.z = 1) :
    C.baseChart.L.chart.root 1 = 1 := by
  let Q := C.baseChart.L.chart
  have hact : (Q.adU 1 : Q.U → Q.U) = id := by
    funext u
    apply Subtype.ext
    rw [Q.restrict]
    have h := (rationalTwist X.α).right_eq_left_ad (Q.j 1) u.val
    rw [untwisted_right C hX hz] at h
    change u.val = (rationalTwist X.α).ad (Q.j 1) u.val * Q.j 1 at h
    have hj : Q.j 1 = 1 := by
      change C.baseChart.L.chart.j 1 = 1
      rw [C.baseChart.L.origin, same_origin C, hz, map_one, one_mul]
    rw [hj, mul_one] at h
    rw [hj]
    exact h.symm
  have : LocallyCompactSpace Q.U := Q.closed.locallyCompactSpace
  apply (pow_eq_one_iff_of_nonneg (Q.positive 1).le (by decide : (2 : ℕ) ≠ 0)).mp
  apply ParabolicChart.scale_unique Q.du
  rw [ENNReal.coe_pow, ← Q.modulus, hact, Measure.map_id, ENNReal.coe_one, inv_one, one_smul]

private theorem untwisted_origin {R₀ : ∀ s, C.Space τ ≃ₗ[ℂ] sections C.baseChart e τ s}
    {P : InducedAction Λ (rationalPoints X.G) (C.Space τ)} (hP : Induces C.baseChart e τ R₀ P)
    (hX : X.α = Iso.refl _) (hz : L.L.z = 1) (hω : ∀ g, X.D.ω g = 1) (hA : τ.A = 1)
    (s : RealTorus Λ) : P.origin s = 1 := by
  have hht : (Weighted.twistedHeight M.α).height 1 = 0 := by
    change (0 : Weighted.HeightImage M.α) + (Weighted.twistedHeight M.α).linear 0 = 0
    rw [map_zero, zero_add]
  apply LinearMap.ext
  intro f
  apply (R₀ s).injective
  apply Subtype.ext
  funext x
  have h := hP.2 s 1 f x 1 x ((mul_one x).trans (untwisted_right C hX hz x).symm)
  rw [hω, untwisted_root C hX hz, hht, map_zero, hA, map_one, map_one] at h
  simpa [phase] using h

private theorem same_projection {A : Type w} [AddCommGroup A] [Module ℝ A] {Γ : AddSubgroup A}
    (g : Weighted.HeightImage X.α ≃+ Γ) :
    projectLinear C.baseChart e g = projectLinear L e g := by
  have he : Weighted.leviHeightLinear C.baseChart.L = Weighted.leviHeightLinear L.L := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext χ
    change x.val (Weighted.leviFixedCharacter C.baseChart.L χ) = x.val (Weighted.leviFixedCharacter L.L χ)
    apply congrArg x.val
    apply Subtype.ext
    exact congrArg (fun i => characterRestrict i χ.val) (C.inclusions C.A.base)
  unfold projectLinear
  rw [he]

private theorem same_ambient {A : Type w} [AddCommGroup A] [Module ℝ A] {Γ : AddSubgroup A}
    (g : Weighted.HeightImage X.α ≃+ Γ) : basedAmbient C.baseChart g = basedAmbient L g := by
  unfold basedAmbient
  rw [same_origin C]

private theorem pulled_ambient {A : Type w} [AddCommGroup A] [Module ℝ A] {Γ : AddSubgroup A}
    (g : Weighted.HeightImage X.α ≃+ Γ) (pull : RealTorus Γ →+ RealTorus Λ)
    (hp : DualProjection (projectLinear L e g) pull) (t : RealTorus Γ) : C.Ambient (pull t) := by
  intro x hx
  rw [hp]
  change phase (g (Weighted.leviHeightLinear L.L (e.symm x))) t = 1
  rw [(C.relative x).mp hx, map_zero]
  simp [phase]

variable [CharZero F]

private theorem weight_laws (hB : C.HasCofinalWeights τ)
    (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X) :
    (∃! W, C.IsWeight τ W) ∧ ∀ W, C.IsWeight τ W → C.WeightLaws τ W := by
  have h := twistedInduction.{u,v,0} C.baseChart e τ hX hΛ
  obtain ⟨R₀, hR⟩ := h.1.exists
  obtain ⟨P, hP⟩ := (h.2 R₀ hR).1.exists
  have hpoly : P.CompactPolynomial := ((h.2 R₀ hR).2 P hP).2.2.2.1
  obtain ⟨D, S, hc, hd, hr, hk, hw, -⟩ := common_blocks C τ hB hΛ hP
  have hf := ((integratedPolynomial P X.D.dg hΛ hpoly).2 D hc).1
  have hwc := weightedCharacter.{0,v,u,r,0,0,0} R a D P X.D.dg S hΛ C.A.roots C.A.flat hd hr hk hf
  constructor
  · obtain ⟨W, hWD, hu⟩ := hwc.2.2.1
    exact ⟨W, (hw W).mp hWD, fun W' hW' => hu W' ((hw W').mpr hW')⟩
  · intro W hWC
    refine ⟨block_limit C τ, ?_⟩
    intro R' P' hR' hP'
    have er : R' = R₀ := h.1.unique hR' hR
    subst R'
    have ep : P' = P := (h.2 R₀ hR).1.unique hP' hP
    subst P'
    have htrace := hwc.2.2.2 W ((hw W).mpr hWC)
    refine ⟨htrace.1, ?_⟩
    intro hα _ hz hω hA s
    have h1 := untwisted_origin C τ hP hα hz hω hA s
    exact ⟨h1, htrace.2.2.1 s h1⟩

private theorem unique_family
    (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X)
    (hw : ∀ τ : TemperedOmega.{u} M, ∃! W, C.IsWeight τ W) :
    ∃! J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J := by
  have h (τ : TemperedOmega.{u} M) := twistedInduction.{u,v,0} C.baseChart e τ hX hΛ
  choose R₀ hR using fun τ => (h τ).1.exists
  choose P hP using fun τ => ((h τ).2 (R₀ τ) (hR τ)).1.exists
  choose W hW using fun τ => (hw τ).exists
  refine ⟨fun τ => (P τ).weightedCharacter X.D.dg (W τ),
    fun τ => ⟨R₀ τ, P τ, W τ, hR τ, hP τ, hW τ, rfl⟩, ?_⟩
  intro J hJ
  funext τ
  obtain ⟨R', P', W', hR', hP', hW', he⟩ := hJ τ
  have er := (h τ).1.unique hR' (hR τ)
  subst R'
  have ep := ((h τ).2 (R₀ τ) (hR τ)).1.unique hP' (hP τ)
  have ew := (hw τ).unique hW' (hW τ)
  rw [he, ep, ew]

/-- The two ambient phases come from the induced action and its origin.
The relative lattice ensures invariance of the operator families. -/
private theorem equivariant (hB : C.HasCofinalWeights τ)
    (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X)
    {J : RationalFamily.{u} X M Λ} (hJ : C.IsWeightedFamily J)
    {A : Type w} [AddCommGroup A] [Module ℝ A] {Γ : AddSubgroup A}
    (g : Weighted.HeightImage X.α ≃+ Γ) (pull : RealTorus Γ →+ RealTorus Λ)
    (hΓ : FullLattice Γ) (hp : DualProjection (projectLinear L e g) pull) :
    CentralEquivariant (basedAmbient L g) pull (J τ) := by
  obtain ⟨R₀, P, W, hR, hP, hWC, he⟩ := hJ τ
  have hi := ((twistedInduction.{u,v,w} C.baseChart e τ hX hΛ).2 R₀ hR).2 P hP
  have hpoly : P.CompactPolynomial := hi.2.2.2.1
  obtain ⟨D, S, hc, hd, hr, hk, hw, hamb⟩ := common_blocks C τ hB hΛ hP
  have hf := ((integratedPolynomial P X.D.dg hΛ hpoly).2 D hc).1
  have hwc := weightedCharacter.{0,v,u,r,0,0,w} R a D P X.D.dg S hΛ C.A.roots C.A.flat hd hr hk hf
  have htrace := hwc.2.2.2 W ((hw W).mpr hWC)
  have hp' : DualProjection (projectLinear C.baseChart e g) pull := by
    rw [same_projection C g]
    exact hp
  have ht : AmbientTwists D P (basedAmbient L g) pull S := by
    intro s t
    have hs := hi.2.2.2.2 g pull hΓ hp' s t
    rw [same_ambient C g] at hs
    exact ⟨hs.1, hs.2, fun h => hamb s h _ (pulled_ambient C g pull hp t)⟩
  rw [he]
  exact (htrace.2.2.2.2.2 (basedAmbient L g) pull ht).2

private theorem analysis_laws (hB : C.HasCofinalWeights τ)
    (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X)
    {J : RationalFamily.{u} X M Λ} (hJ : C.IsWeightedFamily J)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    TorusSmooth (fun s => J τ s f) ∧ Continuous (fun s => J τ s f) ∧
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ],
      let c := fun x => rationalCoefficient e σ J τ (e.symm x) f
      RapidlyDecreasing c ∧ (∀ s, Summable fun x => phase x s * c x) ∧
      (∀ s, series c s = J τ s f) ∧ ∀ y, Integrable (fun s => phase (-e y) s * J τ s f) σ := by
  obtain ⟨R₀, P, W, hR, hP, hWC, he⟩ := hJ τ
  have hi := ((twistedInduction.{u,v,0} C.baseChart e τ hX hΛ).2 R₀ hR).2 P hP
  have hpoly : P.CompactPolynomial := hi.2.2.2.1
  obtain ⟨D, S, hc, hd, hr, hk, hw, -⟩ := common_blocks C τ hB hΛ hP
  have hWD := (hw W).mpr hWC
  obtain ⟨hf, hFourier⟩ := (integratedPolynomial P X.D.dg hΛ hpoly).2 D hc
  have hseries := hFourier W hWD (fun i => (hr i).1) f
  have hwc := weightedCharacter.{0,v,u,r,0,0,0} R a D P X.D.dg S hΛ C.A.roots C.A.flat hd hr hk hf
  have htrace := hwc.2.2.2 W hWD
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact hseries.2.1
  · rw [he]
    exact htrace.2.2.2.1 f
  intro σ _ _
  have hc' : (fun x => rationalCoefficient e σ J τ (e.symm x) f) =
      torusCoefficient σ (fun s => J τ s f) := by
    funext x
    unfold rationalCoefficient heightCoefficient torusCoefficient
    rw [e.apply_symm_apply]
    exact integral_congr_ae (Eventually.of_forall (fun s => mul_comm _ _))
  simp only [congrFun hc']
  rw [he]
  obtain ⟨hdc, hs, heq⟩ := hseries.2.2 σ
  exact ⟨hdc, hs, heq, fun y => htrace.2.2.2.2.1 σ (e y) f⟩

/-- Extend the lattice projection on a real basis, using the restricted basis
to check agreement on the entire integer span. -/
private theorem extend_projection {A : Type} [AddCommGroup A] [Module ℝ A]
    {Γ : AddSubgroup A} (hΛ : FullLattice Λ) (p : Λ →+ Γ) :
    ∃ T : E →ₗ[ℝ] A, ∀ x : Λ, T x.val = (p x).val := by
  obtain ⟨n, b, rfl⟩ := hΛ
  let H := Submodule.span ℤ (Set.range b)
  let d := b.restrictScalars ℤ
  let f := Γ.subtype.comp p
  let T := b.constr ℝ (fun i => f (d i))
  have he : (T.restrictScalars ℤ).comp H.subtype = f.toIntLinearMap := by
    apply d.ext
    intro i
    change T (b.restrictScalars ℤ i : E) = f (d i)
    rw [Module.Basis.restrictScalars_apply]
    exact b.constr_basis ℝ (fun j => f (d j)) i
  exact ⟨T, fun x => LinearMap.congr_fun he x⟩

private theorem dual_projection {A : Type} [AddCommGroup A] [Module ℝ A]
    {Γ : AddSubgroup A} (hΛ : FullLattice Λ) (p : Λ →+ Γ) :
    ∃ pull : RealTorus Γ →+ RealTorus Λ, DualProjection p pull := by
  obtain ⟨T, hT⟩ := extend_projection hΛ p
  let d : (A →ₗ[ℝ] ℝ) →+ (E →ₗ[ℝ] ℝ) :=
    ⟨⟨fun f => f.comp T, rfl⟩, fun _ _ => rfl⟩
  have hd : periods Γ ≤ (periods Λ).comap d := by
    intro f hf x
    change ∃ k : ℤ, f (T x) = _
    rw [hT]
    exact hf (p x)
  refine ⟨QuotientAddGroup.map _ _ d hd, ?_⟩
  intro x t
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [QuotientAddGroup.map_mk, phase_mk, phase_mk]
  simp only [d, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.comp_apply, hT]

omit [CharZero F] in
private theorem coefficient_cut (hΛ : FullLattice Λ)
    (J : RationalFamily.{u} X M Λ) (hc : ∀ f, Continuous fun s => J τ s f)
    (he : ∀ {A : Type} [AddCommGroup A] [Module ℝ A] {Γ : AddSubgroup A}
      (g : Weighted.HeightImage X.α ≃+ Γ) (pull : RealTorus Γ →+ RealTorus Λ),
      FullLattice Γ → DualProjection (projectLinear L e g) pull →
      CentralEquivariant (basedAmbient L g) pull (J τ))
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (f : SchwartzBruhat (rationalPoints X.G)) (y : Weighted.HeightImage M.α)
    (b : Weighted.HeightImage X.α → ℂ) :
    rationalCoefficient e σ J τ y ((Weighted.twistedHeight X.α).compactCut b f) =
      b (Weighted.leviHeight L.L y) * rationalCoefficient e σ J τ y f := by
  obtain ⟨hΓ, g, -⟩ := (Weighted.heightLatticeLaws F X.G X.D.reductive X.α).2.2.2
  obtain ⟨pull, hp⟩ := dual_projection hΛ (projectLinear L e g)
  let b' := fun z => b (g.symm (z + g ((Weighted.twistedHeight X.α).height L.L.z)))
  have hcut := (heightSupport.{0,v,0,0,0,0}.1 (basedAmbient L g) (projectLinear L e g)
    pull σ (J τ) hΛ hΓ hp hc (he g pull hΓ hp)).2 (e y) b' f
  have hb : (basedAmbient L g).compactCut b' f = (Weighted.twistedHeight X.α).compactCut b f := by
    ext x
    rw [HeightChart.compactCut_apply, HeightChart.compactCut_apply]
    have hx : (basedAmbient L g).height x =
        -g ((Weighted.twistedHeight X.α).height L.L.z) +
        g ((Weighted.twistedHeight X.α).height x) := by
      simp [basedAmbient, heightCoordinates, HeightChart.height, add_assoc]
    rw [hx, add_comm (-g _)]
    unfold b'
    rw [add_assoc, neg_add_cancel, add_zero, g.symm_apply_apply]
  have hval : b' (projectLinear L e g (e y)) = b (Weighted.leviHeight L.L y) := by
    change b (g.symm (g (Weighted.leviHeightLinear L.L (e.symm (e y))) + g _)) = _
    rw [e.symm_apply_apply, ← map_add, g.symm_apply_apply]
    rfl
  rw [hb, hval] at hcut
  exact hcut

end RationalChambers

/-- Pass from arbitrarily small comparable regular blocks to the weighted character. -/
theorem cofinalWeightedCharacter : CofinalWeightedCharacterStatement.{u,v,w,r} := by
  intro F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C hΛ hX hB
  have hw := fun τ => C.weight_laws τ (hB τ) hΛ hX
  refine ⟨hw, C.unique_family hΛ hX (fun τ => (hw τ).1), ?_⟩
  intro J hJ
  have ha := fun τ => C.analysis_laws τ (hB τ) hΛ hX hJ
  refine ⟨fun τ f => ⟨(ha τ f).1, (ha τ f).2.1⟩, ?_, ?_⟩
  · intro A _ _ Γ g pull hΓ hp τ
    exact C.equivariant τ (hB τ) hΛ hX hJ g pull hΓ hp
  · intro σ _ _ τ f
    obtain ⟨hd, hsum, hseries, hint⟩ := (ha τ f).2.2 σ
    refine ⟨hd, hsum, hseries, fun y => ⟨hint y, ?_⟩⟩
    exact RationalChambers.coefficient_cut (L := L) (e := e) τ hΛ J (fun f => (ha τ f).2.1)
      (fun g pull hΓ hp => C.equivariant τ (hB τ) hΛ hX hJ g pull hΓ hp) σ f y

/-- Regularity and comparison at all finite levels suffice for the full result. -/
theorem rationalWeightedCharacter_of_blockRegularity (hB : BlockRegularityStatement.{u,v,r}) :
    RationalWeightedCharacterStatement.{u,v,w,r} := by
  intro F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C hΛ hX
  exact cofinalWeightedCharacter C hΛ hX (fun τ => C.hasCofinalWeights τ hB hΛ)

end Langlands.Stabilization.Local.WeightedPadic
