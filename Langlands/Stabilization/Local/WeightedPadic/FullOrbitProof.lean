import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyCells
import Langlands.Stabilization.Local.TwistedIwasawaProof
import Langlands.Stabilization.Local.WeightedPadic.InducedModulus
import Langlands.Representation.Aubert.General.CorrectedOrbitJacquet
import Langlands.Representation.Geometric.RepresentedParabolicKernelCoinvariants
import Langlands.Representation.Exponents.ArbitraryParabolicLeviReparametrization
import Langlands.Representation.Plancherel.ParabolicSquaredModulusReduction
import Langlands.GroupScheme.Rational.ParabolicRootPresentationProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport
import Langlands.GroupScheme.Rational.InfiniteFieldCenterComparisonProof
import Langlands.GroupScheme.Dynamic.NormalizedLimits
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate
import Langlands.Analysis.Local.PeriodicQuotientAutomorphism
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Topology.LocallyProfiniteProof
import Langlands.Representation.Exponents.LeviRadicalCompactSubgroups

/-! # Normalized twisted trace of a full Levi intersection -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic Aubert.General.CorrectedFiltration
open QuotientIntegration Induction
open scoped Endoscopy.SimultaneousTransfer.PointInstances InducedSections
attribute [local instance] Weighted.twistedPointTotallyDisconnected

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u

namespace Full

section Integration
variable {G L : Type} [Group G] [Group L] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TopologicalSpace L]
  {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- Integration identifies the coinvariants with the original coefficient space
when the kernel intersection acts trivially. The change-of-variables law uses
forward automorphisms of the kernel. -/
private theorem comparison (r : G →* L) (s : L →* G) (hrs : ∀ l, r (s l) = l)
    (hr : Continuous r) (hs : Continuous s) (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hsH : ∀ l, s l ∈ H) (I : Subgroup r.ker) (hI : ∀ n : r.ker, n ∈ I ↔ (n : G) ∈ H)
    (σ : Representation ℂ H V) (hσ : IsSmooth σ)
    (hT : ∀ h : H, (h : G) ∈ r.ker → ∀ v, σ h v = v)
    [LocallyCompactSpace r.ker] [LocallyCompactSpace I]
    [MeasurableSpace r.ker] [BorelSpace r.ker] [MeasurableSpace I] [BorelSpace I]
    (hBasis : ∀ O : Set r.ker, IsOpen O → (1 : r.ker) ∈ O →
      ∃ K : OpenSubgroup r.ker, IsCompact (K : Set r.ker) ∧ (K : Set r.ker) ⊆ O)
    (hcover : ∀ n : r.ker, ∃ K : OpenSubgroup r.ker, IsCompact (K : Set r.ker) ∧ n ∈ K) :
    ∃ e : Jacquet.Coinvariants (compactInduced H σ) r.ker ≃ₗ[ℂ] V,
      ∀ (φ : r.ker ≃ₜ* r.ker) (hφ : ∀ n, φ n ∈ I ↔ n ∈ I) (A : Module.End ℂ V)
        (f g : CompactFunctions H σ),
      (∀ n : r.ker, eval H σ g.val (φ n : G) = A (eval H σ f.val (n : G))) →
      (mulEquivHaarChar (subgroupAutomorphism I φ hφ) : ℂ) •
          e (Jacquet.mk _ _ g) = (mulEquivHaarChar φ : ℂ) • A (e (Jacquet.mk _ _ f)) := by
  let : MeasurableSpace (QuotientIntegration.LeftQuotient I) := borel _
  have : BorelSpace (QuotientIntegration.LeftQuotient I) := ⟨rfl⟩
  have hc : IsClosed (I : Set r.ker) := by
    rw [show I = H.comap r.ker.subtype from Subgroup.ext hI]
    exact isClosed_splitKernelIntersection r H hH
  have hu := Haar.compactOpenCoverUnimodularity hcover
  let μN : Measure r.ker := Measure.haar
  let μI : Measure I := Measure.haar
  have : μN.IsMulRightInvariant := hu.1 μN
  have : μI.IsMulRightInvariant := hu.2 I hc μI
  obtain ⟨ν, hν⟩ := compatibleMeasureExists I hc μN μI
  have : ν.Regular := hν.regular
  let J := splitKernelValueIntegral r H I hI σ LinearMap.id hT s hrs hr hs hsH ν
  have hinv : ∀ n : r.ker, J ∘ₗ compactInduced H σ n = J := fun n => LinearMap.ext
    (splitKernelValueIntegral_translate r H I hI σ LinearMap.id hT s hrs hr hs hsH ν
      hν.right_invariant n)
  let p := Jacquet.lift _ _ J hinv
  have hi : Function.Injective (splitKernelValueDescent r H σ LinearMap.id hT) := by
    intro x y hxy
    obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
    obtain ⟨w, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
    exact congrArg (Representation.Coinvariants.mk _) (show v = w from hxy)
  have hb : Function.Bijective p := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨f, rfl⟩ := Jacquet.mk_surjective _ _ z
      exact (Jacquet.mk_eq_zero _ _ f).mpr (splitKernelValueIntegral_mem_ker r H I hI σ
        LinearMap.id hT s hsH hrs hr hs hH hσ ν hBasis μN μI hν hi f hz)
    · intro v
      obtain ⟨f, hf⟩ := splitKernelValueIntegral_surjective r H I hI σ LinearMap.id hT s hsH
        hrs hr hs hH hσ ν hBasis μN μI hν Function.surjective_id v
      exact ⟨Jacquet.mk _ _ f, hf⟩
  refine ⟨LinearEquiv.ofBijective p hb, ?_⟩
  intro φ hφ A f g hfg
  let b := quotientAutomorphism I φ hφ
  let t := splitKernelValueSimple r H I hI σ LinearMap.id hT s hrs hr hs hsH
  have ht : (t g).comp b b.continuous.measurable = (t f).map A := by
    ext q
    induction q using Quotient.inductionOn with
    | h n => exact hfg n
  have h := AlgebraicIntegral.integral_linearMap (t f)
    (splitKernelValueSimple_finMeasSupp r H I hI σ LinearMap.id hT s hrs hr hs hsH ν f) A
  rw [← ht, AlgebraicIntegral.integral_comp, show b = quotientAutomorphism I φ hφ from rfl,
    hν.map_quotientAutomorphism I hc φ hφ, algebraicIntegral_smul_measure] at h
  change _ • J g = (mulEquivHaarChar φ : ℂ) • A (J f)
  change (((mulEquivHaarChar (subgroupAutomorphism I φ hφ) / mulEquivHaarChar φ : ℝ≥0) : ℝ) : ℂ) •
    J g = A (J f) at h
  rw [← h, smul_smul]
  push_cast
  rw [mul_div_cancel₀ _ (by exact_mod_cast (mulEquivHaarChar_pos φ).ne')]

end Integration

open InducedSections
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M L N : SourceSpace F}
  (C : SourceLevi M L) (D : SourceLevi M N) (x : rationalPoints M.G) (E : Transport C D x)

private abbrev lev := pointImage (C.L.levi ≫ C.L.incl)
private abbrev rad := pointImage (C.L.radical ≫ C.L.incl)
private abbrev back := D.L.incl ≫ (M.G.innerIso x).inv
private abbrev meet := orbitUnipotentIntersection (rad C) (rad D) x⁻¹
private abbrev cut := orbitKernelIntersection (decomp C) (rad D) x⁻¹

local notation "G₀" => rationalPoints M.G

private theorem point_ext {f g : L.G ⟶ M.G}
    (h : ∀ m, rationalPoints.map f m = rationalPoints.map g m) : f = g := by
  have := L.D.reductive.smooth
  have := Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
    F L.G.X.left L.G.X.hom
  apply Grp.hom_ext
  exact Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (reductiveRationalPointDensity F L.G L.D.reductive) h

include E in
private theorem embeddings : C.L.levi ≫ C.L.incl = (E.e.hom ≫ D.L.levi) ≫ back D x := by
  apply point_ext
  intro m
  have he := E.conjugates m
  rw [C.L.points, D.L.points, E.points] at he
  rw [back, ← innerIso_inv_hom]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc] at he ⊢
  rw [comp_innerIso_hom, constantPoint_self, inv_inv, mul_assoc, ← he, inv_mul_cancel_left]

omit [CharZero F] in
private theorem back_mem {P : GroupScheme (Spec (CommRingCat.of F))} (f : P ⟶ M.G) (y : G₀) :
    y ∈ pointImage (f ≫ (M.G.innerIso x).inv) ↔ (x⁻¹)⁻¹ * y * x⁻¹ ∈ pointImage f := by
  have he (u : rationalPoints P) : rationalPoints.map (f ≫ (M.G.innerIso x).inv) u =
      x⁻¹ * rationalPoints.map f u * x := by
    rw [← innerIso_inv_hom]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
    rw [comp_innerIso_hom, constantPoint_self, inv_inv]
  rw [inv_inv]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u, ?_⟩
    rw [he]; group
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [he, hu]; group

omit [CharZero F] in
private theorem back_rad (y : G₀) : y ∈ pointImage (D.L.radical ≫ back D x) ↔
    (x⁻¹)⁻¹ * y * x⁻¹ ∈ rad D := by
  rw [back, ← Category.assoc]
  exact back_mem x _ y

include E in
omit [CharZero F] in
private theorem levi_mem (y : G₀) : y ∈ lev C ↔ (x⁻¹)⁻¹ * y * x⁻¹ ∈ lev D := by
  rw [inv_inv]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨E.f m, ?_⟩
    rw [← C.L.points, ← D.L.points, E.conjugates, mul_inv_cancel_right]
  · rintro ⟨m, hm⟩
    refine ⟨E.f.symm m, ?_⟩
    apply mul_left_cancel (a := x)
    rw [← C.L.points, E.conjugates, E.f.apply_symm_apply, D.L.points, hm, inv_mul_cancel_right]

include E in
private theorem intersection : ∀ y ∈ rad C, (x⁻¹)⁻¹ * y * x⁻¹ ∈ parabolic D →
    (x⁻¹)⁻¹ * y * x⁻¹ ∈ rad D := by
  have hp : IsParabolicSubgroup (back D x) := D.L.parabolic.comp_iso (M.G.innerIso x).symm
  obtain ⟨χ,hP,hL⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical M.D.reductive C.L.parabolic C.L.rational
  obtain ⟨ψ,hQ,hN⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical M.D.reductive hp (D.L.rational.iso_comp E.e)
  have hU := Dynamic.range_comp_radical_eq_unipotent_of_reductive M.D.reductive χ C.L.incl
    ⟨C.L.parabolic.isClosedSubgroup.mono_overHom, hP⟩ C.L.radical C.L.unipotent.1
  have hV := Dynamic.range_comp_radical_eq_unipotent_of_reductive M.D.reductive ψ (back D x)
    ⟨hp.isClosedSubgroup.mono_overHom, hQ⟩ D.L.radical D.L.unipotent.1
  have hZ : Dynamic.centralizer ψ ≤ Dynamic.centralizer χ := by
    rw [← hN, ← hL, embeddings C D x E]
  intro y hy h
  rw [← back_rad]
  rw [← back_mem] at h
  change y ∈ (SubgroupFunctor.range (C.L.radical ≫ C.L.incl)).carrier (Over.mk (𝟙 _)) at hy
  change y ∈ (SubgroupFunctor.range (back D x)).carrier (Over.mk (𝟙 _)) at h
  change y ∈ (SubgroupFunctor.range (D.L.radical ≫ back D x)).carrier (Over.mk (𝟙 _))
  rw [hU] at hy
  rw [hQ] at h
  rw [hV]
  exact Dynamic.mem_unipotent_of_mem_unipotent_of_mem_parabolic χ ψ hZ hy h

private abbrev modulus (l : lev C) : ℝ≥0 := HaarModulus.closedRestrictCharacter (rad C)
  (radicalClosed C) (lev C) (decomp C).levi_le_normalizer l

private abbrev commonModulus (l : lev C) : ℝ≥0 := HaarModulus.closedRestrictCharacter (meet C D x)
  (isClosed_orbitUnipotentIntersection (radicalClosed C) (radicalClosed D) x⁻¹) (lev C)
  (levi_le_normalizer_orbitUnipotentIntersection (decomp C) (decomp D) x⁻¹ (levi_mem C D x E)) l

private theorem balance (l : lev C) :
    modulus C l * modulus D (conjugationEquiv x⁻¹ (levi_mem C D x E) l) =
      commonModulus C D x E l ^ 2 := by
  have hp : IsParabolicSubgroup (back D x) := D.L.parabolic.comp_iso (M.G.innerIso x).symm
  have he := embeddings C D x E
  obtain ⟨T,a,ha⟩ := (splitComponentStatement F L.G L.D.reductive).1
  obtain ⟨r⟩ := parabolicRootPresentation.1 F M.G M.D.reductive _ _ T _ _ a
    C.L.parabolic C.L.rational ha
  obtain ⟨r'⟩ := parabolicRootPresentation.1 F M.G M.D.reductive _ _ T _ _ a hp
    (D.L.rational.iso_comp E.e) ha
  have hd : IsSemidirectDecomposition (pointImage (back D x)) (lev C)
      (pointImage (D.L.radical ≫ back D x)) := by
    rw [lev, he]
    exact isSemidirectDecomposition_pointImage _ _ _ hp.isClosedSubgroup D.L.unipotent
      (isIso_subgroupMultiplication_iso_comp E.e D.L.decomposition)
  have hc := isClosed_pointImage_comp (back D x) D.L.radical hp.isClosedSubgroup
    D.L.unipotent.1.isClosedSubgroup
  have := M.D.reductive.smooth
  have hs := Plancherel.parabolic_squaredModulusCompatibility_of_structural r r'
    relativeRootSystem centralSplitTorusCharacter M.D.reductive he C.L.unipotent D.L.unipotent
    (decomp C) (radicalClosed C) hd hc
  have h := (Plancherel.StandardIntertwining.squaredModulusCompatibility_iff (decomp C)
    (radicalClosed C) hd hc).mp hs l
  rw [closedRestrictCharacter_conj x⁻¹ (back_rad D x) (levi_mem C D x E) (radicalClosed D) hc
    (decomp D).levi_le_normalizer hd.levi_le_normalizer] at h
  have hEq : rad C ⊓ pointImage (D.L.radical ≫ back D x) = meet C D x := by
    ext y
    rw [Subgroup.mem_inf, meet, mem_orbitUnipotentIntersection, back_rad]
  refine h.trans ?_
  unfold commonModulus
  congr 4

private theorem centralizes_levi {y : G₀}
    (h : ∀ m, y * C.L.chart.i m * y⁻¹ = C.L.chart.i m) : y ∈ lev C := by
  let i := C.L.levi ≫ C.L.incl
  have hi : i ≫ (M.G.innerIso y).hom = i := by
    apply point_ext
    intro m
    have hm := h m
    rw [C.L.points] at hm
    rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc,
      comp_innerIso_hom, constantPoint_self]
    exact hm
  obtain ⟨χ,_,hL⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical M.D.reductive C.L.parabolic C.L.rational
  have hr : SubgroupFunctor.range χ ≤ SubgroupFunctor.range i := by
    rw [show SubgroupFunctor.range i = _ from hL]
    exact Dynamic.range_le_centralizer χ
  have hχ : χ ≫ (M.G.innerIso y).hom = χ := by
    obtain ⟨a,ha⟩ := SubgroupFunctor.mem_range.mp
      (hr _ ((SubgroupFunctor.mem_range (f := χ) (x := χ.hom.hom)).mpr ⟨𝟙 _, Category.id_comp _⟩))
    apply Grp.hom_ext
    rw [Grp.comp_hom_hom, ← ha, Category.assoc, ← Grp.comp_hom_hom, hi]
  have hy := Dynamic.mem_centralizer_of_comp_innerIso_hom_eq χ hχ
  rw [← hL] at hy
  exact hy

private theorem inner_multiple {G : Type*} [Group G] (f : G → G) {n : ℕ} {a : G}
    (h : ∀ g, f^[n] g = a * g * a⁻¹) (k : ℕ) (g : G) :
    f^[n*k] g = a ^ k * g * (a ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, h, ih, pow_succ']
    group

open private InducedSections.ad_mul InducedSections.ad_levi from
  Langlands.Stabilization.Local.WeightedPadic.InducedModulus

private theorem inner_origin : ∃ k : ℕ, 0 < k ∧ ∃ l : lev C, ∀ g : G₀,
    (originAd C : G₀ → G₀)^[k] g = (l : G₀) * g * (l : G₀)⁻¹ := by
  obtain ⟨n,hn,z,hz⟩ := (TwistedIwasawa.twistedIwasawa M).1
  obtain ⟨k,hk,w,hw⟩ := (TwistedIwasawa.twistedIwasawa L).1
  let f : G₀ → G₀ := originAd C
  let σ : G₀ → G₀ := rationalPoints.mapEquiv M.α
  have h : ∀ j : ℕ, ∃ t : G₀, ∀ g, f^[j] g = t * σ^[j] g * t⁻¹ := by
    intro j
    induction j with
    | zero => exact ⟨1, fun g => by simp⟩
    | succ j ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨t * σ^[j] C.L.z, fun g => ?_⟩
      have hm := eq_mul_inv_of_mul_eq (InducedSections.ad_mul (H := M) C.L.chart.ambient C.L.z g)
      change f g = C.L.z * σ g * C.L.z⁻¹ at hm
      have hm' : ∀ u v, σ^[j] (u * v) = σ^[j] u * σ^[j] v :=
        iterate_map_mul (rationalPoints.mapEquiv M.α) j
      rw [Function.iterate_succ_apply, ht, hm, hm', hm', Function.iterate_succ_apply]
      have hi : σ^[j] C.L.z⁻¹ = (σ^[j] C.L.z)⁻¹ := by
        exact iterate_map_inv (rationalPoints.mapEquiv M.α) j C.L.z
      rw [hi]; group
  obtain ⟨t,ht⟩ := h n
  have hn' : ∀ g, f^[n] g = t * z * g * (t * z)⁻¹ := by
    intro g
    rw [ht, show σ^[n] g = _ from hz g]; group
  have hs : Function.Semiconj C.L.chart.i (rationalPoints.mapEquiv L.α) f := by
    intro m
    have he := InducedSections.ad_mul (H := L) C.L.chart.levi 1 m
    rw [mul_one, one_mul] at he
    exact (congrArg C.L.chart.i he.symm).trans (InducedSections.ad_levi C m)
  let a := (t * z) ^ k
  let b := C.L.chart.i (w ^ n)
  have hb : b ∈ lev C := ⟨w ^ n, (C.L.points _).symm⟩
  have hy : b⁻¹ * a ∈ lev C := by
    apply centralizes_levi
    intro m
    have he := (hs.iterate_right (k * n)) m
    rw [inner_multiple _ hw n, map_mul, map_mul, map_inv, Nat.mul_comm k n,
      inner_multiple f hn' k] at he
    change b * C.L.chart.i m * b⁻¹ = a * C.L.chart.i m * a⁻¹ at he
    rw [mul_inv_rev, mul_assoc b⁻¹ a, mul_assoc b⁻¹, ← mul_assoc (a * _), ← he]
    group
  have ha := (lev C).mul_mem hb hy
  rw [mul_inv_cancel_left] at ha
  exact ⟨n*k, Nat.mul_pos hn hk, ⟨a,ha⟩, inner_multiple f hn' k⟩

private abbrev ker := (decomp C).projection.ker
private abbrev ambient (n : ker C) : G₀ := ((n : parabolic C) : G₀)

local instance chartLoc : LocallyCompactSpace C.L.chart.U := C.L.chart.closed.locallyCompactSpace

private abbrev chartEquiv : C.L.chart.U ≃ₜ* rad C := subgroupCongrContinuous C.L.range
private abbrev kerEquiv : ker C ≃ₜ* C.L.chart.U :=
  (projectionKerEquiv (decomp C)).trans (chartEquiv C).symm

omit [CharZero F] in
private theorem in_cut (n : ker C) : n ∈ cut C D x ↔
    ∃ u : D.L.chart.U, x⁻¹ * (u : G₀) * x = ambient C n := by
  rw [cut, mem_orbitKernelIntersection, inv_inv]
  constructor
  · intro h
    refine ⟨(chartEquiv D).symm ⟨_,h⟩, ?_⟩
    change x⁻¹ * (x * ambient C n * x⁻¹) * x = _
    group
  · rintro ⟨u,hu⟩
    change x * ambient C n * x⁻¹ ∈ rad D
    rw [← hu, ← mul_assoc x _ x, mul_inv_cancel_left, mul_inv_cancel_right]
    exact (chartEquiv D u).property

section Scales
variable [LocallyCompactSpace (ker C)] [LocallyCompactSpace (cut C D x)]

include E in
/-- Lift the first radical automorphism to the projection kernel. The induced
map on its intersection with the other radical has the geometric mean scale. -/
private theorem scales (θ : G₀ → G₀) (hinj : Function.Injective θ)
    (hpow : ∃ k : ℕ, 0 < k ∧ ∃ l : lev C, ∀ g : G₀, θ^[k] g = (l : G₀) * g * (l : G₀)⁻¹)
    (a : C.L.chart.U ≃ₜ* C.L.chart.U) (b : D.L.chart.U ≃ₜ* D.L.chart.U)
    (ha : ∀ u, (a u : G₀) = θ u)
    (hb : ∀ u, x⁻¹ * (b u : G₀) * x = θ (x⁻¹ * (u : G₀) * x))
    {r s : ℝ≥0} (hr : mulEquivHaarChar a = r^2) (hs : mulEquivHaarChar b = s^2) :
    ∃ (φ : ker C ≃ₜ* ker C) (hφ : ∀ n, φ n ∈ cut C D x ↔ n ∈ cut C D x),
      (∀ n, ambient C (φ n) = θ (ambient C n)) ∧ mulEquivHaarChar φ = r^2 ∧
      mulEquivHaarChar (subgroupAutomorphism (cut C D x) φ hφ) = r*s := by
  let φ := ((kerEquiv C).trans a).trans (kerEquiv C).symm
  have hA : Function.Semiconj (ambient C) φ θ := fun n => ha (kerEquiv C n)
  have hφ : ∀ n, φ n ∈ cut C D x ↔ n ∈ cut C D x := by
    intro n
    rw [in_cut, in_cut, hA n]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨u,rfl⟩ := b.surjective v
      exact ⟨u, hinj ((hb u).symm.trans hv)⟩
    · rintro ⟨u,hu⟩
      exact ⟨b u, (hb u).trans (congrArg θ hu)⟩
  have hra : mulEquivHaarChar φ = r^2 := (mulEquivHaarChar_trans_symm _ _).trans hr
  refine ⟨φ,hφ,hA,hra,?_⟩
  obtain ⟨k,hk,l,hl⟩ := hpow
  let ψ := subgroupAutomorphism (cut C D x) φ hφ
  have hB : Function.Semiconj (fun u : D.L.chart.U => x⁻¹ * (u : G₀) * x) b θ := hb
  have hI : Function.Semiconj (fun n : cut C D x => ambient C n) ψ θ :=
    fun n => hA n
  have h1 : (r^2) ^ k = modulus C l := by
    rw [← hra, ← mulEquivHaarChar_iterateEquiv]
    exact mulEquivHaarChar_eq_closedNormalizerCharacter _ (radicalClosed C)
      ⟨l.val, (decomp C).levi_le_normalizer l.property⟩ (projectionKerEquiv (decomp C)) _
      (fun n => by rw [iterateEquiv_apply]; exact ((hA.iterate_right k) n).trans (hl _))
  have h2 : (s^2) ^ k = modulus D (conjugationEquiv x⁻¹ (levi_mem C D x E) l) := by
    rw [← hs, ← mulEquivHaarChar_iterateEquiv]
    let m := conjugationEquiv x⁻¹ (levi_mem C D x E) l
    refine mulEquivHaarChar_eq_closedNormalizerCharacter _ (radicalClosed D)
      ⟨m.val, (decomp D).levi_le_normalizer m.property⟩ (chartEquiv D) _ (fun u => ?_)
    rw [iterateEquiv_apply]
    have h := ((hB.iterate_right k) u).trans (hl _)
    change x⁻¹ * ((b^[k] u) : G₀) * x = l.val * (x⁻¹ * u.val * x) * (l.val)⁻¹ at h
    change (b^[k] u : G₀) = ((x⁻¹)⁻¹ * l.val * x⁻¹) * u.val * ((x⁻¹)⁻¹ * l.val * x⁻¹)⁻¹
    calc
      _ = x * (x⁻¹ * ((b^[k] u) : G₀) * x) * x⁻¹ := by group
      _ = _ := by rw [h]; group
  have h3 : mulEquivHaarChar ψ ^ k = commonModulus C D x E l := by
    rw [← mulEquivHaarChar_iterateEquiv]
    exact mulEquivHaarChar_eq_closedNormalizerCharacter _
      (isClosed_orbitUnipotentIntersection (radicalClosed C) (radicalClosed D) x⁻¹)
      ⟨l.val, levi_le_normalizer_orbitUnipotentIntersection (decomp C) (decomp D) x⁻¹
        (levi_mem C D x E) l.property⟩ (orbitKernelIntersectionEquiv (decomp C) (rad D) x⁻¹) _
      (fun n => by rw [iterateEquiv_apply]; exact ((hI.iterate_right k) n).trans (hl _))
  change mulEquivHaarChar ψ = _
  apply (pow_left_inj₀ zero_le zero_le hk.ne').mp
  apply (pow_left_inj₀ zero_le zero_le two_ne_zero).mp
  rw [h3, ← balance, ← h1, ← h2, ← mul_pow, ← mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

end Scales

private abbrev parClosed := isClosed_pointImage C.L.incl C.L.parabolic.isClosedSubgroup
private abbrev projContinuous := continuous_projection_pointImage C.L.incl C.L.levi C.L.radical
  C.L.parabolic C.L.rational C.L.unipotent C.L.decomposition

omit [CharZero F] in
private theorem nonarch (M : SourceSpace F) : NonarchimedeanGroup (rationalPoints M.G) where
  is_nonarchimedean U hU := by
    obtain ⟨K, _, hK⟩ :=
      ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (rationalPoints M.G)).mp
        Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨K, hK⟩

omit [CharZero F] in
private theorem cover (n : ker C) : ∃ K : OpenSubgroup (ker C),
    IsCompact (K : Set (ker C)) ∧ n ∈ K := by
  have := nonarch M
  have : NonarchimedeanGroup (rad C) :=
    nonarchimedeanGroup_of_isInducing (rad C).subtype Topology.IsInducing.subtypeVal
  have : LocallyCompactSpace (rad C) := (radicalClosed C).locallyCompactSpace
  let e := projectionKerEquiv (decomp C)
  obtain ⟨K,hK,hn⟩ := exists_compactOpen_mem_of_isLimitOfCompactSubgroups (rad C)
    (isLimitOfCompactSubgroups_pointImage_radical C.L.incl C.L.radical
      C.L.parabolic.isClosedSubgroup C.L.unipotent.1) (e n)
  exact ⟨OpenSubgroup.comap e.toMonoidHom e.continuous K,
    e.toHomeomorph.isClosedEmbedding.isCompact_preimage hK, hn⟩

variable (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G))

open private InducedSections.halfOnParabolic from
  Langlands.Stabilization.Local.WeightedPadic.InducedSections

omit [CharZero F] in
private theorem coefficient_apply (p : parabolic D) (v : π) :
    coefficient D π p v = ((D.L.chart.root ((leviEquiv D).symm ((decomp D).projection p)) : ℂ) /
      (D.L.chart.root 1 : ℂ)) • π.representation ((leviEquiv D).symm ((decomp D).projection p)) v := by
  rw [← InducedSections.halfOnParabolic]
  rfl

omit [CharZero F] in
private theorem smooth_fiber : IsSmooth (fiber C D x π) := by
  apply isSmooth_comp _ (continuous_stabilizerToInducing _ _ _)
  apply (isSmooth_twist_iff _ _ (HaarModulus.isOpen_ker_closedHalfCharacter _
    (radicalClosed D) _ (decomp D).le_normalizer)).mpr
  exact isSmooth_comp _ (projContinuous D) (SmoothRep.pullback (leviEquiv D).symm π).isSmooth

omit [CharZero F] in
private theorem root_ne_zero (m : rationalPoints L.G) : (C.L.chart.root m : ℂ) ≠ 0 := by
  exact_mod_cast (C.L.chart.positive m).ne'

include E in
private theorem trivial_fiber (h : stabilizer C D x) (hh : (h : parabolic C) ∈ ker C) (v : π) :
    fiber C D x π h v = v := by
  let p := Geometric.stabilizerToInducing (parabolic D) (parabolic C) x⁻¹ h
  have hp : (decomp D).projection p = 1 := by
    rw [(decomp D).projection_eq_one_iff]
    change (x⁻¹)⁻¹ * (h.val : G₀) * ((x⁻¹)⁻¹)⁻¹ ∈ rad D
    rw [inv_inv x⁻¹]
    exact intersection C D x E h.val ((mem_projection_ker (decomp C) h.val).mp hh)
      ((mem_orbitStabilizer (parabolic D) (parabolic C) x⁻¹ h.val).mp h.property)
  change coefficient D π p v = v
  rw [coefficient_apply, hp, map_one, div_self (root_ne_zero D 1), one_smul, map_one]
  rfl

include E in
omit [CharZero F] in
private theorem stab_levi (l : lev C) :
    Subgroup.inclusion (decomp C).levi_le l ∈ stabilizer C D x :=
  orbitLevi_mem (decomp C) x⁻¹ (fun y hy => (decomp D).levi_le ((levi_mem C D x E y).mp hy)) l

private abbrev space := Jacquet.Coinvariants (action C D x π) (ker C)
private abbrev mk := Jacquet.mk (action C D x π) (ker C)

/-- The evaluation rule for the isomorphism given by integration. -/
private def Integrates (e : space C D x π ≃ₗ[ℂ] π) : Prop :=
  ∀ (θ : G₀ → G₀), Function.Injective θ →
    (∃ k : ℕ, 0 < k ∧ ∃ l : lev C, ∀ g : G₀, θ^[k] g = (l : G₀) * g * (l : G₀)⁻¹) →
    ∀ (a : C.L.chart.U ≃ₜ* C.L.chart.U) (b : D.L.chart.U ≃ₜ* D.L.chart.U),
    (∀ u, (a u : G₀) = θ u) → (∀ u, x⁻¹ * (b u : G₀) * x = θ (x⁻¹ * (u : G₀) * x)) →
    ∀ (r s : ℝ≥0), mulEquivHaarChar a = r^2 → mulEquivHaarChar b = s^2 →
    ∀ (B : Module.End ℂ π) (v w : Sections C D x π),
    (∀ n n' : ker C, ambient C n' = θ (ambient C n) →
      value C D x π w n' = (s : ℂ) • B (value C D x π v n)) →
    e (mk C D x π w) = (r : ℂ) • B (e (mk C D x π v))

private def IntegralLaw [LocallyCompactSpace (ker C)] [LocallyCompactSpace (cut C D x)]
    (e : space C D x π ≃ₗ[ℂ] π) : Prop :=
  ∀ (φ : ker C ≃ₜ* ker C) (hφ : ∀ n, φ n ∈ cut C D x ↔ n ∈ cut C D x)
    (B : Module.End ℂ π) (v w : Sections C D x π),
    (∀ n : ker C, value C D x π w (φ n) = B (value C D x π v n)) →
    (mulEquivHaarChar (subgroupAutomorphism (cut C D x) φ hφ) : ℂ) • e (mk C D x π w) =
      (mulEquivHaarChar φ : ℂ) • B (e (mk C D x π v))

include E in
private theorem integralLaw [LocallyCompactSpace (ker C)] [LocallyCompactSpace (cut C D x)] :
    ∃ e, IntegralLaw C D x π e := by
  have := nonarch M
  have : LocallyCompactSpace (parabolic C) := (parClosed C).locallyCompactSpace
  have H := comparison (decomp C).projection (Subgroup.inclusion (decomp C).levi_le)
    (decomp C).projection_levi (projContinuous C) (continuous_levi_inclusion (decomp C))
    (stabilizer C D x) (isClosed_orbitStabilizer (parabolic D) (parabolic C) (parClosed D) x⁻¹)
    (stab_levi C D x E) (cut C D x)
    (orbitKernelIntersection_iff (decomp C) x⁻¹ (decomp D).unipotent_le (intersection C D x E))
    (fiber C D x π) (smooth_fiber C D x π) (trivial_fiber C D x E π)
    (projection_ker_compactOpenBasis (decomp C) (parClosed C) (radicalClosed C)) (cover C)
  obtain ⟨e, he⟩ := H
  refine ⟨e, ?_⟩
  intro φ hφ B v w h
  exact he φ hφ B v w h

private theorem cancelScale {V : Type u} [AddCommGroup V] [Module ℂ V]
    {d c r s : ℝ≥0} (hc : 0 < c) (hd : d = r^2) (he : c = r*s)
    (B : Module.End ℂ V) (v w : V)
    (h : (c : ℂ) • w = (d : ℂ) • ((s : ℂ) • B) v) : w = (r : ℂ) • B v := by
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  apply smul_right_injective V hn
  dsimp only
  rw [h, hd, he, LinearMap.smul_apply, smul_smul, smul_smul]
  push_cast
  rw [sq, mul_assoc, mul_assoc, mul_comm (s : ℂ) (r : ℂ)]

include E in
private theorem integrateStep [hk : LocallyCompactSpace (ker C)] [hi : LocallyCompactSpace (cut C D x)]
    (e : space C D x π ≃ₗ[ℂ] π) (he : IntegralLaw C D x π e) : Integrates C D x π e := by
  intro θ hinj hpow a b ha hb r s hr hs B v w hv
  have H := @scales F _ _ _ _ _ M L N C D x E hk hi θ hinj hpow a b ha hb r s hr hs
  obtain ⟨φ,hφ,hA,h1,h2⟩ := H
  have h := he φ hφ ((s : ℂ) • B) v w (fun n => hv n (φ n) (hA n))
  have hpos := mulEquivHaarChar_pos (subgroupAutomorphism (cut C D x) φ hφ)
  exact cancelScale hpos h1 h2 B (e (mk C D x π v)) (e (mk C D x π w)) h

include E in
private theorem integrates : ∃ e, Integrates C D x π e := by
  have : LocallyCompactSpace (parabolic C) := (parClosed C).locallyCompactSpace
  have hk : LocallyCompactSpace (ker C) :=
    (isClosed_projection_ker (decomp C) (radicalClosed C)).locallyCompactSpace
  have hi : LocallyCompactSpace (cut C D x) :=
    (isClosed_orbitKernelIntersection (decomp C) (rad D) (radicalClosed D) x⁻¹).locallyCompactSpace
  have H := @integralLaw F _ _ _ _ _ M L N C D x E π hk hi
  obtain ⟨e,he⟩ := H
  exact ⟨e, @integrateStep F _ _ _ _ _ M L N C D x E π hk hi e he⟩

omit [CharZero F] in
private theorem chartScale (m : rationalPoints L.G) :
    mulEquivHaarChar (C.L.chart.adU m) = C.L.chart.root m ^ 2 := by
  have : TopologicalSpace.MetrizableSpace (rationalPoints M.G) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace C.L.chart.U :=
    TopologicalSpace.PseudoMetrizableSpace.subtype (C.L.chart.U : Set (rationalPoints M.G))
  exact haarScale C.L.chart.du _ _ (C.L.chart.positive m) (C.L.chart.modulus m)

private abbrev ordinaryU (m : rationalPoints L.G) :=
  (C.L.chart.adU 1).symm.trans (C.L.chart.adU m)

omit [CharZero F] in
private theorem ordinaryScale (m : rationalPoints L.G) :
    mulEquivHaarChar (ordinaryU C m) = (C.L.chart.root m / C.L.chart.root 1) ^ 2 := by
  rw [ordinaryU, mulEquivHaarChar_trans, mulEquivHaarChar_symm, chartScale, chartScale,
    div_pow, div_eq_mul_inv, mul_comm]

omit [CharZero F] in
private theorem ordinaryU_apply (m : rationalPoints L.G) (u : C.L.chart.U) :
    (ordinaryU C m u : G₀) = C.L.chart.i m * u.val * (C.L.chart.i m)⁻¹ := by
  obtain ⟨v,rfl⟩ := (C.L.chart.adU 1).surjective u
  rw [ordinaryU, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.symm_apply_apply,
    C.L.chart.restrict, C.L.chart.restrict, C.L.origin, C.L.origin, map_one, one_mul]
  exact DFunLike.congr_fun ((rationalTwist M.α).ad_left C.L.z (C.L.chart.i m)) v.val

omit [CharZero F] in
private theorem originU_apply (u : C.L.chart.U) :
    (C.L.chart.adU 1 u : G₀) = originAd C u := by
  rw [C.L.chart.restrict, C.L.origin, map_one, one_mul]
  rfl

include E in
omit [CharZero F] in
private theorem origin_compat (u : D.L.chart.U) :
    x⁻¹ * (D.L.chart.adU E.a u : G₀) * x = originAd C (x⁻¹ * (u : G₀) * x) := by
  have hb : (D.L.chart.adU E.a u : G₀) * D.L.chart.j E.a =
      D.L.chart.j E.a * rationalPoints.mapEquiv M.α u := by
    rw [D.L.chart.restrict]
    exact InducedSections.ad_mul (H := M) D.L.chart.ambient _ _
  have hz : x * C.L.z = D.L.chart.j E.a * rationalPoints.mapEquiv M.α x := by
    rw [D.L.origin, E.origin]
  apply mul_right_cancel (b := C.L.z)
  rw [originAd, InducedSections.ad_mul (H := M), mul_assoc _ x, hz, map_mul, map_mul, map_inv,
    show C.L.z = x⁻¹ * (D.L.chart.j E.a * rationalPoints.mapEquiv M.α x) from
      (inv_mul_eq_iff_eq_mul.mpr hz.symm).symm, ← mul_assoc _ (D.L.chart.j E.a),
    mul_assoc x⁻¹ _ (D.L.chart.j E.a), hb]
  group

private abbrev twistOp (A : Module.End ℂ π) : Module.End ℂ π :=
  (M.D.ω x : ℂ) • (π.representation E.a).comp A

include E in
omit [CharZero F] in
private theorem origin_value (A : Module.End ℂ π) (T : Module.End ℂ (Sections C D x π))
    (hT : AtOrigin C D x π A T) (v : Sections C D x π) (n n' : ker C)
    (h : ambient C n' = originAd C (ambient C n)) :
    value C D x π (T v) n' = (D.L.chart.root E.a : ℂ) •
      twistOp C D x E π A (value C D x π v n) := by
  have hn : M.D.ω (ambient C n) = 1 := C.measures.radical (kerEquiv C n).property
  have he : x * ambient C n' * C.L.z = D.L.chart.i E.a * ((1 : D.L.chart.U) : G₀) * D.L.z *
      rationalPoints.mapEquiv M.α (x * ambient C n) := by
    rw [h, mul_assoc, originAd, InducedSections.ad_mul (H := M), ← mul_assoc, E.origin,
      Subgroup.coe_one, mul_one, map_mul, mul_assoc]
  have ht := hT v n' E.a 1 n he
  change value C D x π (T v) n' = ((M.D.ω (x * ambient C n) : ℂ) * _) • _ at ht
  rw [ht, map_mul, hn, mul_one, twistOp, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_smul, mul_comm]

include E in
private theorem integrates_origin (e : space C D x π ≃ₗ[ℂ] π) (he : Integrates C D x π e)
    (A : Module.End ℂ π) (T : Module.End ℂ (Sections C D x π)) (hT : AtOrigin C D x π A T)
    (v : Sections C D x π) :
    e (mk C D x π (T v)) = (C.L.chart.root 1 : ℂ) • twistOp C D x E π A (e (mk C D x π v)) :=
  he (originAd C) (originAd C).injective (inner_origin C) (C.L.chart.adU 1) (D.L.chart.adU E.a)
    (originU_apply C) (origin_compat C D x E) _ _ (chartScale C 1) (chartScale D E.a)
    (twistOp C D x E π A) v (T v) (origin_value C D x E π A T hT v)

private abbrev leviPoint := leviToParabolicPoints C.L.incl C.L.levi

include E in
omit [CharZero F] in
private theorem ordinary_compat (m : rationalPoints L.G) (u : D.L.chart.U) :
    x⁻¹ * (ordinaryU D (E.f m) u : G₀) * x =
      C.L.chart.i m * (x⁻¹ * u.val * x) * (C.L.chart.i m)⁻¹ := by
  rw [ordinaryU_apply, show D.L.chart.i (E.f m) = x * C.L.chart.i m * x⁻¹ by
    rw [E.conjugates, mul_inv_cancel_right]]
  group

include E in
omit [CharZero F] in
private theorem ordinary_value (m : rationalPoints L.G) (v : Sections C D x π) (n n' : ker C)
    (h : ambient C n' = C.L.chart.i m * ambient C n * (C.L.chart.i m)⁻¹) :
    value C D x π (action C D x π (leviPoint C m) v) n' =
      ((D.L.chart.root (E.f m) / D.L.chart.root 1 : ℝ≥0) : ℂ) •
        π.representation (E.f m) (value C D x π v n) := by
  let l : stabilizer C D x := ⟨leviPoint C m, stab_levi C D x E (leviEquiv C m)⟩
  let p := Geometric.stabilizerToInducing (parabolic D) (parabolic C) x⁻¹ l
  have hp : (decomp D).projection p = leviEquiv D (E.f m) := by
    have hp' : p = Subgroup.inclusion (decomp D).levi_le (leviEquiv D (E.f m)) := by
      apply Subtype.ext
      change (x⁻¹)⁻¹ * rationalPoints.map (C.L.levi ≫ C.L.incl) m * ((x⁻¹)⁻¹)⁻¹ =
        rationalPoints.map (D.L.levi ≫ D.L.incl) (E.f m)
      rw [inv_inv, ← C.L.points, ← D.L.points, E.conjugates, mul_inv_cancel_right]
    rw [hp']
    exact (decomp D).projection_levi _
  have hl : (n' : parabolic C) * leviPoint C m = l.val * n.val := by
    apply Subtype.ext
    change ambient C n' * rationalPoints.map (C.L.levi ≫ C.L.incl) m =
      rationalPoints.map (C.L.levi ≫ C.L.incl) m * ambient C n
    rw [h, ← C.L.points, inv_mul_cancel_right]
  change eval (stabilizer C D x) (fiber C D x π) v.val (n'.val * leviPoint C m) = _
  rw [hl, eval_covariant]
  change coefficient D π p (value C D x π v n) = _
  rw [coefficient_apply, hp, ContinuousMulEquiv.symm_apply_apply]
  push_cast
  rfl

include E in
omit [CharZero F] in
private theorem integrates_ordinary (e : space C D x π ≃ₗ[ℂ] π) (he : Integrates C D x π e)
    (m : rationalPoints L.G) (v : Sections C D x π) :
    e (mk C D x π (action C D x π (leviPoint C m) v)) =
      ((C.L.chart.root m : ℂ) / (C.L.chart.root 1 : ℂ)) • π.representation (E.f m) (e (mk C D x π v)) := by
  have hpow : ∃ k : ℕ, 0 < k ∧ ∃ l : lev C, ∀ g : G₀,
      (MulAut.conj (C.L.chart.i m) : G₀ → G₀)^[k] g = (l : G₀) * g * (l : G₀)⁻¹ := by
    refine ⟨1, Nat.one_pos, leviEquiv C m, fun g => ?_⟩
    rw [Function.iterate_one, MulAut.conj_apply, C.L.points]
    rfl
  have h := he (MulAut.conj (C.L.chart.i m)) (MulAut.conj _).injective hpow
    (ordinaryU C m) (ordinaryU D (E.f m)) (ordinaryU_apply C m) (ordinary_compat C D x E m)
    _ _ (ordinaryScale C m) (ordinaryScale D (E.f m)) (π.representation (E.f m))
    v (action C D x π (leviPoint C m) v) (ordinary_value C D x E π m v)
  push_cast at h
  exact h

open Spectral Generation

private theorem trace_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    [μG.IsMulLeftInvariant]
    {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ G V} {τ : Representation ℂ G W}
    (hσ : IsAdmissible σ) (hτ : IsAdmissible τ) (B : Module.End ℂ V) (A : Module.End ℂ W)
    (e : V ≃ₗ[ℂ] W) {S : Type u} (q : S → V) (hq : Function.Surjective q)
    (hi : ∀ m v, e (σ m (q v)) = τ m (e (q v))) (ho : ∀ v, e (B (q v)) = A (e (q v))) :
    BaseChange.twistedDistribution μG σ hσ B = BaseChange.twistedDistribution μG τ hτ A := by
  let i : σ.Equiv τ := Representation.Equiv.mk e (by
    intro m
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := hq y
    exact hi m v)
  have hc : i.toLinearEquiv.conj B = A := by
    apply LinearMap.ext
    intro w
    obtain ⟨y,rfl⟩ := e.surjective w
    obtain ⟨v,rfl⟩ := hq y
    change e (B (e.symm (e (q v)))) = A (e (q v))
    rw [e.symm_apply_apply, ho]
  have ht := BaseChange.twistedDistribution_eq_of_equivalent μG hσ hτ i B
  rw [hc] at ht
  exact ht.symm

private theorem normalize {V W : Type u} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) {y z : V} {w : W}
    {a b : ℂ} (hab : a * b = 1) (hy : y = a • z) (hz : e z = b • w) : e y = w := by
  rw [hy, map_smul, hz, smul_smul, hab, one_smul]

private def Computes (A : Module.End ℂ π) (hπ : π.IsAdmissible) (U : Subgroup (parabolic C)) : Prop :=
  let R := action C D x π
  let q := Jacquet.mk R U
  ∀ (T : Module.End ℂ (Sections C D x π))
    (σ : Representation ℂ (rationalPoints L.G) (Jacquet.Coinvariants R U))
    (hσ : IsAdmissible σ) (B : Module.End ℂ (Jacquet.Coinvariants R U)),
    AtOrigin C D x π A T →
    (∀ m v, σ m (q v) = ((C.L.chart.root 1 : ℂ) / (C.L.chart.root m : ℂ)) •
      q (R (leviPoint C m) v)) →
    (∀ v, B (q v) = (C.L.chart.root 1 : ℂ)⁻¹ • q (T v)) →
    BaseChange.twistedDistribution L.D.dg σ hσ B = transported C D x π A E hπ

include E in
private theorem distribution (A : Module.End ℂ π) (hπ : π.IsAdmissible) :
    Computes C D x E π A hπ (ker C) := by
  intro T σ hσ B hT hL hB
  refine (integrates C D x E π).elim ?_
  intro e he
  have hq : Function.Surjective (mk C D x π) :=
    Jacquet.mk_surjective (action C D x π) (ker C)
  refine trace_eq L.D.dg hσ (isAdmissible_comp_continuousMulEquiv π.representation E.f hπ)
    B (twistOp C D x E π A) e (mk C D x π) hq ?_ ?_
  · intro m v
    have hc : (C.L.chart.root 1 : ℂ) / (C.L.chart.root m : ℂ) *
        ((C.L.chart.root m : ℂ) / (C.L.chart.root 1 : ℂ)) = 1 :=
      (div_mul_div_cancel₀ (root_ne_zero C m)).trans (div_self (root_ne_zero C 1))
    exact normalize e hc (hL m v) (integrates_ordinary C D x E π e he m v)
  · intro v
    exact normalize e (inv_mul_cancel₀ (root_ne_zero C 1)) (hB v)
      (integrates_origin C D x E π e he A T hT v)

include E in
private theorem compute (A : Module.End ℂ π) (hπ : π.IsAdmissible) :
    Computes C D x E π A hπ (parabolicRadicalPoints C.L.incl C.L.radical) :=
  (congrArg (Computes C D x E π A hπ)
    (parabolicRadicalPoints_eq_projectionKernel C.L.incl C.L.levi C.L.radical
      C.L.parabolic C.L.unipotent C.L.decomposition)).mpr (distribution C D x E π A hπ)

end Full

/-- Integration along the radical computes the normalized full-orbit trace. -/
theorem fullOrbit : FullOrbit.{u} := by
  intro F _ _ _ _ _ M L N _ C D x E π A hπ _ t ht
  have hc := Full.compute C D x E π A hπ
  exact ht.elim fun T h => h.elim fun σ h => h.elim fun hσ h => h.elim fun B h =>
    h.2.2.2.2.trans (hc T σ hσ B h.1 h.2.1 h.2.2.1)

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
