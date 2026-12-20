import Langlands.Global.HermitianExtendedModulation

/-! # Uniform Wigner bounds by projection to triples -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
open Filter Metric
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩
private local instance : ContinuousSMul Af F := IsModuleTopology.toContinuousSMul Af F
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : SigmaCompactSpace Z := inferInstance
private local instance : SigmaFinite (planeHaar e) := inferInstance
private local instance : MeasurableAdd₂ Z := ⟨continuous_add.measurable⟩
private local instance : MeasurableNeg Z := ⟨continuous_neg.measurable⟩
private local instance : (planeHaar e).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
private local instance : (planeHaar e).IsNegInvariant := IsAddHaarMeasure.isNegInvariant_of_regular _

variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "P" => adelicPlanePairing θ c
local notation "μ₀" => planeHaar e
local notation "FT" => phaseFourier μ₀ P
local notation "p₀" => (planeBlockIndex θ ι + 2 * finrank ℝ θ.realSkew)
local notation "Z₃" => ((A × A × A) × (F × F × F))
local notation "H" => FramePhasePerm (B := D)
local notation "W" => PlaneWignerSpace e θ c
local notation "G" => Equiv.Perm W
local notation "Yf" => (F × F × F)

/-- All test permutations admitting a phase lift over the prescribed triple permutations. -/
def planeWignerBlock (S : Set H) : Set G :=
  {g | ∃ M ∈ S, PlaneWignerCovariant e θ c g M}

variable [Nonempty ι] {S : Set (FramePhasePerm (B := D))}
local notation "C₀" => planeWignerBlock e θ c S

omit [Nonempty ι] in
private theorem norm_triple_le (x : Z) (i : ι) : ‖(planeTriple i x).1‖ ≤ ‖x.1‖ := by
  change max ‖x.1.1 i‖ ‖x.1.2‖ ≤ max ‖x.1.1‖ ‖x.1.2‖
  exact max_le_max (norm_le_pi_norm _ i) le_rfl

private theorem norm_le_of_triples (x : Z) {a : ℝ} (h : ∀ i : ι, ‖(planeTriple i x).1‖ ≤ a) :
    ‖x.1‖ ≤ a := by
  change ∀ i, max ‖x.1.1 i‖ ‖x.1.2‖ ≤ a at h
  exact max_le ((pi_norm_le_iff_of_nonempty x.1.1).mpr fun i => (max_le_iff.mp (h i)).1)
    (max_le_iff.mp (h (Classical.arbitrary ι))).2

private theorem real_bound {M : H} {L : Equiv.Perm (Z × Z)}
    (hl : ∀ i p, planePhaseTriple i (L p) = M (planePhaseTriple i p))
    {a : ℝ} (ha : 1 ≤ a) (hb : ∀ p : Z₃ × Z₃, ‖((M p).1.1,(M p).2.1)‖ ≤ a * ‖(p.1.1,p.2.1)‖)
    (p : Z × Z) : ‖((L p).1.1,(L p).2.1)‖ ≤ a * ‖(p.1.1,p.2.1)‖ := by
  have h (i : ι) := hb (planePhaseTriple i p)
  have h' (i : ι) : max ‖(planeTriple i (L p).1).1‖ ‖(planeTriple i (L p).2).1‖ ≤ a * ‖(p.1.1,p.2.1)‖ := by
    have hi := h i
    rw [← hl] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left
      (max_le_max (norm_triple_le p.1 i) (norm_triple_le p.2 i)) (zero_le_one.trans ha))
  exact max_le (norm_le_of_triples _ fun i => (max_le_iff.mp (h' i)).1)
    (norm_le_of_triples _ fun i => (max_le_iff.mp (h' i)).2)

private theorem finite_bound (h : HasFramePhaseBounds S) (K : Set (Xf × Xf)) (hK : IsCompact K) :
    ∃ K' : Set (Xf × Xf), IsCompact K' ∧ ∀ M ∈ S, ∀ L : Equiv.Perm (Z × Z),
      (∀ i p, planePhaseTriple i (L p) = M (planePhaseTriple i p)) →
      ∀ p : Z × Z, (p.1.2,p.2.2) ∈ K → ((L p).1.2,(L p).2.2) ∈ K' := by
  let proj (i : ι) (q : Xf × Xf) : Yf × Yf := ((q.1.1 i,q.1.2),(q.2.1 i,q.2.2))
  let B := ⋃ i : ι, proj i '' K
  have hB : IsCompact B := isCompact_iUnion fun i => hK.image (by unfold proj; fun_prop)
  obtain ⟨B',hB',hs⟩ := h.2 B hB
  let i₀ := Classical.arbitrary ι
  let join (q : ι → Yf × Yf) : Xf × Xf :=
    ((fun i => (q i).1.1, (q i₀).1.2),(fun i => (q i).2.1,(q i₀).2.2))
  refine ⟨join '' univ.pi (fun _ => B'),(isCompact_univ_pi fun _ : ι => hB').image
    (by unfold join; fun_prop),?_⟩
  intro M hM L hl p hp
  refine ⟨fun i => proj i ((L p).1.2,(L p).2.2),?_,rfl⟩
  intro i _
  have hi := hs M hM (planePhaseTriple i p) (mem_iUnion.mpr ⟨i,⟨_,hp,rfl⟩⟩)
  rw [← hl] at hi
  exact hi

/-- A uniform phase bound on triples gives joint decay on the full phase space. -/
theorem HasFramePhaseBounds.plane_wigner (h : HasFramePhaseBounds S) (f : W) :
    HasWignerDecay μ₀ P (fun g : C₀ => (g.val f).val) := by
  choose M hM hcov using (show ∀ g : C₀, ∃ M ∈ S, PlaneWignerCovariant e θ c g.val M from
    fun g => g.property)
  unfold PlaneWignerCovariant at hcov
  choose L hL hw using hcov
  obtain ⟨a,ha,hb⟩ := h.1
  refine f.property.2.transport (fun _ => ()) _ (fun g x y => ((L g)⁻¹ (x,y)).1)
    (fun g x y => ((L g)⁻¹ (x,y)).2) ?_ ?_ a ha ?_
  · intro g x y
    simpa using (hw g f ((L g)⁻¹ (x,y))).le
  · intro K hK
    obtain ⟨K',hK',hs⟩ := finite_bound h K hK
    refine ⟨K',hK',fun g x y hxy => ?_⟩
    simpa using hs (M g) (hM g) (L g) (hL g) ((L g)⁻¹ (x,y)) hxy
  intro g x y
  simpa using real_bound (hL g) ha (hb (M g) (hM g)) ((L g)⁻¹ (x,y))

variable [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
include hc hu in
/-- The whole block has a single box majorant for each initial test. -/
theorem HasFramePhaseBounds.plane_local_bound (h : HasFramePhaseBounds S) (f : W)
    [TopologicalSpace (Equiv.Perm (PlaneWignerSpace e θ c))] :
    LocallyPlaneBoxDominated (fun g : G => (g f).val) C₀ := by
  have hd := (h.plane_wigner e θ c f).plane_original hc hu (fun g => (g.val f).property)
  obtain ⟨U,hU,_,φ,hφ⟩ := hd.planeBox
  exact fun _ _ => ⟨C₀,self_mem_nhdsWithin,U,hU,{φ},isCompact_singleton,
    fun g hg => ⟨φ,rfl,hφ ⟨g,hg⟩⟩⟩

variable {r : ℕ} (b : Basis (Fin r) ℚ (rationalLevels θ)) (hθ : θ.IsSecondKind)

/-- Quadratic modulation at the real and finite extensions of a rational functional. -/
def planeRationalModulation (hc : ∀ i, θ (c i) = c i) (b : Basis (Fin r) ℚ (rationalLevels θ)) (u : Dual ℚ D) : G :=
  planeWignerModulation e θ c hc b (u.baseChange ℝ) (u.baseChange Af)

local notation "w₀" => planeWignerFourier e θ c hc hu
local notation "n₀" => planeRationalModulation e θ c hc b
local notation "l₀" => planeWignerLevi e θ c

omit [Nonempty ι] in
theorem exists_planeWignerLift {γ : H}
    (hγ : γ ∈ Subgroup.closure (frameGenerators framePhaseRotation (frameRationalShear θ b))) :
    ∃ g ∈ Subgroup.closure (frameGenerators w₀ n₀), PlaneWignerCovariant e θ c g γ := by
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨u,rfl⟩
    · exact ⟨w₀, Subgroup.subset_closure (mem_insert _ _),planeWignerCovariant_fourier e θ c hc hu⟩
    · exact ⟨n₀ u, Subgroup.subset_closure (mem_insert_of_mem _ (mem_range_self u)),
        planeWignerCovariant_modulation e θ c hc (u.baseChange ℝ) (u.baseChange Af) b⟩
  | one => exact ⟨1,one_mem _,1,fun _ _ => rfl,fun _ _ => rfl⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨g,hg,h⟩ := hx
    obtain ⟨g',hg',h'⟩ := hy
    exact ⟨g * g',mul_mem hg hg',h.mul h'⟩
  | inv _ _ hx =>
    obtain ⟨g,hg,h⟩ := hx
    exact ⟨g⁻¹,inv_mem hg,h.inv⟩

/-- The dilation parameter, extended by the identity outside the positive reals. -/
def planeWignerScale (hθ : θ.IsSecondKind) (s : ℝ) : G :=
  if hs : 0 < s then planeWignerDilation e θ c hθ s hs else 1

local notation "τ" => planeWignerScale e θ c hθ

/-- Dilation followed by modulation with the real parameter in radians. -/
def planeWignerAction (hc : ∀ i, θ (c i) = c i) (b : Basis (Fin r) ℚ (rationalLevels θ))
    (hθ : θ.IsSecondKind) (t : ℝˣ) (u : Dual ℝ A) : G :=
  planeWignerModulation e θ c hc b ((2 * Real.pi)⁻¹ • u) 0 * planeWignerScale e θ c hθ t

local notation "B₀" => planeWignerAction e θ c hc b hθ

omit [Nonempty ι] in
/-- The Levi reduction for triples covers the real action by rational
transformations, a large dilation and a uniformly bounded block. -/
theorem exists_planeWignerCover (hd : ∀ t : D, t ≠ 0 → IsUnit t) :
    ∃ S : Set H, HasFramePhaseBounds S ∧ ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u,
      ∃ γ ∈ Subgroup.closure (frameLeviGenerators w₀ n₀ l₀),
        ∃ s : ℝ, 1 ≤ s ∧ ∃ k ∈ planeWignerBlock e θ c S, B₀ t u = γ * (τ s * k) := by
  obtain ⟨T,hT,hred⟩ := hasFrameLeviReduction θ b hd
  refine ⟨T,hT,?_⟩
  intro t ht u
  let v := (2 * Real.pi)⁻¹ • u
  obtain ⟨γ,hγ,d',s,hs,k,hk,he⟩ := hred t ht v
  obtain ⟨g,hg,hcov⟩ := exists_planeWignerLift e θ c hc hu b hγ
  have hg' : l₀ d' * g ∈ Subgroup.closure (frameLeviGenerators w₀ n₀ l₀) :=
    mul_mem (Subgroup.subset_closure (Or.inr (mem_range_self d')))
      (Subgroup.closure_mono subset_union_left hg)
  refine ⟨_,inv_mem hg',s,hs,(τ s)⁻¹ * (l₀ d' * g * B₀ t u),⟨k,hk,?_⟩,
    by simp only [mul_inv_cancel_left,inv_mul_cancel_left]⟩
  have ha : PlaneWignerCovariant e θ c (B₀ t u)
      (framePhaseShear (frameModulationShift θ b v 0) * framePhaseScale t ht) := by
    unfold planeWignerAction planeWignerScale
    rw [dite_eq_left ht]
    exact (planeWignerCovariant_modulation e θ c hc v 0 b).mul (planeWignerCovariant_dilation e θ c hθ t ht)
  have hh := ((planeWignerCovariant_levi e θ c d').mul hcov).mul ha
  rw [he] at hh
  have hs' := zero_lt_one.trans_le hs
  unfold planeWignerScale
  rw [dite_eq_left hs']
  simpa using (planeWignerCovariant_dilation e θ c hθ s hs').inv.mul hh

end Langlands.Global.WeilSiegel
