import Langlands.Stabilization.Local.WeightedPadic.DescentFromBlocks
import Langlands.Stabilization.Local.WeightedReal.RegularWeightProof
import Langlands.Stabilization.Local.HeightCutoffProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviWeightsProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrectionProof
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest

/-! # Passage from chamber comparisons to twisted descent -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter WeightedReal
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}

namespace RationalChambers.Compression

/-- A test has a common level for all inducing representations and all twists.
The block and its open dense set can be chosen independently of the twist. -/
theorem uniform_level [CharZero F] (hi : TwistedInductionStatement.{u,v,0})
    (hb : BlockRegularityStatement.{u,v,r}) (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X)
    (C : RationalChambers L e R b) (f : SchwartzBruhat (rationalPoints X.G)) :
    ∃ N : OpenSubgroup (rationalPoints X.G), N.toSubgroup ≤ C.baseChart.L.chart.K ∧
      ∀ π : TemperedOmega.{u} M, ∃ (D : C.Block π) (S : Set (RealTorus Λ)),
        C.IsWeightBlock π N D S ∧ ∀ s : RealTorus Λ,
          ∃ U : C.Space π →ₗ[ℂ] D.H, ∀ R₀ P, SameRestriction C.baseChart e π R₀ →
            Induces C.baseChart e π R₀ P → (P.integrated X.D.dg s f).val = D.incl.comp U := by
  let K : OpenSubgroup (rationalPoints X.G) := ⟨C.baseChart.L.chart.K, C.A.openCompact⟩
  obtain ⟨N, hNK, -, hf⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance _ {f} K
  have htest := hf f (Finset.mem_singleton_self f)
  refine ⟨N, hNK, fun π => ?_⟩
  obtain ⟨D, S, hD⟩ := (hb C π hΛ).1 N hNK
  obtain ⟨hres, hind⟩ := hi C.baseChart e π hX hΛ
  obtain ⟨R₀, hR⟩ := hres.exists
  obtain ⟨P, hP⟩ := (hind R₀ hR).1.exists
  have hK := ((hind R₀ hR).2 P hP).2.2.1
  have hzero (v : C.Space π) : R₀ 0 v = v := by
    have he := hres.unique (y₁ := fun s => (R₀ 0).trans (R₀ s))
      (fun s v k hk => (hR s (R₀ 0 v) k hk).trans (hR 0 v k hk)) hR
    exact (R₀ 0).injective (congrArg (fun T => T 0 v) he)
  refine ⟨D, S, hD, fun s => ⟨D.incl.leftInverse.comp (P.integrated X.D.dg s f).val, ?_⟩⟩
  intro R' P' hR' hP'
  have heR := hres.unique hR hR'
  subst R'
  have heP := (hind _ hR).1.unique hP hP'
  subst P'
  apply LinearMap.ext
  intro v
  let w := (P.integrated X.D.dg s f).val v
  have hfix : w ∈ fixedVectors (P.ρ s) N.toSubgroup :=
    Hecke.integratedAction_mem_fixedVectors X.D.dg (P.ρ s) (P.admissible s).1 htest (P.origin s v)
  have hr : w ∈ LinearMap.range D.incl := by
    apply (hD.2.1.2 w).mpr
    intro x n
    have hn : P.ρ s n.val w = w := hfix n
    rw [hK s n.val (hNK n.property)] at hn
    have he := hP.1 0 n.val w x
    simp only [hzero, hn] at he
    exact he.symm
  change w = D.incl (D.incl.leftInverse w)
  obtain ⟨y, hy⟩ := hr
  rw [← hy, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr D.inj)]

/-- Cut off all chamber functions by a single bump, preserving the wall identities. -/
private theorem scalarGerm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {c : Finset B → StrongDual ℝ b → V} (hc : BanachWeight.SmoothGerm R b c)
    (l : StrongDual ℂ V) : IsFamilyGerm R b (fun T x => l (c T x)) := by
  obtain ⟨r, hr, h⟩ := (Metric.nhds_basis_closedBall (x := (0 : StrongDual ℝ b))).eventually_iff.mp hc
  let χ : ContDiffBump (0 : StrongDual ℝ b) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have ho (x : StrongDual ℝ b) (hx : x ∉ Metric.closedBall 0 r) : χ x = 0 :=
    χ.zero_of_le_dist (not_le.mp (mt Metric.mem_closedBall.mpr hx)).le
  refine ⟨fun T x => χ x • l (c T x), ⟨?_, ?_⟩, ?_⟩
  · intro T hT
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Metric.closedBall 0 r
    · exact χ.contDiffAt.smul ((l.restrictScalars ℝ).contDiff.contDiffAt.comp x ((h hx).1 T hT))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    simp only [ho y hy, zero_smul]
  · intro T hT U hU v hv x hx
    by_cases hx' : x ∈ Metric.closedBall 0 r
    · simp only [(h hx').2 T hT U hU v hv hx]
    · simp only [ho x hx', zero_smul]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    intro T _
    simp [show χ x = 1 from hx]

private def pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (U : H →L[ℂ] H) : StrongDual ℂ (H →L[ℂ] H) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => weightedBlock T U
      map_add' := by
        intro T T'
        unfold weightedBlock
        rw [ContinuousLinearMap.add_comp]
        exact map_add (LinearMap.trace ℂ H) (T.comp U).toLinearMap (T'.comp U).toLinearMap
      map_smul' := by
        intro a T
        unfold weightedBlock
        rw [ContinuousLinearMap.smul_comp]
        exact map_smul (LinearMap.trace ℂ H) a (T.comp U).toLinearMap }

variable {π : TemperedOmega.{u} M} {s : RealTorus Λ} {f : SchwartzBruhat (rationalPoints X.G)}
    (A : C.Compression π s f)

theorem raw_germ (hs : s ∈ A.S) : IsFamilyGerm R b A.raw := by
  have hr := (A.block.2.2.2.2.2.2.2.2 s hs).1
  exact scalarGerm (regularWeight R b C.A.roots C.A.flat _ _ hr).2.1 (pairing A.testOp)

/-- Exact equality of the unweighted chamber traces suffices for comparison. -/
theorem compares_of_raw {c : Finset B → StrongDual ℝ b → ℂ} (hs : s ∈ A.S)
    (he : ∀ᶠ x in 𝓝 (0 : StrongDual ℝ b), ∀ T ∈ parabolics R b, c T x = A.raw T x) :
    A.Compares c := by
  refine ⟨hs, 1, fun _ _ => 1, fun _ => pairing A.testOp, fun _ => ∅,
    fun _ _ _ => 1, ?_, ?_, ?_⟩
  · exact fun _ => ⟨continuousAt_const, Finset.empty_subset _, by simp⟩
  · intro W
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    rfl
  · filter_upwards [he] with x hx
    intro T hT
    rw [hx T hT]
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, correct, Finset.prod_empty]
    rfl

/-- Compress the finite-rank trace by moving the weight through the block inclusion. -/
theorem value_eq {J : RationalFamily.{u} X M Λ} (hJ : C.IsWeightedFamily J) :
    A.value = J π s f := by
  obtain ⟨R₀, P, W, hR, hP, hW, h⟩ := hJ π
  have hf := A.factors R₀ P hR hP
  have hw : (W s).comp A.D.incl = A.D.incl.comp (A.D.weight s).toLinearMap :=
    LinearMap.ext fun x => hW _ _ _ A.block s x
  rw [h, InducedAction.weightedCharacter, BaseChange.twistedDistribution_apply]
  symm
  rw [FiniteRankEnd.trace_eq_of_factorization _ (A.U.comp (W s)) A.D.incl (by
    change (P.integrated X.D.dg s f).val.comp (W s) = _
    rw [hf, LinearMap.comp_assoc])]
  rw [LinearMap.comp_assoc, hw, ← LinearMap.comp_assoc]
  exact LinearMap.trace_comp_comm' (A.D.weight s).toLinearMap (A.U.comp A.D.incl)

/-- Pair the operator limit with each functional, discard the root corrections,
then specialize the common multipliers at the origin. -/
theorem hasWeight_of_compares {c : Finset B → StrongDual ℝ b → ℂ} (hc : A.Compares c) :
    HasWeight R b c A.value := by
  obtain ⟨hs, n, p, l, t, g, hp, htrace, he⟩ := hc
  obtain ⟨hr, hw⟩ := A.block.2.2.2.2.2.2.2.2 s hs
  let m := RegularWeight.chamber b (A.D.J s) (A.D.opp s)
  have hreg := regularWeight R b C.A.roots C.A.flat _ _ hr
  have ht : Tendsto (BanachWeight.weightedSum R b m) (𝓝[BanachWeight.regular R b] 0)
      (𝓝 (A.D.weight s)) := hw ▸ hreg.2.2.2.1
  let d := fun i => correct b (t i) (g i) (fun T x => l i (m T x))
  have hd (i : Fin n) : HasWeight R b (d i) (l i (A.D.weight s)) := by
    have hlim : HasWeight R b (fun T x => l i (m T x)) (l i (A.D.weight s)) :=
      ((l i).continuous.continuousAt.tendsto.comp ht).congr'
        (Eventually.of_forall (BanachWeight.map_weightedSum R b m (l i)))
    exact hlim.correct_of_deriv_zero C.A.roots C.A.flat (scalarGerm hreg.2.1 (l i))
      (hp i).2.1 _ (hp i).2.2
  unfold value
  rw [← htrace]
  have hsum : HasWeight R b (fun T x => ∑ i, p i x * d i T x)
      (∑ i, p i 0 * l i (A.D.weight s)) := by
    unfold HasWeight
    have hterm (i : Fin n) : Tendsto (fun x => p i x * cM R b (d i) x)
        (𝓝[BanachWeight.regular R b] 0) (𝓝 (p i 0 * l i (A.D.weight s))) :=
      ((hp i).1.tendsto.mono_left nhdsWithin_le_nhds).mul (hd i)
    refine (tendsto_finsetSum Finset.univ (fun i _ => hterm i)).congr' (Eventually.of_forall ?_)
    intro x
    simp only [cM, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  exact hsum.congr (he.mono fun x hx T hT => (hx T hT).symm)

end RationalChambers.Compression

namespace DescentGeometry

variable (G : DescentGeometry C Q d)

/-- Scalar descent at one regular point. Zero coefficients impose no condition on faces. -/
theorem determinant_sum {c : Finset B → StrongDual ℝ G.a → ℂ}
    {z : ℂ} {k : ↥(leviSpaces R G.a) → ℂ} (hc : IsFamilyGerm R G.a c)
    (hz : HasWeight R b (inducedFamily R b G.a c) z)
    (hk : ∀ Z, G.factor Z ≠ 0 → faceWeight R G.a c (G.piece Z).S = k Z) :
    z = ∑ Z, G.factor Z * k Z := by
  have hd := (leviWeights R G.a G.A.A.roots G.A.A.flat c hc).2.2.2.2 b C.A.flat
    G.le G.ξ G.relative G.generic
  rw [hz.unique hd C.A.roots C.A.flat, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun Z _ => ?_
  by_cases he : G.factor Z = 0
  · change G.factor Z * _ = _
    rw [he, zero_mul, zero_mul]
  have hne : dDescent b (centralSpace R) G.a Z.val ≠ 0 := fun h =>
    he (by rw [factor, h, Complex.ofReal_zero])
  rw [← G.selected Z hne, hk Z he]
  rfl

private theorem continuous_laurent (p : Γ →₀ ℂ) :
    Continuous (fun ν : RealTorus Γ => laurent p (fun x => phase x ν)) := by
  unfold laurent Finsupp.sum
  exact continuous_finsetSum _ fun x _ => (phase_continuous x).smul continuous_const

/-- The regularity needed here is in the parameter of the smaller Levi. -/
theorem Blocks.continuous {G : DescentGeometry C Q d} {τ : TemperedOmega.{u} N}
    {π : RealTorus Γ → TemperedOmega.{u} M} (h : G.Blocks τ π)
    {J : RationalFamily.{u} X M Λ} (hJ : C.IsWeightedFamily J)
    (f : SchwartzBruhat (rationalPoints X.G)) : Continuous fun ν => J (π ν) 0 f := by
  obtain ⟨p, q, he⟩ := (h f).1
  apply (((continuous_laurent q).inv₀ fun ν => (he ν).1).mul (continuous_laurent p)).congr
  intro ν
  obtain ⟨A, hA⟩ := (he ν).2
  exact hA.symm.trans (A.value_eq hJ)

/-- The zero twisted trace is realized even without central admissibility. -/
private theorem zero_trace (M : SourceSpace F) : ∃ π : TemperedOmega.{u} M, π.trace = 0 := by
  let V := ULift.{u} (Fin 0) → ℂ
  let : Subsingleton V := ⟨fun f g => funext fun i => Fin.elim0 i.down⟩
  let ρ := Representation.trivial ℂ (rationalPoints M.G) V
  have hs : IsSmooth ρ := fun v => ⟨⊤, fun _ => Subsingleton.elim _ _⟩
  let π := SmoothRep.of ρ hs
  let : Subsingleton π := inferInstanceAs (Subsingleton V)
  have hπ : π.IsAdmissible := ⟨hs, fun _ => Module.Finite.of_finite⟩
  have hl : π.HasFiniteLength := by
    let : Subsingleton π.representation.asModule := inferInstanceAs (Subsingleton V)
    exact IsFiniteLength.of_subsingleton
  let h : InvariantPositiveForm π.representation :=
    { inner := fun _ _ => 0
      conj_inner_symm := by intros; simp
      re_inner_nonneg := by intros; simp
      add_left := by intros; simp
      smul_left := by intros; simp
      definite := fun _ _ => Subsingleton.elim _ _
      invariant := fun _ _ _ => rfl }
  have ht : TemperedConstituents M π := by
    intro B σ i p hi hp hirr
    let : Representation.IsIrreducible σ.representation := hirr
    have hn : Nontrivial σ := IsSimpleModule.nontrivial
      (MonoidAlgebra ℂ (rationalPoints M.G)) σ.representation.asModule
    obtain ⟨x, y, hxy⟩ := hn.exists_pair_ne
    obtain ⟨a, rfl⟩ := hp x
    obtain ⟨b, rfl⟩ := hp y
    exact (hxy (congrArg p (hi (Subsingleton.elim _ _)))).elim
  let τ : TemperedOmega.{u} M :=
    ⟨π, hπ, hl, LinearEquiv.refl ℂ π, fun _ _ => Subsingleton.elim _ _,
      ⟨h, fun _ _ => rfl⟩, ht⟩
  refine ⟨τ, LinearMap.ext fun f => ?_⟩
  unfold TemperedOmega.trace
  erw [BaseChange.twistedDistribution_apply]
  exact (congrArg FiniteRankEnd.trace (Subsingleton.elim _ (0 : finiteRankEnd π))).trans
    (map_zero _)

private theorem trace_origin (π : TemperedOmega.{u} M) (e : Weighted.HeightImage M.α ≃+ Λ) :
    π.traceAt e 0 = π.trace := by
  apply LinearMap.ext
  intro f
  unfold TemperedOmega.traceAt TemperedOmega.trace
  dsimp only
  erw [imaginaryTrace_eq_heightMultiply]
  apply congrArg (BaseChange.twistedDistribution _ _ _ _)
  apply Subtype.ext
  funext x
  have hz (y : Λ) : phase y 0 = 1 := by
    change phase y (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = 1
    simp only [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  let A := heightCoordinates (Weighted.twistedHeight M.α) e 0
  change phase (A.origin + A.linear (Additive.ofMul x)) 0 * f x = f x
  rw [hz, one_mul]

private theorem zero_germ (R : Finset B) (a : Submodule ℝ B) :
    IsFamilyGerm R a (fun _ _ => 0) :=
  ⟨fun _ _ => 0, ⟨fun _ _ => contDiff_const, fun _ _ _ _ _ _ _ _ => rfl⟩,
    Eventually.of_forall fun _ _ _ => rfl⟩

private theorem zero_weight (R : Finset B) (a : Submodule ℝ B) :
    HasWeight R a (fun _ _ => 0) 0 := by
  unfold HasWeight
  refine tendsto_const_nhds.congr' (Eventually.of_forall ?_)
  intro x
  simp [cM]

variable [CharZero F]

private theorem faces_exist (hvan : CentralVanishingStatement.{u,w,r})
    (hw : RationalWeightedCharacterStatement.{u,w,0,r}) (hΓ : FullLattice Γ)
    (f : SchwartzBruhat (rationalPoints X.G)) : Nonempty (G.FaceData.{u} f) := by
  have ht (Z : ↥(leviSpaces R G.a)) :=
    (parabolicTest _ _ (G.piece Z).outer.L.chart X.D.ω X.D.continuous).exists
  choose T hT using ht
  have hw' (Z : ↥(leviSpaces R G.a)) : ∃ J : RationalFamily.{u} (G.piece Z).Y N Γ,
      (G.piece Z).system.IsWeightedFamily J := by
    have hv := hvan (G.piece Z).inner (G.piece Z).unitary
    by_cases ha : AdmissibleCharacter N
    · exact (hw (G.piece Z).system hΓ (hv.2.1 ha)).2.1.exists
    · exact ⟨0, ((((hv.2.2 ha).2.2.2 d hΓ).2.2.2 (G.piece Z).system).2 0).mpr rfl⟩
  choose J hJ using hw'
  exact ⟨⟨fun Z => T Z f, fun Z => hT Z f, J, hJ⟩⟩

private theorem weighted_map (hv : CentralVanishingStatement.{u,v,r})
    (hw : VirtualWeightedStatement.{u,v,r}) (hΛ : FullLattice Λ)
    (hX : UnitaryCharacter X) {J : RationalFamily.{u} X M Λ} (hJ : C.IsWeightedFamily J) :
    ∃ w : traceSpan.{u} M e →ₗ[ℂ] Distribution (rationalPoints X.G),
      ∀ π, w (traceVector e π 0) = J π 0 := by
  have hc := hv L hX
  by_cases ha : AdmissibleCharacter M
  · obtain ⟨w, he⟩ := (hw C hΛ (hc.2.1 ha) ha J hJ).1.exists
    exact ⟨w, fun π => he π 0⟩
  · have he := (((hc.2.2 ha).2.2.2 e hΛ).2.2.2 C).2 J |>.mp hJ
    subst J
    exact ⟨0, fun _ => rfl⟩

private theorem face_continuous (hvan : CentralVanishingStatement.{u,w,r})
    (hw : RationalWeightedCharacterStatement.{u,w,0,r}) (hΓ : FullLattice Γ)
    (ha : AdmissibleCharacter N) {f : SchwartzBruhat (rationalPoints X.G)}
    (H : G.FaceData.{u} f) (τ : TemperedOmega.{u} N) (Z : ↥(leviSpaces R G.a)) :
    Continuous (H.value τ Z) := by
  have hY := (hvan (G.piece Z).inner (G.piece Z).unitary).2.1 ha
  exact ((hw (G.piece Z).system hΓ hY).2.2 _ (H.weighted Z) |>.1 τ (H.test Z)).2

private theorem face_zero (hvan : CentralVanishingStatement.{u,w,r})
    (hΓ : FullLattice Γ) (ha : ¬ AdmissibleCharacter N)
    {f : SchwartzBruhat (rationalPoints X.G)} (H : G.FaceData.{u} f) (τ : TemperedOmega.{u} N)
    (Z : ↥(leviSpaces R G.a)) (ν : RealTorus Γ) : H.value τ Z ν = 0 := by
  have hv := (hvan (G.piece Z).inner (G.piece Z).unitary).2.2 ha
  have he := (((hv.2.2.2 d hΓ).2.2.2 (G.piece Z).system).2 _).mp (H.weighted Z)
  rw [FaceData.value, he]
  rfl

/-- Deduce the common scalar germ and descent for any choice of face data. -/
private theorem from_compressions (hvan : CentralVanishingStatement.{u,w,r})
    (hw : RationalWeightedCharacterStatement.{u,w,0,r}) (hΓ : FullLattice Γ)
    (ha : AdmissibleCharacter N) {τ : TemperedOmega.{u} N}
    {π : RealTorus Γ → TemperedOmega.{u} M} (hb : G.Blocks τ π)
    {J : RationalFamily.{u} X M Λ} (hJ : C.IsWeightedFamily J)
    {f : SchwartzBruhat (rationalPoints X.G)} (H : G.FaceData.{u} f) :
    (∃ S : Set (RealTorus Γ), Dense S ∧ ∀ ν ∈ S,
      ∃ c : Finset B → StrongDual ℝ G.a → ℂ, IsFamilyGerm R G.a c ∧
        HasWeight R b (inducedFamily R b G.a c) (J (π ν) 0 f) ∧
        ∀ Z, G.factor Z ≠ 0 → faceWeight R G.a c (G.piece Z).S = H.value τ Z ν) ∧
    ∀ ν, J (π ν) 0 f = ∑ Z, G.factor Z * H.value τ Z ν := by
  obtain ⟨S, hS, hreg⟩ := (hb f).2
  have common (ν) (hν : ν ∈ S) :
      ∃ c : Finset B → StrongDual ℝ G.a → ℂ, IsFamilyGerm R G.a c ∧
        HasWeight R b (inducedFamily R b G.a c) (J (π ν) 0 f) ∧
        ∀ Z, G.factor Z ≠ 0 → faceWeight R G.a c (G.piece Z).S = H.value τ Z ν := by
    obtain ⟨A, hA, ⟨T, hT⟩, hfaces⟩ := hreg ν hν
    have hc := A.raw_germ hA
    refine ⟨A.raw, hc, ?_, ?_⟩
    · rw [← T.value_eq hJ]
      exact T.hasWeight_of_compares hT
    intro Z hZ
    obtain ⟨V, hV⟩ := hfaces Z hZ (H.test Z) (H.constant Z)
    have hf := (leviWeights R G.a G.A.A.roots G.A.A.flat A.raw hc).2.2.1 _ (G.piece Z).face
    exact (hf.unique (V.hasWeight_of_compares hV) (G.piece Z).system.A.roots
      (G.piece Z).system.A.flat).trans (V.value_eq (H.weighted Z))
  refine ⟨⟨S, hS, common⟩, ?_⟩
  have hcont : Continuous (fun ν => ∑ Z, G.factor Z * H.value τ Z ν) :=
    continuous_finsetSum _ fun Z _ => continuous_const.mul
      (G.face_continuous hvan hw hΓ ha H τ Z)
  have he : S ⊆ {ν | J (π ν) 0 f = ∑ Z, G.factor Z * H.value τ Z ν} := by
    intro ν hν
    obtain ⟨c, hc, hleft, hright⟩ := common ν hν
    exact G.determinant_sum (k := fun Z => H.value τ Z ν) hc hleft hright
  exact fun ν => closure_minimal he (isClosed_eq (hb.continuous hJ f) hcont) (hS ν)

end DescentGeometry

open DescentGeometry in
/-- The admissible comparison is needed on just one choice of representatives. -/
theorem descentFromBlocks : DescentFromBlocksStatement.{u,v,w,r} := by
  intro hv hvan hi hw hvirt hb F _ _ _ _ _ X M N L Q E _ _ Λ D _ _ Γ e d B _ _ _ R b C G hΛ hΓ hX
  have hM := (hv L hX).1
  have hN := hvan Q hM
  refine ⟨G.faces_exist hvan hw hΓ, ?_, ?_⟩
  · intro τ
    by_cases ha : AdmissibleCharacter N
    · have hind := hi Q d τ (hN.2.1 ha) hΓ
      obtain ⟨R₀, hR⟩ := hind.1.exists
      obtain ⟨I, hI⟩ := (hind.2 _ hR).1.exists
      exact ⟨R₀, I, hR, hI⟩
    · exact ((((hN.2.2 ha).2.2.2 d hΓ).2.2.1) τ).1
  intro τ R₀ I hR hI
  by_cases ha : AdmissibleCharacter N
  · obtain ⟨π, hπ, hblocks⟩ := hb G hΛ hΓ hX ha τ R₀ I hR hI
    refine ⟨⟨π, hπ⟩, ?_⟩
    intro π' hπ' J hJ f H
    obtain ⟨w, he⟩ := weighted_map hv hvirt hΛ hX hJ
    have ht (ν) : traceVector e (π' ν) 0 = traceVector e (π ν) 0 := by
      apply Subtype.ext
      exact (trace_origin _ e).trans ((hπ' ν).trans ((hπ ν).symm.trans (trace_origin _ e).symm))
    have hj (ν) : J (π' ν) 0 = J (π ν) 0 := by rw [← he, ← he (π ν), ht]
    simp only [hj]
    exact G.from_compressions hvan hw hΓ ha hblocks hJ H
  · have hz := ((((hN.2.2 ha).2.2.2 d hΓ).2.2.1) τ).2 R₀ I hR hI
    obtain ⟨π, hπ⟩ := zero_trace.{u} M
    refine ⟨⟨fun _ => π, fun ν => hπ.trans (hz ν).symm⟩, ?_⟩
    intro π' hπ' J hJ f H
    obtain ⟨w, he⟩ := weighted_map hv hvirt hΛ hX hJ
    have hj (ν) : J (π' ν) 0 = 0 := by
      have ht : traceVector e (π' ν) 0 = 0 :=
        Subtype.ext ((trace_origin _ e).trans ((hπ' ν).trans (hz ν)))
      rw [← he, ht, map_zero]
    have hf := G.face_zero hvan hΓ ha H τ
    refine ⟨⟨Set.univ, dense_univ, fun ν _ => ⟨fun _ _ => 0, zero_germ R G.a, ?_, ?_⟩⟩, ?_⟩
    · rw [hj]
      have hzero : inducedFamily R b G.a (fun _ _ => 0) = fun _ _ => 0 := by
        funext T x
        unfold GMFamily.inducedFamily
        split <;> rfl
      rw [hzero]
      exact zero_weight R b
    · intro Z _
      rw [hf]
      exact (LeviWeights.hasWeight_iff (G.piece Z).system.A.roots (G.piece Z).system.A.flat
        (zero_germ _ _) 0).mp (zero_weight _ _)
    · intro ν
      simp only [hj, hf, mul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

end Langlands.Stabilization.Local.WeightedPadic
