import Langlands.Endoscopy.Weighted.RaoTerminal
import Langlands.Endoscopy.Weighted.RadicalTermsProof
import Langlands.Endoscopy.Weighted.ParabolicComparisonProof
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.Endoscopy.Weighted.DensityPieceProof
import Langlands.Endoscopy.Weighted.DescentParametrizationProof

/-! # The terminal height after the radical change of variables: proof -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj NNReal Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

universe t m u v w z

namespace Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart

section Commutator

/-- Conjugating a right translate conjugates the translating element. -/
private theorem conj_right_eq {G : Type u} [Group G] {X : Type v} (B : TwistedSpace G X)
    (x g : G) (p : X) :
    B.conj x (B.right p g) = B.right (B.conj x p) (x⁻¹ * g * x) := by
  simp only [TwistedSpace.conj, ← B.commute, ← B.right_mul]
  congr 1
  group

variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}

variable (P : ParabolicChart B C)

/-- Conjugation by the image of a Levi element preserves the radical: the
adjoint actions at `j(y)` and at its left translate by `i(m)` both preserve
it, and they differ by conjugation by `i(m)`. -/
theorem levi_conj_mem (m : M) (u : P.U) : P.i m * u.val * (P.i m)⁻¹ ∈ P.U := by
  obtain ⟨y⟩ := C.nonempty
  have h := (P.adU (C.left m y) ((P.adU y).symm u)).property
  have hu : B.ad (P.j y) ((P.adU y).symm u).val = u.val := by
    rw [← P.restrict, ContinuousMulEquiv.apply_symm_apply]
  rw [P.restrict, P.left, TwistedSpace.ad_left] at h
  simpa [MulEquiv.trans_apply, MulAut.conj_apply, hu] using h

/-- Conjugation by `i(m)` as a map of the radical. -/
def leviConjU (m : M) (u : P.U) : P.U := ⟨P.i m * u.val * (P.i m)⁻¹, P.levi_conj_mem m u⟩

theorem leviConjU_val (m : M) (u : P.U) :
    (P.leviConjU m u).val = P.i m * u.val * (P.i m)⁻¹ := rfl

theorem leviConjU_inv_val (m : M) (u : P.U) :
    (P.leviConjU m⁻¹ u).val = (P.i m)⁻¹ * u.val * P.i m := by
  simp [leviConjU, map_inv]

theorem leviConjU_inv_leviConjU (m : M) (u : P.U) : P.leviConjU m⁻¹ (P.leviConjU m u) = u := by
  apply Subtype.ext
  simp [leviConjU, map_inv, mul_assoc]

theorem leviConjU_leviConjU_inv (m : M) (u : P.U) : P.leviConjU m (P.leviConjU m⁻¹ u) = u := by
  apply Subtype.ext
  simp [leviConjU, map_inv, mul_assoc]

/-- Conjugation by `i(m)` as a permutation of the radical. -/
def leviEquivU (m : M) : P.U ≃ P.U where
  toFun := P.leviConjU m
  invFun := P.leviConjU m⁻¹
  left_inv := P.leviConjU_inv_leviConjU m
  right_inv := P.leviConjU_leviConjU_inv m

/-- The commutator at a conjugate Levi point is conjugate to the original one. -/
theorem commutator_conj (m : M) (y : Y) (u : P.U) :
    P.commutator (C.conj m y) u = P.leviConjU m⁻¹ (P.commutator y (P.leviConjU m u)) := by
  apply Subtype.ext
  apply (B.right_bijective (P.j (C.conj m y))).1
  rw [← P.conj_U, P.leviConjU_inv_val, ← P.conj_i, ← conj_right_eq, ← P.conj_U,
    ← B.conj_mul, ← B.conj_mul]
  congr 1
  simp [leviConjU]

theorem bijective_commutator_conj_iff (m : M) (y : Y) :
    Function.Bijective (P.commutator (C.conj m y)) ↔ Function.Bijective (P.commutator y) := by
  have h : P.commutator (C.conj m y) = (P.leviEquivU m).symm ∘ P.commutator y ∘ P.leviEquivU m := by
    funext u
    exact P.commutator_conj m y u
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

end Commutator

end Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

private local instance {F : Type t} [TopologicalSpace F] : MeasurableSpace F := borel F

/-- A continuous bijection of a second countable locally compact Hausdorff
space has a Borel inverse: open sets are σ-compact, so their images are
countable unions of compact, hence closed, sets. -/
theorem measurable_inverse_of_continuous {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [T2Space Z] [SecondCountableTopology Z] [LocallyCompactSpace Z]
    {Φ Ψ : Z → Z} (hΦ : Continuous Φ) (h1 : Function.LeftInverse Ψ Φ)
    (h2 : Function.RightInverse Ψ Φ) : Measurable Ψ := by
  apply measurable_of_isOpen
  intro O hO
  have hpre : Ψ ⁻¹' O = Φ '' O := by
    ext x
    constructor
    · intro hx
      exact ⟨Ψ x, hx, h2 x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [Set.mem_preimage, h1 y] using hy
  rw [hpre]
  have : LocallyCompactSpace O := hO.locallyCompactSpace
  have hs : IsSigmaCompact O := by
    simpa only [Subtype.range_coe] using isSigmaCompact_range (f := ((↑) : O → Z))
      continuous_subtype_val
  obtain ⟨K, hK, hKU⟩ := hs.image hΦ
  rw [← hKU]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

/-- A single bijective commutator gives a jointly measurable inverse on the
whole Levi orbit. -/
theorem parabolicInverse : ParabolicInverseStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ _ _ X _ M _ _ _ _ _ _ _ _ Y _ B C A H D p hp ⟨m₀, hm₀⟩
  have h0 : Function.Bijective (D.P.commutator p) := (D.P.bijective_commutator_conj_iff m₀ p).1 hm₀
  have hbij : ∀ q : LeftQuotient A,
      Function.Bijective (D.P.commutator (cosetOrbit C p hp q)) := by
    intro q
    induction q using Quotient.inductionOn with
    | h m => exact (D.P.bijective_commutator_conj_iff m p).2 h0
  let e : LeftQuotient A → D.P.U ≃ D.P.U := fun q => Equiv.ofBijective _ (hbij q)
  let Φ : LeftQuotient A × D.P.U → LeftQuotient A × D.P.U := fun x => (x.1, e x.1 x.2)
  let Ψ : LeftQuotient A × D.P.U → LeftQuotient A × D.P.U := fun x => (x.1, (e x.1).symm x.2)
  have : T2Space (LeftQuotient A) := leftQuotient_t2Space A D.l.closed
  have : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  have : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  have : LocallyCompactSpace D.P.U := D.P.closed.locallyCompactSpace
  have : SecondCountableTopology D.P.U :=
    TopologicalSpace.Subtype.secondCountableTopology (D.P.U : Set G)
  have : SecondCountableTopology (LeftQuotient A × D.P.U) := inferInstance
  have hΦ : Continuous Φ := by
    have hΦe : Φ = (fun s : D.Source => (s.1, s.2.1)) ∘ D.change p hp ∘
        (fun x => (x.1, x.2, (1 : D.P.K))) := rfl
    rw [hΦe]
    exact (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp
      ((D.continuous_change p hp).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have hΨ : Measurable Ψ :=
    measurable_inverse_of_continuous hΦ (fun x => by simp [Φ, Ψ]) (fun x => by simp [Φ, Ψ])
  refine ⟨fun x => (Ψ x).2, measurable_snd.comp hΨ, fun q => ⟨fun u => ?_, fun u => ?_⟩⟩
  · exact (e q).symm_apply_apply u
  · exact (e q).apply_symm_apply u

/-- At a compatible centralizer point and a torus point where `1 - T(b)` is
invertible, the radical change of variables is bijective. -/
private theorem bijective_radicalChange {I : Type} [Fintype I] {F : Type t} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {S : Finset (I → ℤ)} (R : RadicalOrbit F S) (ξ : RationalPoint.levi R.χ)
    (du : Measure (RationalPoint.unipotent R.χ)) [du.IsHaarMeasure] (b : Torus F I)
    (hT : LinearMap.det (1 - (R.T b).toLinearMap) ≠ 0) (hξ : R.Compatible ξ) :
    Function.Bijective (radicalChange R.χ (R.a b * ξ)) := by
  have : FiniteDimensional F (radicalSpace R.χ) := Module.Finite.of_basis R.basis
  obtain ⟨hc, U, hU, hu⟩ := hξ
  have hcomm : Commute U (R.T b).toLinearMap := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change (U (R.T b v) : RationalLie.Space R.G) = (R.T b (U v) : RationalLie.Space R.G)
    rw [hu, R.inverse, R.inverse, hu, smul_smul, smul_smul, ← mul_inv_rev, ← mul_inv_rev]
    have he : (R.a b : rationalPoints R.G) * ξ = ξ * R.a b := congrArg Subtype.val (hc b).eq
    rw [he]
  have hdet := RadicalNormalization.det_one_sub_mul _ _ hcomm hU hT
  refine (radicalChangeStatement F R.G R.χ (R.a b * ξ) _ ?_ (hdet.trans_ne hT) du).1
  intro v
  simp only [LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply, Submodule.coe_sub,
    LinearEquiv.coe_coe, hu, R.inverse, smul_smul, Subgroup.coe_mul, mul_inv_rev]

/-- The norm formula on the original radical, transported to the reference
parabolic, gives both the comparison on the reference region and the terminal
formula of the gallery. -/
theorem raoMatching : RaoMatchingStatement.{t,m,u,v,w,z} := by
  intro I _ F _ _ _ _ _ S R G _ _ _ _ _ _ _ _ X _ M _ _ _ _ _ _ _ _ Y _ B C A H δ Q U P V Z h W J
    hJf hs hQ T hT f hf
  -- the radical identification is a bijection
  have hinj : Function.Injective V.s := fun n n' hn =>
    Subtype.ext (Z.closed.injective (by rw [← Z.radical, ← Z.radical, hn]))
  have hsb : Function.Bijective V.s := ⟨hinj, hs⟩
  -- the reference region has positive mass, so the orbit measure is nonzero
  have hν : U.ν ≠ 0 := by
    intro h0
    have h1 : Q.D.marginal = 0 := by
      have h0' : W.data.ν = 0 := h0
      rw [← J.measure.map_eq, h0', Measure.zero_prod, Measure.prod_zero, Measure.map_zero]
    have h4 := congrArg (fun mm : Measure (LeftQuotient A × Q.D.P.U) => mm J.L) h1
    simp only [Measure.coe_zero, Pi.zero_apply] at h4
    exact J.positive.ne' h4
  -- eventual facts in the torus variable
  have hev : ∀ᶠ b in 𝓝[positions F S] 1,
      LinearMap.det (1 - (R.T b).toLinearMap) ≠ 0 ∧
      Q.D.P.j (Q.p b) = B.left (Z.j (R.a b).val) Z.base := by
    filter_upwards [(radicalRoots F I S R).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hQ, Z.shift] with b hb hpos hq hsh
    exact ⟨hb.2 hpos, hq.trans hsh.1⟩
  -- almost everywhere facts in the orbit variable
  have hae : ∀ b, ∀ᵐ x ∂U.ν,
      B.conj (Q.D.P.i (V.r x)) Z.base = B.right Z.origin (Z.j (U.ξ x).val) ∧
      Commute (Q.D.P.i (V.r x)) (Z.j (R.a b).val) ∧ R.Compatible (U.ξ x) := by
    intro b
    filter_upwards [Z.orbit, Z.commute b, W.onOrbit] with x ho hc hO
    exact ⟨ho, hc, U.compatible x hO⟩
  -- conjugation of the origin translates by the conjugate element
  have conj_origin : ∀ g k : rationalPoints R.G,
      B.conj (Z.j g) (B.right Z.origin (Z.j k)) = B.right Z.origin (Z.j (g⁻¹ * k * g)) := by
    intro g k
    have h0 : B.conj (Z.j g) Z.origin = Z.origin := by
      rw [TwistedSpace.conj, (map_inv Z.j g).symm, Z.central, ← B.right_mul, ← map_mul Z.j,
        inv_mul_cancel, map_one, B.right_one]
    rw [ParabolicChart.conj_right_eq, h0, map_mul, map_mul, map_inv]
  -- the commutator at the conjugated point is the radical change
  have key : ∀ b x (n : RationalPoint.unipotent R.χ),
      Q.D.P.j (Q.p b) = B.left (Z.j (R.a b).val) Z.base →
      B.conj (Q.D.P.i (V.r x)) Z.base = B.right Z.origin (Z.j (U.ξ x).val) →
      Commute (Q.D.P.i (V.r x)) (Z.j (R.a b).val) →
      Q.D.P.commutator (C.conj (V.r x) (Q.p b)) (V.s n) =
        V.s (radicalChange R.χ (R.a b * U.ξ x) n) := by
    intro b x n hp ho hc
    have hy : Q.D.P.j (C.conj (V.r x) (Q.p b)) =
        B.right Z.origin (Z.j ((R.a b * U.ξ x : RationalPoint.levi R.χ) : rationalPoints R.G)) := by
      rw [← Q.D.P.conj_i, hp, Langlands.Endoscopy.Weighted.descent_conj_left, mul_assoc, ← hc.eq,
        inv_mul_cancel_left, ho, ← B.commute, Z.central, ← B.right_mul, Subgroup.coe_mul,
        map_mul]
    apply Subtype.ext
    apply (B.right_bijective (Q.D.P.j (C.conj (V.r x) (Q.p b)))).1
    rw [← Q.D.P.conj_U, Z.radical, Z.radical, hy, conj_origin, ← B.right_mul, ← map_mul Z.j,
      Langlands.Endoscopy.Weighted.Unramified.RadicalOrbit.conj_eq_mul_radicalChange R (R.a b * U.ξ x) n]
  -- a single bijective commutator on the orbit
  have hbij : ∀ b x, LinearMap.det (1 - (R.T b).toLinearMap) ≠ 0 →
      Q.D.P.j (Q.p b) = B.left (Z.j (R.a b).val) Z.base →
      B.conj (Q.D.P.i (V.r x)) Z.base = B.right Z.origin (Z.j (U.ξ x).val) →
      Commute (Q.D.P.i (V.r x)) (Z.j (R.a b).val) → R.Compatible (U.ξ x) →
      Function.Bijective (Q.D.P.commutator (C.conj (V.r x) (Q.p b))) := by
    intro b x hd hp ho hc hξ
    have hcomp : Q.D.P.commutator (C.conj (V.r x) (Q.p b)) ∘ V.s =
        V.s ∘ radicalChange R.χ (R.a b * U.ξ x) := funext fun n => key b x n hp ho hc
    rw [← Function.Bijective.of_comp_iff _ hsb, hcomp]
    exact hsb.comp (bijective_radicalChange R (U.ξ x) U.du b hd hξ)
  have hgood : ∀ᶠ b in 𝓝[positions F S] 1,
      ∃ m, Function.Bijective (Q.D.P.commutator (C.conj m (Q.p b))) := by
    have : (ae U.ν).NeBot := ae_neBot.mpr hν
    filter_upwards [hev] with b hb
    obtain ⟨x, ho, hc, hξ⟩ := (hae b).exists
    exact ⟨V.r x, hbij b x hb.1 hb.2 ho hc hξ⟩
  -- the Levi and compact variables do not change the last height
  have hadapt : ∀ l : M, Q.D.P.i l ∈ Q.D.P.K → ∀ u : Q.D.P.U,
      T.v (Fin.last T.length) ((Q.D.P.i l)⁻¹ * u.val * Q.D.P.i l) =
        T.v (Fin.last T.length) u.val := by
    intro l hl u
    obtain ⟨c, -, hc⟩ := hT.2 l⁻¹
    have h0 : T.v 0 1 = 1 := by simpa using hT.1 1
    have h1 : c = 1 := by
      have := hc 0 1 ⟨_, hl⟩
      simp only [OneMemClass.coe_one, one_mul, map_inv, inv_mul_cancel, h0, mul_one] at this
      linarith
    have h2 := hc (Fin.last T.length) u ⟨_, hl⟩
    rw [h1, one_mul, map_inv, ← mul_assoc] at h2
    exact h2
  -- the height function, through the inverse of the commutator
  have hg : ∀ b, ∃ gb : LeftQuotient A × Q.D.P.U → ℝ, Measurable gb ∧
      ((∃ m, Function.Bijective (Q.D.P.commutator (C.conj m (Q.p b)))) →
        ∀ q u, gb (q, Q.D.P.commutator (cosetOrbit C (Q.p b) (Q.hl b) q) u) =
          T.v (Fin.last T.length) u.val) := by
    intro b
    by_cases hb : ∃ m, Function.Bijective (Q.D.P.commutator (C.conj m (Q.p b)))
    · obtain ⟨k, hk, hinv⟩ := parabolicInverse Q.D (Q.p b) (Q.hl b) hb
      refine ⟨fun w => T.v (Fin.last T.length) (k w).val,
        (T.cont _).measurable.comp (measurable_subtype_coe.comp hk), fun _ q u => ?_⟩
      exact congrArg (fun n : Q.D.P.U => T.v (Fin.last T.length) n.val) ((hinv q).1 u)
    · exact ⟨fun _ => 0, measurable_const, fun h => absurd h hb⟩
  choose g hgm hgv using hg
  refine ⟨g, hgm, ?_, ?_⟩
  · filter_upwards [hev, hf, hgood] with b hb hfb hgb
    unfold DensityData.Reference.Matches
    have hx := (hae b).and hfb
    have hp : ∀ᵐ p ∂W.data.dy.prod (W.data.ν.prod W.data.du), _ :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hx)
    filter_upwards [hp, J.inside] with p hpx hin
    obtain ⟨y, x, n'⟩ := p
    intro hL z _
    obtain ⟨⟨ho, hc, hξ⟩, hfx⟩ := hpx
    have hxT : x ∈ W.T := (hin hL).1
    obtain ⟨n, rfl⟩ := (bijective_radicalChange R (U.ξ x) U.du b hb.1 hξ).2 n'
    rw [hJf]
    have hm : V.marginal (y, x, radicalChange R.χ (R.a b * U.ξ x) n) =
        (leftQuotientMap A (V.r x * (V.l y).val),
          Q.D.P.commutator (cosetOrbit C (Q.p b) (Q.hl b) (leftQuotientMap A (V.r x * (V.l y).val)))
            (Q.D.P.leviConjU (V.l y).val⁻¹ (V.s n))) := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change _ = (Q.D.P.commutator (C.conj (V.r x * (V.l y).val) (Q.p b)) _).val
      rw [C.conj_mul, Q.D.P.commutator_conj, Q.D.P.leviConjU_leviConjU_inv, key b x n hb.2 ho hc,
        Q.D.P.leviConjU_inv_val]
      rfl
    have hval : g b (V.marginal (y, x, radicalChange R.χ (R.a b * U.ξ x) n)) =
        T.v (Fin.last T.length) (Z.j n.val) := by
      rw [hm, hgv b hgb, Q.D.P.leviConjU_inv_val, hadapt _ (V.inside (V.l y)), Z.radical]
    exact hval.trans (hfx hxT n z).symm
  · unfold HeightGallery.terminal
    refine ⟨hT, ?_⟩
    filter_upwards [hgood] with b hb
    refine Eventually.of_forall fun x => ?_
    intro _ _
    exact hgv b hb x.1 x.2.1

/-- MW II.1.5: measurable inversion over a Levi orbit, and the terminal
height recovered in unipotent coordinates. -/
theorem raoTerminal : RaoTerminalStatement.{t,m,u,v,w,z} := ⟨parabolicInverse, raoMatching⟩

end Langlands.Endoscopy.Weighted.Unramified
