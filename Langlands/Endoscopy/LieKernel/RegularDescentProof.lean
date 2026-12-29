import Langlands.Endoscopy.LieKernel.RegularDescentLift

/-! # Regular descent and the Fourier formula on a transversal -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis Filter _root_.Topology OrbitMeasuresProof
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

namespace Descent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {y : Space G} {U : Set (Cartan G y)}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [CharZero F] in
theorem sends_comp {x z : Space G} {g h : rationalPoints G}
    (hg : SendsTorus G x y g) (hh : SendsTorus G y z h) : SendsTorus G x z (h * g) := by
  intro t
  simpa only [mul_inv_rev, mul_assoc] using (hg t).trans (hh (g * t * g⁻¹))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [CharZero F] in
/-- Replace the representative of the conjugacy class of the given torus by `y`. -/
theorem cartans_at (C : Cartans G) (hy : Regular G y) :
    ∃ B : Cartans G, ∃ i, B.point i = y := by
  obtain ⟨j, g, hg⟩ := C.covers y hy
  let p (i : Fin C.n) := if i = j then y else C.point i
  have hr : ∀ i, Regular G (p i) := by
    intro i
    unfold p
    split
    · exact hy
    · exact C.regular i
  have hs (i : Fin C.n) : ∃ k, SendsTorus G (C.point i) (p i) k := by
    by_cases hi : i = j
    · subst i
      exact ⟨g, by simpa [p] using hg⟩
    · exact ⟨1, fun t => by simp [p, hi]⟩
  choose k hk using hs
  refine ⟨⟨C.n, p, hr, ?_, ?_⟩, j, ite_eq_left rfl⟩
  · intro x hx
    obtain ⟨i, a, ha⟩ := C.covers x hx
    exact ⟨i, _, sends_comp (sendsTorus_symm (hk i)) ha⟩
  · intro i l a ha
    exact C.unique i l _ (sends_comp (sends_comp (hk i) ha) (sendsTorus_symm (hk l)))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [CharZero F] in
/-- A conjugate of a point of the transversal has the transported torus. -/
theorem sends_of_slice (hr : ∀ z ∈ U, Regular G z.val ∧ torus G z.val = torus G y)
    {z : Cartan G y} (hz : z ∈ U) {x : Space G} {g : rationalPoints G}
    (ht : torus G (g • z.val) = torus G x) : SendsTorus G y x g := by
  intro t
  have he := sendsTorus_smul g z.val t
  rwa [(hr z hz).2, ht] at he

/-- Rational normalizer cosets, with the convention used in `weylOrder`. -/
abbrev WeylCosets (y : Space G) := LeftQuotient ((torus G y).subgroupOf
  (Subgroup.normalizer (torus G y : Set (rationalPoints G))))

/-- A left coset `T n` acts on the Cartan by `n⁻¹`. -/
def move (hy : Regular G y) : WeylCosets y → (Cartan G y ≃ₗ[F] Cartan G y) :=
  descend _ (fun n => cartanEquiv hy hy
    (sendsTorus_symm (Subgroup.mem_set_normalizer_iff.mp n.property))) (fun t n => by
      apply LinearEquiv.ext
      intro v
      apply Subtype.ext
      have ht : (t.val : rationalPoints G) ∈ torus G y := Subgroup.mem_subgroupOf.mp t.property
      change ((t.val : rationalPoints G) * n.val)⁻¹ • v.val = n.val⁻¹ • v.val
      rw [mul_inv_rev, mul_smul, WeylCartanFacts.smul_eq_of_mem_cartan hy
        ((torus G y).inv_mem ht) v.property])

theorem move_mk (hy : Regular G y)
    (n : Subgroup.normalizer (torus G y : Set (rationalPoints G))) (v : Cartan G y) :
    (move hy (Quotient.mk _ n) v).val = n.val⁻¹ • v.val := rfl

/-- Conjugation respects the self-dual measure for the restricted pairing. -/
theorem move_measure (P : Kernel G ψ) (hy : Regular G y) (w : WeylCosets y) :
    MeasurableEmbedding (move hy w) ∧ MeasurePreserving (move hy w) (P.dZ y) (P.dZ y) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsModuleTopology F (Cartan G y) := isModuleTopology_submodule _
  have := IsModuleTopology.isTopologicalAddGroup F (Cartan G y)
  let e : Cartan G y ≃ₜ Cartan G y :=
    { (move hy w).toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap (move hy w).toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap (move hy w).symm.toLinearMap }
  refine ⟨e.measurableEmbedding, e.measurable, ?_⟩
  obtain ⟨n, rfl⟩ := Quotient.exists_rep w
  exact selfDual_map ψ P.pairing hy hy
    (sendsTorus_symm (Subgroup.mem_set_normalizer_iff.mp n.property))

/-- Distinct cosets give disjoint translates since the transversal separates orbits
and its points have precisely the given stabilizer. -/
theorem move_disjoint (hy : Regular G y)
    (hr : ∀ z ∈ U, Regular G z.val ∧ torus G z.val = torus G y)
    (hu : ∀ z ∈ U, ∀ w ∈ U, ∀ g : rationalPoints G, g • z.val = w.val → z = w) :
    ∀ ⦃i j : WeylCosets y⦄, i ≠ j → Disjoint (move hy i '' U) (move hy j '' U) := by
  intro i j hij
  obtain ⟨n, rfl⟩ := Quotient.exists_rep i
  obtain ⟨m, rfl⟩ := Quotient.exists_rep j
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨v, hv, he⟩
  have he' := congrArg Subtype.val he.symm
  rw [move_mk, move_mk] at he'
  have h : (m.val * n.val⁻¹) • z.val = v.val := by rw [mul_smul, he', smul_inv_smul]
  obtain rfl := hu z hz v hv _ h
  apply hij
  apply Quotient.sound
  refine QuotientGroup.rightRel_apply.mpr (Subgroup.mem_subgroupOf.mpr ?_)
  have ht : m.val * n.val⁻¹ ∈ torus G z.val := h
  rw [(hr z hz).2] at ht
  exact ht

/-- On points whose stabilizer is the given torus, the saturation in the Cartan is
covered by the translates indexed by the rational Weyl group. -/
theorem mem_translates (hy : Regular G y)
    (hr : ∀ z ∈ U, Regular G z.val ∧ torus G z.val = torus G y)
    {v : Cartan G y} (ht : torus G v.val = torus G y) (hv : v.val ∈ saturation U) :
    v ∈ ⋃ w : WeylCosets y, move hy w '' U := by
  obtain ⟨z, hz, g, he⟩ := hv
  have hs : SendsTorus G y y g := sends_of_slice hr hz (by rwa [he])
  let n : Subgroup.normalizer (torus G y : Set (rationalPoints G)) :=
    ⟨g⁻¹, Subgroup.mem_set_normalizer_iff.mpr (sendsTorus_symm hs)⟩
  refine Set.mem_iUnion.mpr ⟨Quotient.mk _ n, z, hz, Subtype.ext ?_⟩
  rw [move_mk]
  change g⁻¹⁻¹ • z.val = _
  rwa [inv_inv]

/-- A self-dual Cartan measure is concentrated on points with the same torus. -/
theorem ae_torus (hP : P.IsKernel) (hy : Regular G y) :
    ∀ᵐ z : Cartan G y ∂P.dZ y, torus G z.val = torus G y := by
  have h := ((RegularLocusProof.regularLocus G hP.reductive).2.2 y hy).1 _ (hP.haar y hy)
  exact h.mono fun _ hz => hz.2

set_option maxHeartbeats 1200000 in
/-- The nonzero summand in the Weyl expansion reduces to integration over `U`.
Each translate gives the same integral, cancelling the inverse Weyl order. -/
theorem cartan_term (hP : P.IsKernel) (hy : Regular G y) (ho : IsOpen U)
    (hr : ∀ z ∈ U, Regular G z.val ∧ torus G z.val = torus G y)
    (hu : ∀ z ∈ U, ∀ w ∈ U, ∀ g : rationalPoints G, g • z.val = w.val → z = w)
    {A : Space G → ℂ} (hi : Integrable (fun z : Cartan G y => A z.val) (P.dZ y))
    (hinv : ∀ (g : rationalPoints G) z, A (g • z) = A z)
    (hs : ∀ v ∉ saturation U, A v = 0) :
    (weylOrder G y : ℂ)⁻¹ * (∫ z : Cartan G y, A z.val ∂P.dZ y) =
      ∫ z in U, A z.val ∂P.dZ y := by
  classical
  have hw : Nat.card (WeylCosets y) ≠ 0 := (hP.weyl y hy).ne'
  have : Finite (WeylCosets y) := Nat.finite_of_card_ne_zero hw
  let := Fintype.ofFinite (WeylCosets y)
  let B (z : Cartan G y) := A z.val
  let V (w : WeylCosets y) := move hy w '' U
  have hm : ∀ w, MeasurableSet (V w) := fun w =>
    (move_measure P hy w).1.measurableSet_image' ho.measurableSet
  have ha : B =ᵐ[P.dZ y] (⋃ w, V w).indicator B := by
    filter_upwards [ae_torus hP hy] with z hz
    by_cases h : z ∈ ⋃ w, V w
    · exact (Set.indicator_of_mem h B).symm
    · rw [Set.indicator_of_notMem h]
      exact hs z.val (fun he => h (mem_translates hy hr hz he))
  have he (w : WeylCosets y) : (∫ z in V w, B z ∂P.dZ y) = ∫ z in U, B z ∂P.dZ y := by
    obtain ⟨hemb, hmp⟩ := move_measure P hy w
    rw [show V w = move hy w '' U from rfl, hmp.setIntegral_image_emb hemb B U]
    obtain ⟨n, rfl⟩ := Quotient.exists_rep w
    exact integral_congr_ae (Eventually.of_forall fun z => hinv n.val⁻¹ z.val)
  have hn : (weylOrder G y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hP.weyl y hy).ne'
  have hcard : Fintype.card (WeylCosets y) = weylOrder G y :=
    (Nat.card_eq_fintype_card (α := WeylCosets y)).symm
  change (weylOrder G y : ℂ)⁻¹ * (∫ z, B z ∂P.dZ y) = ∫ z in U, B z ∂P.dZ y
  rw [integral_congr_ae ha, integral_indicator (MeasurableSet.iUnion hm),
    integral_iUnion_fintype (f := B) hm (move_disjoint hy hr hu) (fun _ => hi.integrableOn)]
  rw [Finset.sum_congr rfl (fun w _ => he w), Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hn _

/-- The expansion for any invariant integrand supported on the saturation only needs
the Cartan of `y`. The absolute convergence on `U` follows from the same expansion. -/
theorem reduce_expansion (hP : P.IsKernel) (hy : Regular G y) (ho : IsOpen U)
    (hr : ∀ z ∈ U, Regular G z.val ∧ torus G z.val = torus G y)
    (hu : ∀ z ∈ U, ∀ w ∈ U, ∀ g : rationalPoints G, g • z.val = w.val → z = w)
    {A : Space G → ℂ} {r : ℂ} (hex : ∀ C, P.WeylSum C A r)
    (hinv : ∀ (g : rationalPoints G) z, A (g • z) = A z)
    (hs : ∀ v ∉ saturation U, A v = 0) :
    IntegrableOn (fun z : Cartan G y => A z.val) U (P.dZ y) ∧
      r = ∫ z in U, A z.val ∂P.dZ y := by
  obtain ⟨C, i, hi⟩ := cartans_at hP.cartans.some hy
  obtain ⟨hint, he⟩ := hex C
  have hiy := hint i
  rw [hi] at hiy
  refine ⟨hiy.integrableOn, ?_⟩
  rw [he, Finset.sum_eq_single i]
  · rw [hi]
    exact cartan_term hP hy ho hr hu hiy hinv hs
  · intro j _ hji
    have hz : (fun z : Cartan G (C.point j) => A z.val) =ᵐ[P.dZ (C.point j)] 0 := by
      filter_upwards [ae_torus hP (C.regular j)] with z ht
      apply hs
      rintro ⟨v, hv, g, hg⟩
      have h : SendsTorus G y (C.point j) g := sends_of_slice hr hv (by rwa [hg])
      rw [← hi] at h
      exact hji (C.unique i j g h).symm
    rw [integral_congr_ae hz]
    simp
  · simp

end Descent

open Langlands.Endoscopy.LieKernel.Descent in
/-- Prescribe the normalized orbital integral on a regular Cartan transversal and
compute its Fourier transform with the self-dual measure of that Cartan. -/
theorem regularDescent : RegularDescentStatement.{u} := by
  intro F _ _ _ _ _ G _ _ ψ P hP y hy U ho hc hr hu φ hφ
  obtain ⟨f, hs, hf⟩ := lift_test hP hy ho hc hr hu hφ
  have h0 := zero_off P hs
  refine ⟨f, hs, hf, h0, ?_⟩
  intro x hx
  let A (v : Space G) := P.J v f * P.iHat x v
  have hinv : ∀ (g : rationalPoints G) v, A (g • v) = A v := by
    intro g v
    have he := hP.invariant 1 g x v
    rw [one_smul] at he
    simp only [A, P.J_smul hP.coherent, he]
  have hA : ∀ v ∉ saturation U, A v = 0 := fun v hv => by simp [A, h0 v hv]
  obtain ⟨hint, he⟩ := reduce_expansion hP hy ho hr hu (fun C => hP.expansion C x hx f) hinv hA
  have heq : Set.EqOn (fun z : Cartan G y => A z.val) (fun z => P.iHat x z.val * φ z) U := by
    intro z hz
    have hj := hf z hz 1
    rw [one_smul] at hj
    exact (congrArg (· * P.iHat x z.val) hj).trans (mul_comm _ _)
  exact ⟨hint.congr_fun heq ho.measurableSet, he.trans (setIntegral_congr_fun ho.measurableSet heq)⟩

end Langlands.Endoscopy.LieKernel
