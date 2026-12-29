import Langlands.Endoscopy.LieKernel.RegularDescent
import Langlands.Endoscopy.LieKernel.RegularLocusProof
import Langlands.Endoscopy.LieKernel.OrbitalConvergence
import Langlands.Endoscopy.LieKernel.WeylFibres
import Langlands.Endoscopy.LieKernel.WeylReduction
import Langlands.Endoscopy.Weighted.AdjointSliceNearOne
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # A compactly supported lift on a regular slice -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Descent

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis Filter _root_.Topology WeylFibres
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
open scoped ENNReal

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {y : Space G}

set_option maxHeartbeats 800000 in
/-- At a regular point with the given torus, both the Cartan coordinate and the coset
coordinate can be restricted to arbitrarily small neighborhoods. -/
theorem orb_nhds (hG : IsConnectedReductive G) (hy : Regular G y)
    {z : Cartan G y} (hz : Regular G z.val) (ht : torus G z.val = torus G y)
    {q : LeftQuotient (torus G y)} {V : Set (Cartan G y)} (hV : V ∈ 𝓝 z)
    {D : Set (LeftQuotient (torus G y))} (hD : D ∈ 𝓝 q) :
    orb hy '' (V ×ˢ D) ∈ 𝓝 (orb hy (z, q)) := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  have : Smooth G.X.hom := hG.smooth
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  obtain ⟨M, hM, hMV⟩ := (mem_nhds_induced Subtype.val z V).mp hV
  have hC := (WeylCartanFacts.cartan_eq_iff_torus_eq hy hz).2 ht
  have hsup : Cartan G y ⊔ LinearMap.range (LieAlgebra.ad F (Space G) z.val) = ⊤ := by
    conv => lhs; lhs; rw [← hC]
    exact (WeylCartanFacts.isCompl_cartan_range hz).sup_eq_top
  have hq : Continuous (fun a : rationalPoints G => leftQuotientMap (torus G y) (a⁻¹ * g)) :=
    (leftQuotient_isOpenQuotientMap _).continuous.comp (continuous_inv.mul continuous_const)
  have hQ : {a : rationalPoints G | leftQuotientMap (torus G y) (a⁻¹ * g) ∈ D} ∈ 𝓝 1 :=
    (hq.tendsto' 1 (Quotient.mk _ g) (by simp [leftQuotientMap])) hD
  have hs := adjointSlice_nhds_one G z.val (Cartan G y) z.property hsup hM hQ
  rw [orb_mk]
  have hg : Tendsto (fun w : Space G => g • w) (𝓝 (g⁻¹ • z.val)) (𝓝 z.val) :=
    (continuous_const_smul g).tendsto' _ _ (smul_inv_smul _ _)
  apply mem_of_superset (mem_map.mp (hg hs))
  rintro w ⟨a, ha, v, hv, hvM, he⟩
  refine ⟨(⟨v, hv⟩, leftQuotientMap _ (a⁻¹ * g)), ⟨hMV hvM, ha⟩, ?_⟩
  rw [orb_leftQuotientMap, mul_inv_rev, inv_inv, mul_smul]
  exact (congrArg (fun x : Space G => g⁻¹ • x) he).trans (inv_smul_smul _ _)

omit [CharZero F] in
/-- A compact open piece of the homogeneous space of positive finite volume. -/
theorem exists_piece (P : Kernel G ψ) (hy : Regular G y) :
    ∃ D : Set (LeftQuotient (torus G y)), IsOpen D ∧ IsCompact D ∧
      0 < (P.measures y hy).ν.real D := by
  have := rationalPoint_locallyCompactSpace F G
  have := rationalPoint_t2Space F G
  have : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  have : (P.measures y hy).ν.Regular := (P.measures y hy).compat.regular
  have : (P.measures y hy).ν.IsOpenPosMeasure := (P.measures y hy).compat.isOpenPosMeasure
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (1 : rationalPoints G)
  obtain ⟨W, ⟨hWo, hW⟩, hWK⟩ := (nhds_basis_isClopen (1 : rationalPoints G)).mem_iff.mp hK
  have hc := (hKc.of_isClosed_subset hWo.isClosed hWK).image
    (leftQuotient_isOpenQuotientMap (torus G y)).continuous
  have ho := (leftQuotient_isOpenQuotientMap (torus G y)).isOpenMap W hWo.isOpen
  exact ⟨_, ho, hc, ENNReal.toReal_pos (ho.measure_pos _ ⟨_, 1, hW, rfl⟩).ne'
    hc.measure_lt_top.ne⟩

variable {U : Set (Cartan G y)}

/-- A transversal with constant stabilizer gives unique coordinates even with the
whole quotient as second factor. -/
theorem orb_injective (hy : Regular G y)
    (hr : ∀ z ∈ U, Regular G z.val ∧ torus G z.val = torus G y)
    (hu : ∀ z ∈ U, ∀ w ∈ U, ∀ g : rationalPoints G, g • z.val = w.val → z = w)
    {z w : Cartan G y} (hz : z ∈ U) (hw : w ∈ U) {p q : LeftQuotient (torus G y)}
    (he : orb hy (z, p) = orb hy (w, q)) : z = w ∧ p = q := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep p
  obtain ⟨h, rfl⟩ := Quotient.exists_rep q
  rw [orb_mk, orb_mk] at he
  have he' : (h * g⁻¹) • z.val = w.val := by rw [mul_smul, he, smul_inv_smul]
  obtain rfl := hu z hz w hw _ he'
  refine ⟨rfl, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
  rw [← (hr z hz).2]
  exact he'

set_option maxHeartbeats 1000000 in
/-- Extend the function on a compact open rectangle by zero after applying the orbit map. -/
theorem extend_rectangle (hG : IsConnectedReductive G) (hy : Regular G y)
    (ho : IsOpen U) (hc : IsCompact U)
    (hr : ∀ z ∈ U, Regular G z.val ∧ torus G z.val = torus G y)
    (hu : ∀ z ∈ U, ∀ w ∈ U, ∀ g : rationalPoints G, g • z.val = w.val → z = w)
    {D : Set (LeftQuotient (torus G y))} (hDo : IsOpen D) (hDc : IsCompact D)
    (b : Cartan G y → ℂ) (hb : ∀ z ∈ U, ∀ᶠ w in 𝓝 z, b w = b z) :
    ∃ f : SchwartzBruhat (Space G), tsupport f.val ⊆ orb hy '' (U ×ˢ D) ∧
      ∀ z ∈ U, ∀ q, f.val (orb hy (z, q)) = D.indicator (fun _ => b z) q := by
  classical
  have : T2Space (Space G) := (space_t2_locallyCompact (G := G)).1
  let A := orb hy '' (U ×ˢ D)
  have hA : IsCompact A := (hc.prod hDc).image (continuous_orb hy)
  let f : Space G → ℂ := fun x => if h : x ∈ A then b (Classical.choose h).1 else 0
  have hf : ∀ z ∈ U, ∀ q ∈ D, f (orb hy (z, q)) = b z := by
    intro z hz q hq
    have h : orb hy (z, q) ∈ A := ⟨(z, q), ⟨hz, hq⟩, rfl⟩
    dsimp only [f]
    rw [dite_eq_left h]
    exact congrArg b (orb_injective hy hr hu (Classical.choose_spec h).1.1 hz
      (Classical.choose_spec h).2).1
  have hf0 : ∀ x ∉ A, f x = 0 := fun x hx => dite_eq_right hx
  have hsub : Function.support f ⊆ A := fun x hx => by
    by_contra he
    exact hx (hf0 x he)
  have hl : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨⟨z, q⟩, ⟨hz, hq⟩, rfl⟩ := hx
      rw [hf z hz q hq]
      have hV : U ∩ {w | b w = b z} ∈ 𝓝 z := inter_mem (ho.mem_nhds hz) (hb z hz)
      apply eventually_of_mem (orb_nhds hG hy (hr z hz).1 (hr z hz).2 hV (hDo.mem_nhds hq))
      rintro _ ⟨⟨w, r⟩, ⟨⟨hw, he⟩, hd⟩, rfl⟩
      exact (hf w hw r hd).trans he
    · rw [hf0 x hx]
      exact eventually_of_mem (hA.isClosed.isOpen_compl.mem_nhds hx) hf0
  refine ⟨⟨f, hl, HasCompactSupport.of_support_subset_isCompact hA hsub⟩,
    closure_minimal hsub hA.isClosed, ?_⟩
  intro z hz q
  by_cases hq : q ∈ D
  · rw [Set.indicator_of_mem hq]
    exact hf z hz q hq
  · rw [Set.indicator_of_notMem hq]
    apply hf0
    rintro ⟨⟨w, r⟩, ⟨hw, hd⟩, he⟩
    exact hq ((orb_injective hy hr hu hw hz he).2 ▸ hd)
/-- All rational conjugates of the given part of a Cartan. -/
def saturation (U : Set (Cartan G y)) : Set (Space G) :=
  {v | ∃ z ∈ U, ∃ g : rationalPoints G, g • z.val = v}

omit [CharZero F] in
/-- The orbital integral vanishes when the whole orbit misses the support. -/
theorem zero_off (P : Kernel G ψ) {f : SchwartzBruhat (Space G)}
    (hs : tsupport f.val ⊆ saturation U) (v : Space G) (hv : v ∉ saturation U) :
    P.J v f = 0 := by
  unfold Kernel.J
  split
  · have h : ActionOrbital.orbitFunction (rationalPoints G) v f.val = 0 := by
      funext q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      change f.val (g⁻¹ • v) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro he
      obtain ⟨z, hz, a, ha⟩ := hs he
      exact hv ⟨z, hz, g * a, by rw [mul_smul, ha, smul_inv_smul]⟩
    simp [ActionOrbital.orbitalIntegral, h]
  · rfl

set_option maxHeartbeats 1000000 in
/-- Lift the prescribed values by dividing by the discriminant factor and the volume
of the chosen piece of the quotient. Coherence allows one quotient for all points. -/
theorem lift_test (hP : P.IsKernel) (hy : Regular G y) (ho : IsOpen U) (hc : IsCompact U)
    (hr : ∀ z ∈ U, Regular G z.val ∧ torus G z.val = torus G y)
    (hu : ∀ z ∈ U, ∀ w ∈ U, ∀ g : rationalPoints G, g • z.val = w.val → z = w)
    {φ : Cartan G y → ℂ} (hφ : ∀ z ∈ U, ∀ᶠ w in 𝓝 z, φ w = φ z) :
    ∃ f : SchwartzBruhat (Space G), tsupport f.val ⊆ saturation U ∧
      ∀ z ∈ U, ∀ g : rationalPoints G, P.J (g • z.val) f = φ z := by
  classical
  obtain ⟨D, hDo, hDc, hD⟩ := exists_piece P hy
  let c := (P.measures y hy).ν.real D
  let b (z : Cartan G y) := φ z / ((lieDiscriminantFactor F z.val : ℂ) * c)
  have hb : ∀ z ∈ U, ∀ᶠ w in 𝓝 z, b w = b z := by
    intro z hz
    have ht := ((RegularLocusProof.regularLocus G hP.reductive).2.2 z.val (hr z hz).1).2
    filter_upwards [hφ z hz, (continuous_subtype_val.tendsto z).eventually ht] with w hw he
    simp only [b, hw, he.2.1]
  obtain ⟨f, hs, hf⟩ := extend_rectangle hP.reductive hy ho hc hr hu hDo hDc b hb
  refine ⟨f, hs.trans ?_, ?_⟩
  · rintro _ ⟨⟨z, q⟩, ⟨hz, -⟩, rfl⟩
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    exact ⟨z, hz, g⁻¹, rfl⟩
  intro z hz g
  rw [P.J_smul hP.coherent]
  obtain ⟨hzr, hzt⟩ := hr z hz
  have ht : ∀ t : torus G y, ∀ a : rationalPoints G,
      f.val ((t.val * a)⁻¹ • z.val) = f.val (a⁻¹ • z.val) := by
    intro t a
    rw [mul_inv_rev, mul_smul, smul_eq_of_torus_eq hzt _ ((torus G y).inv_mem t.property)]
  have he : descend (torus G y) (fun a => f.val (a⁻¹ • z.val)) ht = D.indicator (fun _ => b z) := by
    funext q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact hf z hz (Quotient.mk _ a)
  have hd : 0 < lieDiscriminantFactor F z.val :=
    Real.sqrt_pos_of_pos ((LocalField.residueNormalizedAbsoluteValue F).pos hzr.1)
  have hdc : (lieDiscriminantFactor F z.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  unfold Kernel.J
  rw [dite_eq_left hzr, orbitalIntegral_eq_of_torus_eq hP.coherent hy hzr hzt _ ht, he,
    integral_indicator_const _ hDo.measurableSet, Complex.real_smul, ← mul_assoc]
  rw [mul_comm]
  exact div_mul_cancel₀ _ (mul_ne_zero hdc hcc)

end Langlands.Endoscopy.LieKernel.Descent
