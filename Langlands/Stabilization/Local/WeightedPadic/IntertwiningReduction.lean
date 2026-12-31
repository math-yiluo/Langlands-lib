import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeight
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Comparing standard fractions and restricting their Laurent support -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral TwistPolynomial
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r t

namespace StandardChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L Q : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {τ : TemperedOmega.{u} M}
  {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H']
  {m : RadicalMeasure L Q} {i : H →ₗ[ℂ] sections L e τ 0} {j : H' →ₗ[ℂ] sections Q e τ 0}
  {A B : IntertwinerFraction Λ H H'}

/-- Interior of the convergence set for the whole block. -/
def region (m : RadicalMeasure L Q) (i : H →ₗ[ℂ] sections L e τ 0)
    (j : H' →ₗ[ℂ] sections Q e τ 0) : Set (ComplexTwist Λ) :=
  interior {z | ∃ T, StandardIntegral L Q e τ m i j z T}

/-- A polynomial identity, including zeros of the denominator, at every
parameter where the integral exists. -/
def Clears (m : RadicalMeasure L Q) (i : H →ₗ[ℂ] sections L e τ 0)
    (j : H' →ₗ[ℂ] sections Q e τ 0) (A : IntertwinerFraction Λ H H') : Prop :=
  ∀ z T, StandardIntegral L Q e τ m i j z T →
    laurent A.num (twistValues z) = laurent A.den (twistValues z) • T

/-- The directional input uses injectivity only on a dense set of imaginary parameters. -/
def Direction (m : RadicalMeasure L Q) (i : H →ₗ[ℂ] sections L e τ 0)
    (j : H' →ₗ[ℂ] sections Q e τ 0) : Prop :=
  (region m i j).Nonempty ∧ ∃ A : IntertwinerFraction Λ H H',
    A.den ≠ 0 ∧ Clears m i j A ∧ Dense {s | Function.Injective (A.imaginary s)}

theorem continues (hd : (region m i j).Nonempty) (ha : A.den ≠ 0) (hc : Clears m i j A) :
    A.Continues L Q e τ m i j := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z,hz,hn⟩ := (dense ha).inter_open_nonempty _ isOpen_interior hd
    exact ⟨z,hz,hn⟩
  · intro z hz hn
    obtain ⟨T,ht⟩ := interior_subset hz
    rw [IntertwinerFraction.value, hc z T ht, inv_smul_smul₀ hn]
    exact ht

theorem relative (hΛ : FullLattice Λ) (hd : (region m i j).Nonempty)
    (ha : A.den ≠ 0) (hc : Clears m i j A) :
    ∃ B : IntertwinerFraction Λ H H', B.Continues L Q e τ m i j ∧ B.Relative L e := by
  obtain ⟨g⟩ := (hasLatticeCoordinates X).2.2.2
  let ρ := projectLinear L e g
  obtain ⟨pull,hp,_⟩ := existsUnique_dualProjection hΛ ρ
  obtain ⟨a,ha'⟩ : ∃ a, A.den a ≠ 0 := by
    by_contra! h
    exact ha (Finsupp.ext h)
  let B : IntertwinerFraction Λ H H' := ⟨slice ρ a A.num, slice ρ a A.den⟩
  refine ⟨B, continues hd (slice_nonzero ρ a ha') ?_, ?_⟩
  · intro z T ht
    exact slice_identity ρ pull hp a A.num A.den z T
      (Eventually.of_forall fun t => hc _ T (translate hp t ht))
  · intro x hx
    apply g.injective
    rw [map_zero]
    change ρ x = 0
    rcases Finset.mem_union.mp hx with h | h
    · exact slice_support ρ a A.num x h
    · exact slice_support ρ a A.den x h

theorem den_ne (ha : A.Continues L Q e τ m i j) : A.den ≠ 0 := by
  obtain ⟨z,_,hn⟩ := ha.1
  intro he
  apply hn
  simp [he,laurent]

section
omit [Module ℝ E]

theorem value_eq {z : Λ → ℂ} (ha : laurent A.den z ≠ 0) :
    laurent A.num z = laurent A.den z • A.value z := by
  rw [IntertwinerFraction.value, smul_inv_smul₀ ha]

theorem open_den (A : IntertwinerFraction Λ H H') :
    IsOpen {z : ComplexTwist Λ | laurent A.den (twistValues z) ≠ 0} :=
  isOpen_ne_fun (continuous_laurent A.den) continuous_const

end

theorem cross (hj : Function.Injective j) (ha : A.Continues L Q e τ m i j)
    (hb : B.Continues L Q e τ m i j) :
    ∀ z : ComplexTwist Λ,
      laurent B.den (twistValues z) • laurent A.num (twistValues z) =
      laurent A.den (twistValues z) • laurent B.num (twistValues z) := by
  obtain ⟨x,hx,_⟩ := ha.1
  have hd : (region m i j).Nonempty := ⟨x,hx⟩
  obtain ⟨z,hz,haz,hbz⟩ := ((dense (den_ne ha)).inter_of_isOpen_left (dense (den_ne hb))
    (open_den A)).inter_open_nonempty _ isOpen_interior hd
  apply ((FiniteExpansion.of_laurent B.den).smul (FiniteExpansion.of_laurent A.num)).eq_of_eventually
    ((FiniteExpansion.of_laurent A.den).smul (FiniteExpansion.of_laurent B.num)) z
  filter_upwards [isOpen_interior.mem_nhds hz, (open_den A).mem_nhds haz,
    (open_den B).mem_nhds hbz] with w hw hwA hwB
  have he := unique hj (ha.2 w hw hwA) (hb.2 w hw hwB)
  rw [value_eq (A := A) hwA, value_eq (A := B) hwB, he, smul_comm]

theorem agree (hj : Function.Injective j) (ha : A.Continues L Q e τ m i j)
    (hb : B.Continues L Q e τ m i j) (s : RealTorus Λ)
    (hs : laurent A.den (fun x => phase x s) ≠ 0)
    (ht : laurent B.den (fun x => phase x s) ≠ 0) : A.imaginary s = B.imaginary s := by
  have he := cross hj ha hb (unitary s)
  change laurent A.den (twistValues (unitary s)) ≠ 0 at hs
  change laurent B.den (twistValues (unitary s)) ≠ 0 at ht
  rw [value_eq (A := A) hs, value_eq (A := B) ht, smul_comm] at he
  exact (smul_right_injective _ ht) ((smul_right_injective _ hs) he)

theorem open_regular [FiniteDimensional ℂ H] (A : IntertwinerFraction Λ H H') :
    IsOpen A.regular := by
  let := FiniteDimensional.complete ℂ H
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨hs,hf⟩
  have hd := continuous_imaginary A.den
  have hc : ContinuousAt A.imaginary s :=
    (hd.continuousAt.inv₀ hs).smul (continuous_imaginary A.num).continuousAt
  exact inter_mem ((isOpen_ne_fun hd continuous_const).mem_nhds hs)
    (hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hf))

theorem le_rank [FiniteDimensional ℂ H'] (h : Direction m i j) :
    Module.finrank ℂ H ≤ Module.finrank ℂ H' := by
  obtain ⟨_, A, _, _, hs⟩ := h
  obtain ⟨s,hi⟩ := hs.nonempty
  exact LinearMap.finrank_le_finrank_of_injective (f := (A.imaginary s).toLinearMap) hi

theorem dense_regular [FiniteDimensional ℂ H] [FiniteDimensional ℂ H']
    (hj : Function.Injective j) (h : Direction m i j)
    (hr : Module.finrank ℂ H' ≤ Module.finrank ℂ H) (ha : A.Continues L Q e τ m i j) :
    Dense A.regular := by
  have hr' := le_antisymm (le_rank h) hr
  obtain ⟨hd, B, hB, hc, hi⟩ := h
  have hb := continues hd hB hc
  have hdA := dense_imaginary (den_ne ha)
  have hdB := dense_imaginary hB
  apply (hdA.inter_of_isOpen_left (hdB.inter_of_isOpen_left hi
      (isOpen_ne_fun (continuous_imaginary B.den) continuous_const))
    (isOpen_ne_fun (continuous_imaginary A.den) continuous_const)).mono
  rintro s ⟨h1,h2,h3⟩
  refine ⟨h1, ?_⟩
  rw [agree hj ha hb s h1 h2]
  let f := (B.imaginary s).toLinearMap
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) hr').mp h3
  exact ⟨(LinearEquiv.ofBijective f ⟨h3,hsur⟩).toContinuousLinearEquiv, rfl⟩

variable {Y : Type w} [AddCommGroup Y] [Module ℝ Y] {Γ : AddSubgroup Y}
  {g : Weighted.HeightImage X.α ≃+ Γ} {pull : RealTorus Γ →+ RealTorus Λ}

private theorem invariant_eval (ha : A.Relative L e) (hp : DualProjection (projectLinear L e g) pull)
    (s : RealTorus Λ) (t : RealTorus Γ) {V : Type*} [AddCommGroup V] [Module ℂ V] (p : Λ →₀ V)
      (hs : p.support ⊆ A.num.support ∪ A.den.support) :
      laurent p (fun x => phase x (s + pull t)) = laurent p (fun x => phase x s) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : projectLinear L e g x = 0 := by
      change g (Weighted.leviHeightLinear L.L (e.symm x)) = 0
      rw [ha x (hs hx),map_zero]
    change phase x (s + pull t) • p x = phase x s • p x
    rw [phase_add, hp, hx']
    simp [phase]

theorem invariant (ha : A.Relative L e) (hp : DualProjection (projectLinear L e g) pull)
    (s : RealTorus Λ) (t : RealTorus Γ) :
    (s + pull t ∈ A.regular ↔ s ∈ A.regular) ∧ A.imaginary (s + pull t) = A.imaginary s := by
  have hn := invariant_eval ha hp s t A.num Finset.subset_union_left
  have hd := invariant_eval ha hp s t A.den Finset.subset_union_right
  simp only [IntertwinerFraction.regular, Set.mem_ofPred_eq, IntertwinerFraction.imaginary,
    IntertwinerFraction.value, hd, hn, iff_self, and_self]

/-- Directional continuation on all fixed spaces, with existence of quotient measures. -/
def DirectionalStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L Q : SourceLevi X M) {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : Weighted.HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M),
    CommonLevi L Q → FullLattice Λ →
    Nonempty (RadicalMeasure L Q) ∧
    ∀ (m : RadicalMeasure L Q) (N : OpenSubgroup (rationalPoints X.G))
      {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
      {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H'] [FiniteDimensional ℂ H']
      (i : H →ₗ[ℂ] sections L e τ 0) (j : H' →ₗ[ℂ] sections Q e τ 0),
      FlatLevel L N → FlatLevel Q N → FixedBlock L e τ N i → FixedBlock Q e τ N j →
      Direction m i j

theorem reduce (forward : DirectionalStatement.{u,v,r,t})
    (backward : DirectionalStatement.{u,v,t,r}) : StandardIntertwiningStatement.{u,v,w,r,t} := by
  intro F _ _ _ _ _ X M L Q E _ _ Λ e τ hL hΛ
  obtain ⟨hm,hf⟩ := forward L Q e τ hL hΛ
  refine ⟨hm, common_flat L Q, ?_⟩
  intro m N H _ _ _ H' _ _ _ i j hLN hQN hi hj
  have h := hf m N i j hLN hQN hi hj
  obtain ⟨⟨m'⟩,hb⟩ := backward Q L e τ ⟨hL.1.symm, hL.2.1.symm, hL.2.2.symm⟩ hΛ
  have hr := le_rank (hb m' N j i hQN hLN hj hi)
  refine ⟨?_, fun A ha => ⟨open_regular A, dense_regular hj.1 h hr ha,
    fun B hB => cross hj.1 ha hB, ?_⟩⟩
  · obtain ⟨hd, A, hn, hc,_⟩ := h
    exact relative hΛ hd hn hc
  · intro hA Y _ _ Γ g pull hp
    exact invariant hA hp

end StandardChart
end Langlands.Stabilization.Local.WeightedPadic
