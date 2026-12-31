import Langlands.Stabilization.Local.WeightedPadic.StandardPairs

/-! # Global Laurent presentations of regular fixed-space weights -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ComplexConjugate

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

namespace LaurentWeight

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def ev (s : RealTorus Λ) : (Λ →₀ V) →+ V where
  toFun p := laurent p (fun x => phase x s)
  map_zero' := by simp [laurent]
  map_add' p q := Finsupp.sum_add_index' (h := fun x v => phase x s • v)
    (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _)

private theorem ev_single (s : RealTorus Λ) (x : Λ) (v : V) :
    ev s (Finsupp.single x v) = phase x s • v :=
  Finsupp.sum_single_index (h := fun y w => phase y s • w) (smul_zero _)

private theorem phase_sub (s : RealTorus Λ) (x y : Λ) :
    phase (x - y) s = conj (phase y s) * phase x s := by
  simp only [phase, AddSubgroup.coe_sub, map_sub, Complex.ofReal_sub, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  ring

/-- Multiply an operator Laurent polynomial by the reflected conjugate of a scalar one. -/
def combine (q : Λ →₀ ℂ) (p : Λ →₀ V) : Λ →₀ V :=
  ∑ y ∈ q.support, ∑ x ∈ p.support, Finsupp.single (x - y) (conj (q y) • p x)

private theorem ev_combine (s : RealTorus Λ) (q : Λ →₀ ℂ) (p : Λ →₀ V) :
    ev s (combine q p) = conj (ev s q) • ev s p := by
  simp only [combine, map_sum, ev_single, phase_sub]
  change _ = conj (∑ y ∈ q.support, phase y s * q y) • ∑ x ∈ p.support, phase x s • p x
  rw [map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_smul, ← mul_smul, mul_right_comm]

private theorem ev_continuous (q : Λ →₀ ℂ) : Continuous (fun s => ev s q) := by
  change Continuous (fun s => ∑ x ∈ q.support, phase x s * q x)
  exact continuous_finsetSum _ fun x _ => (phase_continuous x).mul continuous_const

/-- Denominators nonvanishing at individual torus points give a denominator
nonvanishing on the whole torus, for a fixed cleared identity on `S`. -/
theorem global (hl : FullLattice Λ) (S : Set (RealTorus Λ)) (W : RealTorus Λ → V)
    (h : ∀ t : RealTorus Λ, ∃ (p : Λ →₀ V) (q : Λ →₀ ℂ), laurent q (fun x => phase x t) ≠ 0 ∧
      ∀ s ∈ S, laurent p (fun x => phase x s) = laurent q (fun x => phase x s) • W s) :
    ∃ (P : Λ →₀ V) (Q : Λ →₀ ℂ), (∀ t, laurent Q (fun x => phase x t) ≠ 0) ∧
      ∀ s ∈ S, W s = (laurent Q (fun x => phase x s))⁻¹ • laurent P (fun x => phase x s) := by
  choose p q hn he using h
  have : CompactSpace (RealTorus Λ) := hl.compact
  let U := fun t => {s | ev s (q t) ≠ 0}
  have ho : ∀ t, IsOpen (U t) := fun t => isOpen_ne_fun (ev_continuous (q t)) continuous_const
  have hc : Set.univ ⊆ ⋃ t, U t := fun s _ => Set.mem_iUnion.mpr ⟨s, hn s⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let P := ∑ t ∈ I, combine (q t) (p t)
  let Q := ∑ t ∈ I, combine (q t) (q t)
  have hQ (s) : ev s Q ≠ 0 := by
    obtain ⟨t, ht, hts⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ s))
    have hpos : 0 < ∑ u ∈ I, ‖ev s (q u)‖ ^ 2 :=
      Finset.sum_pos' (fun u _ => sq_nonneg _) ⟨t, ht, pow_pos (norm_pos_iff.mpr hts) 2⟩
    have hval : ev s Q = ((∑ u ∈ I, ‖ev s (q u)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Q, map_sum, ev_combine, smul_eq_mul, Complex.conj_mul', Complex.ofReal_sum,
        Complex.ofReal_pow]
    rw [hval]
    exact_mod_cast hpos.ne'
  refine ⟨P, Q, hQ, ?_⟩
  intro s hs
  have heq : ev s P = ev s Q • W s := by
    simp only [P, Q, map_sum, ev_combine, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro t _
    have hps : ev s (p t) = ev s (q t) • W s := he t s hs
    rw [hps, smul_assoc]
  change W s = (ev s Q)⁻¹ • ev s P
  rw [heq, inv_smul_smul₀ (hQ s)]

end LaurentWeight

/-- The standard pairs, wall identities, and unitary removal of poles yield
regular weights separately at every compact-open level. -/
theorem blockAssembly : BlockAssemblyStatement.{u,v,r} := by
  intro hst hw hu F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ hl N hn
  obtain ⟨D, S, h⟩ := C.standardPairs τ N hst hl hn
  have hr := h.regularData hw hl
  obtain ⟨P, Q, hnq, he⟩ := LaurentWeight.global hl S
    (fun s => WeightedReal.RegularWeight.weight R a (D.J s) (D.opp s)) (hu C τ hl N D S h hr)
  let D' : C.Block τ := { D with numerator := P, denominator := Q }
  refine ⟨D', S, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2, hnq, fun s hs => ⟨hr s hs, he s hs⟩⟩

end Langlands.Stabilization.Local.WeightedPadic
