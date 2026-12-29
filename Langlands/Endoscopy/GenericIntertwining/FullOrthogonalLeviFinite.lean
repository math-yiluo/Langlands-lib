import Langlands.Endoscopy.Classical.TitsEvenFullClassificationProof
import Langlands.Endoscopy.GenericIntertwining.LeviChambers

/-! # Finiteness of the parabolic decompositions of a standard Levi subgroup of `O_{2m+2}`

For the full orthogonal group `ClassicalTits.Even.fullPoints m d` over a p-adic field and a
standard flag `e`, the set `P(M)` (`parabolicsWithLevi`) of parabolic decompositions with Levi
factor `M = (fullParabolic hf F e).M` that are conjugate to standard ones is finite. A field
`L` containing a square root of `d` is used only in the proof, to read group elements as
matrices through the frame `fullFrame`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Aubert.General
open ClassicalTits.Even (fullPoints fullParabolic FullParabolicStatement fullFrame special)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v w

/-- There are finitely many sets of cuts of `[1, m]`. -/
theorem full_finite_cuts (m : ℕ) : Finite (EvenOrthogonal.Cuts m) := by
  refine Finite.of_injective (β := ((Finset.range (m + 1)).powerset : Set (Finset ℕ)))
    (fun c => ⟨c.ends, Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (c.bounds k hk).2))⟩) ?_
  rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
  simp only [Subtype.mk.injEq] at h
  subst h
  rfl

/-- A field has finitely many square roots of a given element. -/
theorem finite_sqrt {K : Type*} [Field K] (d : K) : Finite {r : K // r ^ 2 = d} := by
  have h : Set.Finite {r : K | r ^ 2 = d} := by
    refine (Polynomial.finite_setOfPred_isRoot
      (Polynomial.X_pow_sub_C_ne_zero (n := 2) two_pos d)).subset ?_
    intro r hr
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hr ⊢
    rw [hr, sub_self]
  exact h.to_subtype

/-- There are finitely many standard flags of the even orthogonal group. -/
theorem full_finite_standardFlag (m : ℕ) {K : Type*} [Field K] (d : Kˣ) :
    Finite (EvenOrthogonal.StandardFlag m d) := by
  have := full_finite_cuts m
  have := finite_sqrt (d : K)
  refine Finite.of_injective (fun s : EvenOrthogonal.StandardFlag m d => (s.cuts, s.wing)) ?_
  rintro ⟨c, w⟩ ⟨c', w'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- There are finitely many signed permutations of `n` letters. -/
theorem full_finite_signed (n : ℕ) : Finite (Signed n) :=
  Finite.of_injective (fun a : Signed n => (a.perm, a.flip))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; simpa using h)

/-- Through a faithful frame, a conjugate `g D g⁻¹` of a parabolic decomposition depends only
on the matrix of `g` modulo the matrices of the Levi factor `D.M`: if `g` and `g'` are read as
`X · read y` and `X · read y'` with `y, y' ∈ D.M`, then `g' ∈ g D.M`, and the conjugates of
`D.P` and `D.N` by `g` and by `g'` agree. -/
theorem Frame.leviParabolic_eq_of_read {k : Kind} {n : ℕ} {K : Type v} [Field K]
    {G : Type*} [Group G] [TopologicalSpace G] {A : Frame k n K G} (hA : A.Faithful)
    {M : Subgroup G} {D : Parabolic G} {Q Q' : LeviParabolic M} {g g' y y' : G}
    {X : Square k n K} (hy : y ∈ D.M) (hy' : y' ∈ D.M)
    (hP : conjugateSubgroup g D.P = Q.P) (hN : conjugateSubgroup g D.N = Q.N)
    (hP' : conjugateSubgroup g' D.P = Q'.P) (hN' : conjugateSubgroup g' D.N = Q'.N)
    (hg : A.read g = X * A.read y) (hg' : A.read g' = X * A.read y') : Q = Q' := by
  have h1 : ∀ z : G, A.read z * A.read z⁻¹ = 1 := fun z => by
    rw [← hA.2.2, mul_inv_cancel, hA.2.1]
  have hgy : g * y⁻¹ = g' * y'⁻¹ := hA.1 (by
    rw [hA.2.2, hA.2.2, hg, hg', mul_assoc, mul_assoc, h1, h1])
  set u := y⁻¹ * y' with hu_def
  have hu : u ∈ D.M := D.M.mul_mem (D.M.inv_mem hy) hy'
  have huP : u ∈ D.P := D.split.1 hu
  have hgu : g' = g * u := by
    calc g' = g' * y'⁻¹ * y' := by group
      _ = g * y⁻¹ * y' := by rw [hgy]
      _ = g * u := by rw [hu_def, mul_assoc]
  have hconj : ∀ x : G, g'⁻¹ * x * g' = u⁻¹ * (g⁻¹ * x * g) * u := fun x => by
    rw [hgu]; group
  have hPeq : conjugateSubgroup g' D.P = conjugateSubgroup g D.P := by
    ext x
    rw [mem_conjugateSubgroup, mem_conjugateSubgroup, hconj,
      Subgroup.mul_mem_cancel_right _ huP, Subgroup.mul_mem_cancel_left _ (D.P.inv_mem huP)]
  have hNeq : conjugateSubgroup g' D.N = conjugateSubgroup g D.N := by
    ext x
    have hnorm := (Subgroup.mem_normalizer_iff.mp (D.split.2.2.1 (D.P.inv_mem huP)))
      (g⁻¹ * x * g)
    rw [inv_inv] at hnorm
    rw [mem_conjugateSubgroup, mem_conjugateSubgroup, hconj]
    exact hnorm.symm
  obtain ⟨P, N, s, c⟩ := Q
  obtain ⟨P', N', s', c'⟩ := Q'
  have e1 : P = P' := hP.symm.trans (hPeq.symm.trans hP')
  have e2 : N = N' := hN.symm.trans (hNeq.symm.trans hN')
  subst e1
  subst e2
  rfl

/-- Conjugation preserves `SO_{2m+2}` inside `O_{2m+2}`. -/
theorem conj_mem_special_iff {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : F.Carrierˣ} (g h : fullPoints m d) :
    g * h * g⁻¹ ∈ special m d ↔ h ∈ special m d := by
  have mem (x : fullPoints m d) : x ∈ special m d ↔ GeneralLinear.determinant x.val = 1 :=
    ⟨fun h => h.2, fun hx => ⟨x.property, hx⟩⟩
  rw [mem, mem, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul,
    map_inv, mul_comm (GeneralLinear.determinant g.val), mul_inv_cancel_right]

/-- For the full orthogonal group `O_{2m+2}` over a p-adic field `F` and a standard flag `e`,
the parabolic decompositions with Levi factor `M = (fullParabolic hf F e).M` that are
conjugate to standard ones form a finite set. The field `L` with a square root `ρ` of `d`
serves only to read elements as matrices. -/
theorem parabolicsWithLevi_fullParabolic_finite (hf : FullParabolicStatement.{u})
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
    (L : Type w) [Field L] [CharZero L] [Algebra F.Carrier L] (ρ : L)
    (hρ : ρ ^ 2 = algebraMap F.Carrier L d) (e : EvenOrthogonal.StandardFlag m d) :
    (parabolicsWithLevi (fun i => fullParabolic hf F i) (fullParabolic hf F e).M).Finite := by
  classical
  let A := fullFrame m d ρ hρ
  have hA : A.Faithful :=
    (ClassicalTits.Even.fullGeometry F m d L ρ hρ e (fullParabolic hf F e) rfl).1.1
  let T : EvenOrthogonal.StandardFlag m d × Signed (m + 1) →
      Set (LeviParabolic (fullParabolic hf F e).M) := fun ia =>
    {Q | ∃ g : fullPoints m d, ∃ y ∈ (fullParabolic hf F ia.1).M,
      conjugateSubgroup g (fullParabolic hf F ia.1).P = Q.P ∧
      conjugateSubgroup g (fullParabolic hf F ia.1).N = Q.N ∧
      A.read g = matrix .even L ia.2 * A.read y}
  have := full_finite_standardFlag m d
  have := full_finite_signed (m + 1)
  refine (Set.finite_iUnion (f := T) fun ia => ?_).subset (fun Q hQ => ?_)
  · refine Set.Subsingleton.finite ?_
    rintro Q ⟨g, y, hy, hP, hN, hg⟩ Q' ⟨g', y', hy', hP', hN', hg'⟩
    exact Frame.leviParabolic_eq_of_read hA hy hy' hP hN hP' hN' hg hg'
  · obtain ⟨i, g, hM, hP, hN⟩ := hQ
    have hcarry : A.CarriesConnected (fullParabolic hf F i) (fullParabolic hf F e) g := by
      intro h
      rw [Subgroup.mem_inf, Subgroup.mem_inf, ← hM, mem_conjugateSubgroup]
      change _ ↔ _ ∧ g * h * g⁻¹ ∈ special m d
      rw [conj_mem_special_iff]
      have : g⁻¹ * (g * h * g⁻¹) * g = h := by group
      rw [this]
      rfl
    obtain ⟨a, ⟨-, -, y, hy, hread⟩, -⟩ :=
      (ClassicalTits.Even.fullClassifies F m d L ρ hρ i e (fullParabolic hf F i)
        (fullParabolic hf F e) rfl rfl g).mp hcarry
    exact Set.mem_iUnion.mpr ⟨(i, a), g, y, (Subgroup.mem_inf.mp hy).1, hP, hN, hread⟩

end Langlands.Endoscopy.GenericIntertwining
