import Langlands.Endoscopy.Weighted.LieTermTransport

/-! # Fibres of the descended Lie sums and cancellation by adjoint conjugation -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open StableOrbit TwistedConjugacy MulAction LieOrbitFactor
open scoped Classical

universe t a b i j k v y

structure LieDescentRow (F : Type t) [Field F] where
  D : LieSumData.{t,a,b,i,j,k} F
  m : D.Measures
  factor : D.C → ℂ
  scalar : ℂ

namespace LieDescentRow

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (B : LieDescentRow.{t,a,b,i,j,k} F)

def term (c : B.D.C) : ℂ := B.scalar * (B.factor c * B.D.term B.m c)

def value : ℂ := B.scalar * B.D.value B.m B.factor

theorem sum_term :
    letI := Fintype.ofFinite B.D.C
    ∑ c, B.term c = B.value := by
  let _ := Fintype.ofFinite B.D.C
  change ∑ c, B.scalar * (B.factor c * B.D.term B.m c) =
    B.scalar * ∑ c, B.factor c * B.D.term B.m c
  rw [Finset.mul_sum]

/-- A nontrivial translation of the transfer factor, realized on the
same Lie representatives as the quotient integrals. -/
def Cancels : Prop :=
  ∃ (Γ S V A : Type t) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : Group S)
    (_ : MulDistribMulAction Γ S) (_ : MulAction Γ V) (_ : MulAction S V)
    (_ : SMulDistribClass Γ S V) (_ : CommGroup A) (_ : MulDistribMulAction Γ A)
    (x : fixedPoints Γ V) (d : LieOrbitFactor S x A) (hc : Subgroup.center S ≤ isotropy S x)
    (t₀ : adjointLifts Γ S) (f : B.D.L → V),
    d.adjointCharacter hc t₀ ≠ 1 ∧
    LieOrbitRepresentatives (fixedGroup Γ S) (orbit S x.val ∩ fixedPoints Γ V)
      (fun c => f (B.D.point c)) ∧
    B.factor = (fun c => d.factor (f (B.D.point c))) ∧
    ∀ c c', t₀.val • f (B.D.point c) ∈ orbit (fixedGroup Γ S) (f (B.D.point c')) →
      Nonempty (B.D.TermTransport B.m c c')

theorem value_zero (h : B.Cancels) : B.value = 0 := by
  obtain ⟨Γ, S, V, A, gΓ, top, gS, aS, aV, sV, sm, gA, aA, x, d, hc, t₀, f,
    hn, hrep, hfactor, hchange⟩ := h
  unfold value
  rw [hfactor]
  apply mul_eq_zero_of_right
  apply B.D.value_zero B.m d hc t₀ hn f hrep
  intro c c' he
  obtain ⟨T⟩ := hchange c c' he
  exact T.term_eq

variable {ι : Type v} [Fintype ι] {R : Type y} [Fintype R]
  (W : ι → LieDescentRow.{t,a,b,i,j,k} F)

/-- The normalized summand at a group class is the contribution from its
fibre, averaged over `n` surviving prime-to-residue-characteristic classes. -/
def Groups (J : R → ℂ) : Prop :=
  letI : ∀ d, Fintype (W d).D.C := fun _ => Fintype.ofFinite _
  ∃ (n : ℕ) (_ : 0 < n) (toClass : ∀ d, Fin n → (W d).D.C → R), ∀ r,
    J r = (n : ℂ)⁻¹ * ∑ d, ∑ s, ∑ c, if toClass d s c = r then (W d).term c else 0

theorem sum_eq {J : R → ℂ} (h : Groups W J) :
    ∑ r, J r = ∑ d, (W d).value := by
  let _ : ∀ d, Fintype (W d).D.C := fun _ => Fintype.ofFinite _
  obtain ⟨n, hn, f, hf⟩ := h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [hf]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hd (d : ι) :
      (∑ r, ∑ s, ∑ c, if f d s c = r then (W d).term c else 0) =
      (n : ℂ) * (W d).value := by
    rw [Finset.sum_comm]
    have hs (s : Fin n) :
        (∑ r, ∑ c, if f d s c = r then (W d).term c else 0) = (W d).value := by
      rw [Finset.sum_comm]
      simpa using (W d).sum_term
    simp [hs]
  simp_rw [hd]
  rw [← Finset.mul_sum, inv_mul_cancel_left₀ hn']

end LieDescentRow
end Langlands.Endoscopy.Weighted
