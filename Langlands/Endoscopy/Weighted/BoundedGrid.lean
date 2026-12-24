import Langlands.Endoscopy.Weighted.GridSpecialization

/-! # Grid bounds for systems of bounded degree -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.GridSpecialization

open MvPolynomial

universe u v w a b

variable {ι : Type v} {ξ : Type w} {σ : Type a}
  {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- After fixing the parameters `Y`, all common zeros of the equations `g`
in the auxiliary variables also satisfy `f = 0`. -/
def Avoids (g : σ → MvPolynomial (ξ ⊕ ι) K) (f : MvPolynomial (ξ ⊕ ι) K) (Y : ι → Ω) : Prop :=
  ∀ z : ξ → Ω, (∀ i, aeval (Sum.elim z Y) (g i) = 0) → aeval (Sum.elim z Y) f = 0

private theorem box_finite (τ : Type*) [Finite τ] (d : ℕ) :
    {m : τ →₀ ℕ | ∀ i, m i ≤ d}.Finite := by
  let s : Set (τ →₀ ℕ) := {m | ∀ i, m i ≤ d}
  let e : s → τ → Fin (d + 1) := fun m i => ⟨m.val i, Nat.lt_succ_of_le (m.property i)⟩
  exact Finite.of_injective e fun _ _ h => Subtype.ext (Finsupp.ext fun i =>
    congrArg Fin.val (congrFun h i))

private def box (τ : Type*) [Finite τ] (d : ℕ) : Finset (τ →₀ ℕ) :=
  (box_finite τ d).toFinset

private theorem mem_box {τ : Type*} [Finite τ] {m : τ →₀ ℕ} {d : ℕ}
    {p : MvPolynomial τ K} (h : p.totalDegree ≤ d) (hm : m ∈ p.support) : m ∈ box τ d := by
  rw [box, Set.Finite.mem_toFinset]
  exact fun i => (le_degreeOf_of_mem_support i hm).trans ((degreeOf_le_totalDegree p i).trans h)

private abbrev ParamRing (σ τ : Type*) := MvPolynomial (ℕ ⊕ (Option σ × (τ →₀ ℕ))) ℤ

private def template (τ : Type*) [Finite τ] (d : ℕ) (i : Option σ) :
    MvPolynomial τ (ParamRing σ τ) :=
  ∑ m ∈ box τ d, monomial m (X (Sum.inr (i, m)))

private theorem realize {τ : Type*} [Finite τ] [Countable K] (p : Option σ → MvPolynomial τ K)
    {d : ℕ} (hd : ∀ i, (p i).totalDegree ≤ d) :
    ∃ φ : ParamRing σ τ →+* K, Function.Surjective φ ∧
      ∀ i, MvPolynomial.map φ (template τ d i) = p i := by
  classical
  obtain ⟨r, hr⟩ := exists_surjective_nat K
  let φ : ParamRing σ τ →+* K :=
    eval₂Hom (Int.castRingHom K) (Sum.elim r fun a => (p a.1).coeff a.2)
  refine ⟨φ, ?_, ?_⟩
  · intro x
    obtain ⟨n, rfl⟩ := hr x
    exact ⟨X (Sum.inl n), eval₂Hom_X' ..⟩
  intro i
  simp only [template, map_sum, map_monomial, φ, eval₂Hom_X', Sum.elim_inr]
  refine Eq.trans (Finset.sum_subset (fun m hm => mem_box (hd i) hm) ?_).symm (p i).as_sum.symm
  intro m _ hm
  rw [notMem_support_iff.mp hm, map_zero]

private theorem transfer {R : Type*} [CommRing R] (φ : R →+* K) (η : MvPolynomial ι R →+* Ω)
    (Y : ι → Ω) (hc : ∀ r, η (C r) = algebraMap K Ω (φ r)) (hx : ∀ i, η (X i) = Y i)
    (p : Option σ → MvPolynomial (ξ ⊕ ι) R) :
    Excludes (Set.range fun i => sumAlgEquiv R ξ ι (p (some i)))
      (sumAlgEquiv R ξ ι (p none)) η ↔
    Avoids (fun i => MvPolynomial.map φ (p (some i))) (MvPolynomial.map φ (p none)) Y := by
  have he (z : ξ → Ω) : (eval₂Hom η z).comp (sumAlgEquiv R ξ ι).toRingHom =
      (aeval (Sum.elim z Y)).toRingHom.comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [hc]
    · rintro (i | i) <;> simp [hx]
  have h (z : ξ → Ω) (q : MvPolynomial (ξ ⊕ ι) R) :
      eval₂Hom η z (sumAlgEquiv R ξ ι q) = aeval (Sum.elim z Y) (MvPolynomial.map φ q) :=
    DFunLike.congr_fun (he z) q
  simp only [Excludes, Avoids, Set.forall_mem_range, h]

/-- The bound is uniform in the countable field and all coefficients of the
system, with only the variable and equation indices and degree bound fixed. -/
theorem bounded (ι : Type v) (ξ : Type w) (σ : Type a) [Finite ι] [Finite ξ] [Finite σ]
    (d : ℕ) :
    ∃ q : ℕ, ∀ {K : Type u} [Field K] [Countable K] (T : Finset K), q < T.card →
      ∀ (g : σ → MvPolynomial (ξ ⊕ ι) K) (f : MvPolynomial (ξ ⊕ ι) K),
      (∀ i, (g i).totalDegree ≤ d) → f.totalDegree ≤ d →
      (∀ (Ω : Type (max a v w)) [Field Ω] [Algebra K Ω] (Y : ι → Ω),
        AlgebraicIndependent K Y → Avoids g f Y) →
      ∃ y : ι → K, (∀ i, y i ∈ T) ∧ ∀ (Ω : Type b) [Field Ω] [Algebra K Ω],
        Avoids g f (algebraMap K Ω ∘ y) := by
  let R := ParamRing σ (ξ ⊕ ι)
  let p : Option σ → MvPolynomial (ξ ⊕ ι) R := template _ d
  let G := Set.range fun i => sumAlgEquiv R ξ ι (p (some i))
  let F := sumAlgEquiv R ξ ι (p none)
  have hG : G.Finite := Set.finite_range _
  obtain ⟨q, hq⟩ := specialize.{u,v,w,_,b} hG F
  refine ⟨q, ?_⟩
  intro K _ _ T hT g f hg hf h
  obtain ⟨φ, hφ, hp⟩ := realize (Option.elim · f g) (d := d) (by rintro (_ | i); exact hf; exact hg i)
  change ∀ i, MvPolynomial.map φ (p i) = Option.elim i f g at hp
  have hgen : ∀ (Ω : Type (max a v w)) [Field Ω] [Algebra K Ω] (Y : ι → Ω),
      AlgebraicIndependent K Y → Excludes G F ((aeval Y).toRingHom.comp (MvPolynomial.map φ)) := by
    intro Ω _ _ Y hi
    rw [transfer φ _ Y (by intro r; simp) (by intro i; simp) p]
    simpa only [hp, Option.elim] using h Ω Y hi
  obtain ⟨y, hy, he⟩ := hq φ hφ T hT hgen
  refine ⟨y, hy, ?_⟩
  intro Ω _ _
  specialize he Ω (algebraMap K Ω)
  rw [transfer φ _ (algebraMap K Ω ∘ y) (by intro r; simp) (by intro i; simp) p] at he
  simpa only [hp, Option.elim] using he

end Langlands.Endoscopy.Weighted.GridSpecialization
