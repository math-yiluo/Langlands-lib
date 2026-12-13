import Langlands.Covering.KazhdanPatterson.KPStarSignScaleRoots

/-! # Transporting the factors in the star sign through a change of generator -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Polynomial UniqueFactorizationMonoid Classical

variable {F : Type} [Field F] {χ ψ P Q : F[X]}

/-- The projection of a polynomial algebra onto a factor algebra. -/
def kpFactorProjection (hP : P ∣ χ) : AdjoinRoot χ →ₐ[F] AdjoinRoot P :=
  AdjoinRoot.liftAlgHom χ (Algebra.ofId F (AdjoinRoot P)) (AdjoinRoot.root P) (by
    change aeval (AdjoinRoot.root P) χ = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hP)

@[simp] theorem kpFactorProjection_mk (hP : P ∣ χ) (p : F[X]) :
    kpFactorProjection hP (AdjoinRoot.mk χ p) = AdjoinRoot.mk P p :=
  AdjoinRoot.aeval_eq (f := P) p

@[simp] theorem kpFactorProjection_root (hP : P ∣ χ) :
    kpFactorProjection hP (AdjoinRoot.root χ) = AdjoinRoot.root P :=
  kpFactorProjection_mk hP X

/-- An equivalence on the whole algebras induces an equivalence on the specified
factors, compatible with the quotient maps. -/
def KPFactorCorresponds (e : AdjoinRoot ψ ≃ₐ[F] AdjoinRoot χ) (hP : P ∣ χ) (hQ : Q ∣ ψ) : Prop :=
  ∃ u : AdjoinRoot Q ≃ₐ[F] AdjoinRoot P,
    ∀ z, u (kpFactorProjection hQ z) = kpFactorProjection hP (e z)

theorem KPFactorCorresponds.symm {e : AdjoinRoot ψ ≃ₐ[F] AdjoinRoot χ} {hP : P ∣ χ} {hQ : Q ∣ ψ}
    (h : KPFactorCorresponds e hP hQ) : KPFactorCorresponds e.symm hQ hP := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u.symm, fun z => u.symm_apply_eq.mpr (by rw [hu, e.apply_symm_apply])⟩

theorem KPFactorCorresponds.unique {e : AdjoinRoot ψ ≃ₐ[F] AdjoinRoot χ} {hP : P ∣ χ} {hQ : Q ∣ ψ}
    {R : F[X]} {hR : R ∣ ψ} (h : KPFactorCorresponds e hP hQ) (h' : KPFactorCorresponds e hP hR)
    (hm : Q.Monic) (hm' : R.Monic) : Q = R := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  have he (p : F[X]) : Q ∣ p ↔ R ∣ p := by
    have h := (hu (AdjoinRoot.mk ψ p)).trans (hv (AdjoinRoot.mk ψ p)).symm
    rw [kpFactorProjection_mk, kpFactorProjection_mk] at h
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.mk_eq_zero, ← map_eq_zero_iff u u.injective,
      h, map_eq_zero_iff v v.injective]
  exact eq_of_monic_of_associated hm hm' (associated_of_dvd_dvd ((he R).mpr dvd_rfl)
    ((he Q).mp dvd_rfl))

theorem exists_kpFactorCorresponds (e : AdjoinRoot ψ ≃ₐ[F] AdjoinRoot χ) (hP : P ∣ χ)
    (hi : Irreducible P) : ∃ Q : F[X], ∃ hQ : Q ∣ ψ, Irreducible Q ∧ Q.Monic ∧
      KPFactorCorresponds e hP hQ := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  let g := (kpFactorProjection hP).comp e.toAlgHom
  let x := g (AdjoinRoot.root ψ)
  let Q := minpoly F x
  have hx : IsIntegral F x := IsIntegral.of_finite F x
  have hQ : Q ∣ ψ := minpoly.dvd F x (AdjoinRoot.aeval_algHom_eq_zero ψ g)
  have hiQ : Irreducible Q := minpoly.irreducible hx
  let : Fact (Irreducible Q) := ⟨hiQ⟩
  let u := AdjoinRoot.liftAlgHom Q (Algebra.ofId F (AdjoinRoot P)) x (minpoly.aeval F x)
  have hu (z : AdjoinRoot ψ) : u (kpFactorProjection hQ z) = g z := by
    suffices h : u.comp (kpFactorProjection hQ) = g from DFunLike.congr_fun h z
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, kpFactorProjection_root]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hs : Function.Surjective u := by
    intro y
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨kpFactorProjection hQ (e.symm (AdjoinRoot.mk χ p)), ?_⟩
    rw [hu]
    change kpFactorProjection hP (e (e.symm (AdjoinRoot.mk χ p))) = _
    rw [e.apply_symm_apply, kpFactorProjection_mk]
  exact ⟨Q, hQ, hiQ, minpoly.monic hx, AlgEquiv.ofBijective u ⟨u.injective, hs⟩, hu⟩

/-- Factorwise compatibility under a change of generator of a separable polynomial
algebra implies equality of the products of the factors. -/
def KPStarFactorTransportStatement : Prop :=
  ∀ {F : Type} [Field F] {χ ψ : F[X]}, χ.Monic → χ.Separable → ψ.Monic → ψ.Separable →
  ∀ (e : AdjoinRoot ψ ≃ₐ[F] AdjoinRoot χ) (a b : F[X] → ℤˣ),
    (∀ P ∈ normalizedFactors χ, ∀ Q ∈ normalizedFactors ψ,
      ∀ (hP : P ∣ χ) (hQ : Q ∣ ψ), KPFactorCorresponds e hP hQ → a P = b Q) →
    ((normalizedFactors χ).map a).prod = ((normalizedFactors ψ).map b).prod

private theorem factorChoice {χ ψ : F[X]} (hχ : χ.Monic) (hψ : ψ.Monic)
    (e : AdjoinRoot ψ ≃ₐ[F] AdjoinRoot χ) (P : F[X]) (h : P ∈ normalizedFactors χ) :
    ∃ Q ∈ normalizedFactors ψ, ∃ (hP : P ∣ χ) (hQ : Q ∣ ψ), KPFactorCorresponds e hP hQ := by
  classical
  obtain ⟨hi, -, hd⟩ := (Polynomial.mem_normalizedFactors_iff hχ.ne_zero).mp h
  obtain ⟨Q, hQ, hQi, hQm, hcorr⟩ := exists_kpFactorCorresponds e hd hi
  exact ⟨Q, (Polynomial.mem_normalizedFactors_iff hψ.ne_zero).mpr ⟨hQi, hQm, hQ⟩, hd, hQ, hcorr⟩

theorem kpStarFactorTransport : KPStarFactorTransportStatement := by
  classical
  intro F _ χ ψ hχ hs hψ ht e a b hab
  let s : Finset F[X] := ⟨normalizedFactors χ,
    (squarefree_iff_nodup_normalizedFactors hχ.ne_zero).mp hs.squarefree⟩
  let t : Finset F[X] := ⟨normalizedFactors ψ,
    (squarefree_iff_nodup_normalizedFactors hψ.ne_zero).mp ht.squarefree⟩
  have hm (P) (h : P ∈ s) := ((Polynomial.mem_normalizedFactors_iff hχ.ne_zero).mp h).2.1
  have hm' (Q) (h : Q ∈ t) := ((Polynomial.mem_normalizedFactors_iff hψ.ne_zero).mp h).2.1
  choose i hi hP hQ he using fun P (h : P ∈ s) => factorChoice hχ hψ e P h
  choose j hj hQ' hP' he' using fun Q (h : Q ∈ t) => factorChoice hψ hχ e.symm Q h
  change (∏ P ∈ s, a P) = ∏ Q ∈ t, b Q
  refine Finset.prod_bij' i j hi hj ?_ ?_ ?_
  · intro P h
    exact (he' _ (hi P h)).unique (he P h).symm (hm _ (hj _ _)) (hm P h)
  · intro Q h
    exact (he _ (hj Q h)).unique (he' Q h).symm (hm' _ (hi _ _)) (hm' Q h)
  · intro P h
    exact hab P h _ (hi P h) _ _ (he P h)

end Langlands.KazhdanPatterson
