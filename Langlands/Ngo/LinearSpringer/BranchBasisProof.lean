import Langlands.Ngo.LinearSpringer.BranchBasisStatement
import Langlands.Ngo.LinearSpringer.SpectralNormalizationProof
import Langlands.Ngo.LinearSpringer.UnitDevissageProof

/-! # Normalized valuations and the basis of the branch quotient -/

universe u

namespace Langlands.Ngo.LinearSpringer

attribute [local instance 2000] AddCommGroup.toAddCommMonoid

namespace BranchBasis

open IsLocalRing

variable {R T : Type u} [CommRing R] [CommRing T]

/-- Two generators of the same ideal differ by a unit if they are invertible
in the ambient algebra. The ring of integers can have zero divisors. -/
private lemma sameClass (g : R →+* T) (hg : Function.Injective g)
    {x z : Tˣ} {a b : R} (hx : g a = x.val) (hz : g b = z.val)
    (h : Ideal.span {a} = Ideal.span {b}) :
    (QuotientGroup.mk x : Tˣ ⧸ (Units.map g.toMonoidHom).range) = QuotientGroup.mk z := by
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp
    (show b ∈ Ideal.span {a} by rw [h]; exact Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp
    (show a ∈ Ideal.span {b} by rw [← h]; exact Ideal.subset_span (Set.mem_singleton _))
  have hst : s * t = 1 := by
    apply hg
    apply x.isUnit.mul_right_cancel
    rw [← hx, ← map_mul, ← map_mul, mul_comm (s * t) a, ← mul_assoc, ← hs, ← ht, one_mul]
  let u : Rˣ := ⟨s, t, hst, (mul_comm _ _).trans hst⟩
  apply QuotientGroup.eq.mpr
  refine ⟨u, Units.ext ?_⟩
  change g s = ↑x⁻¹ * z.val
  rw [← hz, hs, map_mul, hx, ← mul_assoc, Units.inv_mul, one_mul]

variable {ι : Type u} [Fintype ι] {D : ι → Type u} [∀ i, CommRing (D i)]
  [∀ i, IsDomain (D i)] [∀ i, IsDiscreteValuationRing (D i)]

private lemma closedPoint (e : R ≃+* ∀ j, D j)
    (c : ι ≃ ConnectedComponents (PrimeSpectrum R))
    (hc : ∀ j (p : PrimeSpectrum (D j)),
      ConnectedComponents.mk (PrimeSpectrum.comap ((Pi.evalRingHom D j).comp e.toRingHom) p) = c j)
    (i : ι) :
    ∃ m : PrimeSpectrum R, m.asIdeal.IsMaximal ∧ ConnectedComponents.mk m = c i ∧
      (∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal → ConnectedComponents.mk p = c i → p = m) ∧
      m.asIdeal = Ideal.comap ((Pi.evalRingHom D i).comp e.toRingHom) (maximalIdeal (D i)) := by
  classical
  let ev (j : ι) := (Pi.evalRingHom D j).comp e.toRingHom
  have hsur : Function.Surjective (ev i) := by
    intro x
    refine ⟨e.symm (Pi.single i x), ?_⟩
    change e (e.symm _) i = x
    rw [e.apply_symm_apply, Pi.single_eq_same]
  let q : PrimeSpectrum (D i) := ⟨maximalIdeal (D i), inferInstance⟩
  let m := PrimeSpectrum.comap (ev i) q
  have hm : m.asIdeal.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective (ev i) hsur (K := maximalIdeal (D i))
  refine ⟨m, hm, hc i q, ?_, rfl⟩
  intro p hp hcp
  let homeo := (PrimeSpectrum.sigmaToPiHomeo D).trans (PrimeSpectrum.homeomorphOfRingEquiv e).symm
  obtain ⟨⟨j, r⟩, rfl⟩ := homeo.surjective p
  have hji : j = i := c.injective ((hc j r).symm.trans hcp)
  subst j
  apply PrimeSpectrum.ext
  apply hp.eq_of_le hm.ne_top
  intro a ha
  exact IsLocalRing.le_maximalIdeal r.isPrime.ne_top (show ev i a ∈ r.asIdeal from ha)

omit [Fintype ι] in
private lemma span_eq (e : R ≃+* ∀ j, D j) (i : ι) (a : R)
    (hi : Irreducible (e a i)) (hu : ∀ j, j ≠ i → IsUnit (e a j)) :
    Ideal.span {a} = Ideal.comap ((Pi.evalRingHom D i).comp e.toRingHom)
      (maximalIdeal (D i)) := by
  ext b
  rw [Ideal.mem_span_singleton, hi.maximalIdeal_eq]
  change a ∣ b ↔ e b i ∈ Ideal.span {e a i}
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨e t i, by rw [map_mul, Pi.mul_apply]⟩
  · intro h
    have hd : ∀ j, e a j ∣ e b j := by
      intro j
      by_cases hj : j = i
      · subst j; exact h
      · exact (hu j hj).dvd
    choose t ht using hd
    refine ⟨e.symm t, e.injective ?_⟩
    rw [map_mul, e.apply_symm_apply]
    exact funext ht

variable {L : ι → Type u} [∀ i, Field (L i)] [∀ i, Algebra (D i) (L i)]

omit [Fintype ι] in
private lemma generator (g : R →+* T) (e : R ≃+* ∀ j, D j) (f : T ≃+* ∀ j, L j)
    (he : ∀ a j, f (g a) j = algebraMap (D j) (L j) (e a j))
    (x : Tˣ) (i : ι) (n : ι → ℤ)
    (hx : ∀ j, ∃ π : D j, Irreducible π ∧ ∃ u : (D j)ˣ,
      f x.val j = u • (algebraMap (D j) (L j) π) ^ n j)
    (hi : n i = 1) (h0 : ∀ j, j ≠ i → n j = 0) :
    ∃ a : R, g a = x.val ∧ Ideal.span {a} =
      Ideal.comap ((Pi.evalRingHom D i).comp e.toRingHom) (maximalIdeal (D i)) := by
  have hcoord : ∀ j, ∃ y : D j, algebraMap (D j) (L j) y = f x.val j ∧
      (j = i → Irreducible y) ∧ (j ≠ i → IsUnit y) := by
    intro j
    obtain ⟨π, hπ, u, h⟩ := hx j
    by_cases hj : j = i
    · subst j
      refine ⟨u * π, ?_, fun _ => (irreducible_units_mul u).mpr hπ, fun hne => (hne rfl).elim⟩
      rw [h, hi, zpow_one, map_mul, Units.smul_def, Algebra.smul_def]
    · refine ⟨u, ?_, fun hji => (hj hji).elim, fun _ => u.isUnit⟩
      rw [h, h0 j hj, zpow_zero, Units.smul_def, Algebra.smul_def, mul_one]
  choose y hy hπ hu using hcoord
  refine ⟨e.symm y, f.injective ?_, span_eq e i _ ?_ ?_⟩
  · funext j
    rw [he, e.apply_symm_apply, hy]
  · rw [e.apply_symm_apply]
    exact hπ i rfl
  · rw [e.apply_symm_apply]
    exact hu

private lemma quotientBasis {G C : Type u} [CommGroup G] [Finite C] (N : Subgroup G)
    (v : G →* Multiplicative (C → ℤ)) (hs : Function.Surjective v) (hk : v.ker = N) :
    ∃ (q : G ⧸ N ≃* Multiplicative (C → ℤ)) (b : Module.Basis C ℤ (Additive (G ⧸ N))),
      (∀ x : G, q (QuotientGroup.mk x) = v x) ∧
      (∀ x : G ⧸ N, ∀ c : C, b.repr (Additive.ofMul x) c = (q x).toAdd c) := by
  let q := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective v hs)
  let e : Additive (G ⧸ N) ≃ₗ[ℤ] C → ℤ := (MulEquiv.toAdditive q).toIntLinearEquiv
  refine ⟨q, Module.Basis.ofEquivFun e, ?_, Module.Basis.ofEquivFun_repr_apply e⟩
  intro x
  dsimp only [q, MulEquiv.trans_apply]
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

private lemma basis_iff (g : R →+* T) (hg : Function.Injective g)
    (e : R ≃+* ∀ j, D j) (f : T ≃+* ∀ j, L j)
    (he : ∀ a j, f (g a) j = algebraMap (D j) (L j) (e a j))
    (c : ι ≃ ConnectedComponents (PrimeSpectrum R))
    (hc : ∀ j (p : PrimeSpectrum (D j)),
      ConnectedComponents.mk (PrimeSpectrum.comap ((Pi.evalRingHom D j).comp e.toRingHom) p) = c j)
    (v : Tˣ →* Multiplicative (ConnectedComponents (PrimeSpectrum R) → ℤ))
    (hv : ∀ j, ∃ π : D j, Irreducible π ∧ ∀ x : Tˣ, ∃ u : (D j)ˣ,
      f x.val j = u • (algebraMap (D j) (L j) π) ^ ((v x).toAdd (c j)))
    (b : Module.Basis (ConnectedComponents (PrimeSpectrum R)) ℤ
      (Additive (Tˣ ⧸ (Units.map g.toMonoidHom).range)))
    (hb : ∀ x : Tˣ, ∀ d, b.repr (Additive.ofMul (QuotientGroup.mk x)) d = (v x).toAdd d)
    (d : ConnectedComponents (PrimeSpectrum R)) :
    ∃ m : PrimeSpectrum R, m.asIdeal.IsMaximal ∧ ConnectedComponents.mk m = d ∧
      (∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal → ConnectedComponents.mk p = d → p = m) ∧
      ∀ x : Tˣ, (QuotientGroup.mk x : Tˣ ⧸ (Units.map g.toMonoidHom).range) = (b d).toMul ↔
        ∃ a : R, g a = x.val ∧ Ideal.span {a} = m.asIdeal := by
  classical
  obtain ⟨i, rfl⟩ := c.surjective d
  obtain ⟨m, hm, hmc, huniq, hm'⟩ := closedPoint e c hc i
  refine ⟨m, hm, hmc, huniq, ?_⟩
  have hgen : ∀ x : Tˣ,
      (QuotientGroup.mk x : Tˣ ⧸ (Units.map g.toMonoidHom).range) = (b (c i)).toMul →
        ∃ a : R, g a = x.val ∧ Ideal.span {a} = m.asIdeal := by
    intro x hx
    have hn (j : ι) : (v x).toAdd (c j) = Finsupp.single (c i) (1 : ℤ) (c j) := by
      rw [← hb, hx]
      exact DFunLike.congr_fun (b.repr_self (c i)) (c j)
    rw [hm']
    apply generator g e f he x i (fun j => (v x).toAdd (c j))
    · intro j
      obtain ⟨π, hp, hu⟩ := hv j
      exact ⟨π, hp, hu x⟩
    · exact (hn i).trans Finsupp.single_eq_same
    · intro j hj
      exact (hn j).trans (Finsupp.single_eq_of_ne (c.injective.ne hj))
  intro x
  refine ⟨hgen x, ?_⟩
  rintro ⟨a, ha, ha'⟩
  obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective (Units.map g.toMonoidHom).range (b (c i)).toMul
  obtain ⟨a', hz', ha''⟩ := hgen z hz
  exact (sameClass g hg ha hz' (ha'.trans ha''.symm)).trans hz

end BranchBasis

open BranchBasis

/-- The point-group exact sequence and its basis indexed by branches, as in Ngô §3.6.2. -/
theorem branchBasis : BranchBasisStatement.{u} := by
  intro k _ P hP hd hsep
  obtain ⟨_, _, _, hfin, _, ι, hι, L, hL, aL, aO, ht, f, h⟩ :=
    spectralNormalization P hP hd hsep
  let D := fun i => ↥(integralClosure (PowerSeries k) (L i))
  obtain ⟨hD, _, e, c, v, he, hc, hv, hs, hk⟩ := h
  let _ : ∀ i, IsDiscreteValuationRing (D i) := fun i => (hD i).2.2.1
  obtain ⟨hle, hdesc⟩ := unitDevissage.{u,u} k P hP
  obtain ⟨w, hw, hsur, hker⟩ := hdesc _ v hs hk
  obtain ⟨q, b, hq, hb⟩ := quotientBasis (normalizationUnits P) v hs hk
  refine ⟨hle, q, w, b, fun x => (hw x).trans (hq x).symm, hsur, hker, hb, ?_⟩
  apply basis_iff (D := D) (L := L) (normalization P).val.toRingHom
    Subtype.val_injective e.toRingEquiv f.toRingEquiv he c hc v hv b
  intro x d
  exact (hb (QuotientGroup.mk x) d).trans (congrArg (fun t => t.toAdd d) (hq x))

end Langlands.Ngo.LinearSpringer
