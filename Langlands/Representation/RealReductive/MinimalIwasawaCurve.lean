import Langlands.Representation.RealReductive.ProductChartInverse
import Langlands.Representation.RealReductive.ParabolicIwasawa
import Langlands.Representation.RealReductive.ParabolicNilradicalContraction
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement

/-!
# The Iwasawa factorization of a one-parameter subgroup near the identity

For a minimal parabolic pair `P` of a linear real reductive group, with `𝔞 = P.splitPart` and
`𝔫 = P.nilradical`, this module proves `𝔤 = 𝔨 ⊕ 𝔞 ⊕ 𝔫` and factors `exp (t W)`, for `t` near `0`,
as `κ(t) exp (H(t)) η(t)` with `κ(t) ∈ K`, `H(t) ∈ 𝔞` and `η(t) ∈ N`, together with the
derivatives of the factors at `t = 0`:

* `exists_hasFDerivAt_localInverse`, `RealReductiveGroup.exists_hasFDerivAt_productChart_inverse`:
  the change of variables from exponential coordinates to coordinates of the second kind has
  derivative the identity at `0`;
* `ParabolicPair.exists_eq_add_add`, `ParabolicPair.eq_zero_of_add_add_eq_zero`: the sum
  `𝔨 + 𝔞 + 𝔫` is all of `𝔤` and is direct;
* `ParabolicPair.exists_basis_compact_split_nilradical`: a basis of `𝔤` adapted to this sum;
* `ParabolicPair.exists_iwasawaCurve`: the factorization of `exp (t W)` with its derivatives.

The factors are the products of the one-parameter subgroups along the three blocks of the adapted
basis, in the coordinates of the second kind of `t W`.
-/

noncomputable section
set_option autoImplicit false

open Set Filter Topology

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- **Local inverse with its derivative.** A map `Φ : E → E` of a real Banach space that is
analytic at `0`, fixes `0` and has derivative the identity at `0` has a right inverse `ψ` near
`0` that fixes `0`, is continuous at `0` and has derivative the identity at `0`. -/
theorem exists_hasFDerivAt_localInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ : E → E} (hΦ : AnalyticAt ℝ Φ 0) (h0 : Φ 0 = 0)
    (hd : HasFDerivAt Φ (ContinuousLinearMap.id ℝ E) 0) :
    ∃ ψ : E → E, HasFDerivAt ψ (ContinuousLinearMap.id ℝ E) 0 ∧ ContinuousAt ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ y in 𝓝 0, Φ (ψ y) = y := by
  have hs : HasStrictFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 := by
    have h := hΦ.hasStrictFDerivAt
    rw [hd.fderiv] at h
    exact h
  have hinv := hs.to_localInverse
  rw [h0] at hinv
  refine ⟨hs.localInverse Φ _ 0, ?_, hinv.hasFDerivAt.continuousAt, ?_, ?_⟩
  · exact hinv.hasFDerivAt
  · have h := hs.localInverse_apply_image
    rwa [h0] at h
  · have h := hs.eventually_right_inverse
    rwa [h0] at h

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- **Coordinates of the second kind with derivative.** For a basis `Y` of `𝔤` there is a map
`ψ : ℝ^N → ℝ^N` with `ψ 0 = 0` and derivative the identity at `0` such that
`exp (∑ᵢ zᵢ Yᵢ) = exp (ψ(z)₀ Y₀) ⋯ exp (ψ(z)_{N-1} Y_{N-1})` for all `z` near `0`. -/
theorem exists_hasFDerivAt_productChart_inverse {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) :
    ∃ ψ : (Fin N → ℝ) → (Fin N → ℝ),
      HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Fin N → ℝ)) 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, R.exp (∑ i, z i • Y i) = R.productChart Y (ψ z) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have h := R.isExpLieAlgebra
  let b : Module.Basis (Fin N) ℝ R.lieAlgebra.toSubmodule := Y
  obtain ⟨ψ, hψd, hψc, hψ0, hψ⟩ := exists_hasFDerivAt_localInverse
    (Langlands.LinearLieGroup.analyticAt_prodExpCoord_zero b)
    (Langlands.LinearLieGroup.prodExpCoord_zero b)
    ((Langlands.LinearLieGroup.hasFDerivAt_prodExpCoord_zero b).congr_fderiv (by ext; simp))
  refine ⟨ψ, hψd, hψ0, ?_⟩
  have hN : ∀ᶠ z in 𝓝 (0 : Fin N → ℝ),
      Langlands.LinearLieGroup.prodExpVal (fun i => (b i : 𝔸)) (ψ z) ∈ h.nhdOne := by
    have hc : ContinuousAt (fun z => Langlands.LinearLieGroup.prodExpVal
        (fun i => (b i : 𝔸)) (ψ z)) 0 :=
      (Langlands.LinearLieGroup.contDiff_prodExpVal _).continuous.continuousAt.comp
        hψc
    refine hc.preimage_mem_nhds (h.isOpen_nhdOne.mem_nhds ?_)
    simp only [hψ0, Langlands.LinearLieGroup.prodExpVal_zero]
    exact h.one_mem_nhdOne
  filter_upwards [hψ, hN] with z hz hzN
  set g := Langlands.LinearLieGroup.prodExpVal (fun i => (b i : 𝔸)) (ψ z) with hg
  have hgc : ((R.toUnits (R.productChart Y (ψ z)) : 𝔸ˣ) : 𝔸) = g :=
    R.coe_toUnits_productChart Y (ψ z)
  let x : R.toUnits.range := ⟨R.toUnits (R.productChart Y (ψ z)), ⟨_, rfl⟩⟩
  have hxN : ((x : 𝔸ˣ) : 𝔸) ∈ h.nhdOne := by
    show ((R.toUnits (R.productChart Y (ψ z)) : 𝔸ˣ) : 𝔸) ∈ h.nhdOne
    rw [hgc]; exact hzN
  have hmem : (Langlands.LinearLieGroup.expPartialHomeomorph 𝔸).symm g ∈
      R.lieAlgebra.toSubmodule := by
    have := h.symm_mem_lie hxN
    rwa [show ((x : 𝔸ˣ) : 𝔸) = g from hgc] at this
  have hlog : (Langlands.LinearLieGroup.expPartialHomeomorph 𝔸).symm g =
      ∑ i, z i • (Y i : 𝔸) := by
    have hz' : b.equivFun (Langlands.LinearLieGroup.subspaceProj R.lieAlgebra.toSubmodule
        ((Langlands.LinearLieGroup.expPartialHomeomorph 𝔸).symm g)) = z := hz
    have hp : Langlands.LinearLieGroup.subspaceProj R.lieAlgebra.toSubmodule
        ((Langlands.LinearLieGroup.expPartialHomeomorph 𝔸).symm g) = b.equivFun.symm z := by
      rw [← hz', LinearEquiv.symm_apply_apply]
    have := congrArg Subtype.val hp
    rw [Langlands.LinearLieGroup.subspaceProj_of_mem hmem] at this
    rw [this, Module.Basis.equivFun_symm_apply]
    simp [b]
  apply R.toUnits_injective
  apply Units.ext
  rw [hgc, R.coe_toUnits_exp, ← h.exp_symm hzN, hlog]
  simp

/-- A product of one-parameter subgroups along `Fin (m + n)` is the product of the first `m`
factors and the last `n` factors. -/
theorem productChart_add {m n : ℕ} (Y : Fin (m + n) → R.lieAlgebra) (s : Fin (m + n) → ℝ) :
    R.productChart Y s =
      R.productChart (fun i => Y (Fin.castAdd n i)) (fun i => s (Fin.castAdd n i)) *
        R.productChart (fun j => Y (Fin.natAdd m j)) (fun j => s (Fin.natAdd m j)) := by
  simp only [productChart, chartFactors]
  rw [List.ofFn_add, List.prod_append]
  rfl

/-- A product of one-parameter subgroups lies in every subgroup containing its factors. -/
theorem productChart_mem {n : ℕ} (S : Subgroup G) (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ)
    (h : ∀ i, R.exp (s i • Y i) ∈ S) : R.productChart Y s ∈ S := by
  refine S.list_prod_mem fun g hg => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  exact h i

/-- A product of one-parameter subgroups along pairwise commuting directions is the exponential
of the sum. -/
theorem productChart_eq_exp_sum {n : ℕ} (Y : Fin n → R.lieAlgebra)
    (hY : ∀ i j, Commute (Y i : 𝔸) (Y j : 𝔸)) (s : Fin n → ℝ) :
    R.productChart Y s = R.exp (∑ i, s i • Y i) := by
  induction n with
  | zero => simp [productChart, chartFactors]
  | succ n ih =>
    have h := ih (fun i => Y i.succ) (fun i j => hY i.succ j.succ) (fun i => s i.succ)
    simp only [productChart, chartFactors] at h ⊢
    rw [List.ofFn_succ, List.prod_cons, h, Fin.sum_univ_succ, R.exp_add_of_commute]
    push_cast
    refine Commute.sum_right _ _ _ fun j _ => ?_
    exact ((hY 0 j.succ).smul_left (s 0)).smul_right (s j.succ)

end RealReductiveGroup

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-! ## `𝔤 = 𝔨 ⊕ 𝔞 ⊕ 𝔫` for a minimal pair -/

/-- For a minimal pair, the `†`-fixed part of `𝔩 = Z_𝔤(𝔞)` is `𝔞`. -/
theorem leviPLie_le_splitPart (hP : P.IsMinimal) : P.leviPLie ≤ P.splitPart :=
  fun X hX => hP X hX.1.1 hX.2 fun H hH => (hX.1.2 H hH).symm.eq

/-- `𝔞` lies in the `†`-fixed part of `𝔩 = Z_𝔤(𝔞)`. -/
theorem splitPart_le_leviPLie : P.splitPart ≤ P.leviPLie :=
  fun X hX => ⟨P.splitPart_le_leviLie hX, P.dagger_eq X hX⟩

/-- `𝔞 ∩ 𝔫 = 0`: an element of `𝔞` commutes with `q = exp H₀`, so its conjugates by `q⁻ᵐ` are
constant, and they tend to `0` only if it vanishes. -/
theorem disjoint_splitPart_nilradical : Disjoint P.splitPart P.nilradical := by
  have := IsModuleTopology.toContinuousAdd ℝ 𝔸
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  rw [Submodule.disjoint_def]
  intro X hA hN
  rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace] at hN
  have h := mem_contractionSpace.mp hN.2
  have hc : Commute (P.regularUnit : 𝔸) X :=
    P.commute_regularUnit_of_mem_leviLie (P.splitPart_le_leviLie hA)
  have he : ∀ m : ℕ, unitConjugation (P.regularUnit ^ m)⁻¹ X = X := fun m => by
    have hm : Commute (((P.regularUnit ^ m)⁻¹ : 𝔸ˣ) : 𝔸) X := by
      have := (hc.pow_left m).units_inv_left (u := P.regularUnit ^ m)
      simpa using this
    rw [unitConjugation_apply, hm.eq, mul_assoc, inv_inv, Units.inv_mul, mul_one]
  simp only [he] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

variable {P}

/-- `𝔨 ∩ (𝔞 + 𝔫) = 0` and `𝔞 ∩ 𝔫 = 0`: a vanishing sum `Z + A + N` with `Z ∈ 𝔨`, `A ∈ 𝔞`,
`N ∈ 𝔫` has vanishing terms. -/
theorem eq_zero_of_add_add_eq_zero {Z A N : 𝔸} (hZ : Z ∈ R.compactLieAlgebra)
    (hA : A ∈ P.splitPart) (hN : N ∈ P.nilradical) (h : Z + A + N = 0) :
    Z = 0 ∧ A = 0 ∧ N = 0 := by
  have hAN : A + N ∈ P.compactComplement := by
    have hN' : N ∈ P.contractLie := by
      rw [contractLie, ← P.nilradical_eq_lieAlgebra_inf_contractionSpace]
      exact hN
    rw [add_comm]
    exact Submodule.add_mem_sup hN' (P.splitPart_le_leviPLie hA)
  have hAN' : A + N ∈ R.compactLieAlgebra := by
    have : A + N = -Z := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, ← add_assoc, h]
    rw [this]
    exact R.compactLieAlgebra.neg_mem hZ
  have h0 : A + N = 0 := Submodule.disjoint_def.mp P.disjoint_compactComplement _ hAN hAN'
  have hZ0 : Z = 0 := by rw [add_assoc, h0, add_zero] at h; exact h
  have hA0 : A = 0 := by
    have hAn : A = -N := eq_neg_of_add_eq_zero_left h0
    refine Submodule.disjoint_def.mp P.disjoint_splitPart_nilradical _ hA ?_
    rw [hAn]
    exact P.nilradical.neg_mem hN
  refine ⟨hZ0, hA0, ?_⟩
  rw [hA0, zero_add] at h0
  exact h0

/-- `𝔤 = 𝔨 + 𝔞 + 𝔫` for a minimal pair. -/
theorem exists_eq_add_add (hP : P.IsMinimal) (W : R.lieAlgebra) :
    ∃ Z ∈ R.compactLieAlgebra, ∃ A ∈ P.splitPart, ∃ N ∈ P.nilradical, (W : 𝔸) = Z + A + N := by
  obtain ⟨v, hv, z, hz, hvz⟩ := Submodule.mem_sup.mp (P.coe_mem_compactComplement_sup W)
  obtain ⟨n, hn, a, ha, hna⟩ := Submodule.mem_sup.mp hv
  refine ⟨z, hz, a, P.leviPLie_le_splitPart hP ha, n, ?_, ?_⟩
  · rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
    exact hn
  · rw [← hvz, ← hna]
    abel

/-- **A basis of `𝔤` adapted to `𝔤 = 𝔨 ⊕ 𝔞 ⊕ 𝔫`** for a minimal pair: its first `p` vectors lie
in `𝔨`, the next `q` in `𝔞` and the last `r` in `𝔫`. -/
theorem exists_basis_compact_split_nilradical (hP : P.IsMinimal) :
    ∃ (p q r : ℕ) (Y : Module.Basis (Fin (p + (q + r))) ℝ R.lieAlgebra),
      (∀ i, (Y (Fin.castAdd (q + r) i) : 𝔸) ∈ R.compactLieAlgebra) ∧
      (∀ j, (Y (Fin.natAdd p (Fin.castAdd r j)) : 𝔸) ∈ P.splitPart) ∧
      (∀ l, (Y (Fin.natAdd p (Fin.natAdd q l)) : 𝔸) ∈ P.nilradical) := by
  let k' := R.compactLieAlgebra
  let a' := P.splitPart
  let n' := P.nilradical
  have hn𝔤 : n' ≤ R.lieAlgebra.toSubmodule := by
    intro N (hN : N ∈ P.nilradical)
    rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace] at hN
    exact hN.1
  let Φ₀ : k' × (a' × n') →ₗ[ℝ] 𝔸 := k'.subtype.coprod (a'.subtype.coprod n'.subtype)
  have hΦ₀ : ∀ x, Φ₀ x ∈ R.lieAlgebra.toSubmodule := fun x =>
    R.lieAlgebra.toSubmodule.add_mem (R.compactLieAlgebra_le_lieAlgebra x.1.2)
      (R.lieAlgebra.toSubmodule.add_mem (P.splitPart_le x.2.1.2) (hn𝔤 x.2.2.2))
  let Φ : k' × (a' × n') →ₗ[ℝ] R.lieAlgebra.toSubmodule := Φ₀.codRestrict _ hΦ₀
  have hΦ : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).mpr fun x hx => ?_, fun W => ?_⟩
    · obtain ⟨⟨z, hz⟩, ⟨a, ha⟩, ⟨n, hn⟩⟩ := x
      have h0 : z + a + n = 0 := by
        have := congrArg Subtype.val hx
        simpa [Φ, Φ₀, add_assoc] using this
      obtain ⟨hz0, ha0, hn0⟩ := eq_zero_of_add_add_eq_zero hz ha hn h0
      subst hz0 ha0 hn0
      rfl
    · obtain ⟨w, hw⟩ := W
      obtain ⟨Z, hZ, A, hA, N, hN, hW⟩ := P.exists_eq_add_add hP ⟨w, hw⟩
      refine ⟨(⟨Z, hZ⟩, ⟨A, hA⟩, ⟨N, hN⟩), ?_⟩
      apply Subtype.ext
      change Z + (A + N) = w
      rw [← add_assoc]
      exact hW.symm
  let bk := Module.finBasis ℝ k'
  let ba := Module.finBasis ℝ a'
  let bn := Module.finBasis ℝ n'
  let e : (Fin (Module.finrank ℝ k') ⊕ (Fin (Module.finrank ℝ a') ⊕ Fin (Module.finrank ℝ n'))) ≃
      Fin (Module.finrank ℝ k' + (Module.finrank ℝ a' + Module.finrank ℝ n')) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let b : Module.Basis _ ℝ R.lieAlgebra.toSubmodule :=
    ((bk.prod (ba.prod bn)).map (LinearEquiv.ofBijective Φ hΦ)).reindex e
  have hb : ∀ x, (b (e x) : 𝔸) = Φ₀ ((bk.prod (ba.prod bn)) x) := fun x => by
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
      LinearEquiv.ofBijective_apply]
    rfl
  refine ⟨_, _, _, b, fun i => ?_, fun j => ?_, fun l => ?_⟩
  · have h := hb (Sum.inl i)
    have he : e (Sum.inl i) = Fin.castAdd _ i := by simp [e]
    rw [he] at h
    change (b (Fin.castAdd _ i) : 𝔸) ∈ R.compactLieAlgebra
    rw [h]
    simp [Φ₀, Module.Basis.prod_apply]
  · have h := hb (Sum.inr (Sum.inl j))
    have he : e (Sum.inr (Sum.inl j)) = Fin.natAdd _ (Fin.castAdd _ j) := by simp [e]
    rw [he] at h
    change (b (Fin.natAdd _ (Fin.castAdd _ j)) : 𝔸) ∈ P.splitPart
    rw [h]
    simp [Φ₀, Module.Basis.prod_apply]
  · have h := hb (Sum.inr (Sum.inr l))
    have he : e (Sum.inr (Sum.inr l)) = Fin.natAdd _ (Fin.natAdd _ l) := by simp [e]
    rw [he] at h
    change (b (Fin.natAdd _ (Fin.natAdd _ l)) : 𝔸) ∈ P.nilradical
    rw [h]
    simp [Φ₀, Module.Basis.prod_apply]

/-- **The Iwasawa curve of a minimal pair.** For `W ∈ 𝔤` write `W = Z + H + N` with `Z ∈ 𝔨`,
`H ∈ 𝔞`, `N ∈ 𝔫`. Near `t = 0`, `exp (t W) = κ(t) exp (H(t)) η(t)` with `κ(t) ∈ K`,
`H(t) ∈ 𝔞`, `η(t) ∈ N`, where `t ↦ κ(t)⁻¹` is a tangent curve of `K` with tangent vector
`1 ⊗ (-Z)`, and `H(0) = 0` with derivative `H` at `0` (tested on the real linear maps
`𝔞 → ℂ`). The factors come from coordinates of the second kind along a basis adapted to
`𝔤 = 𝔨 ⊕ 𝔞 ⊕ 𝔫`. -/
theorem exists_iwasawaCurve (hP : P.IsMinimal) (W : R.lieAlgebra) :
    ∃ (Z : R.lieAlgebra) (H : P.splitPart) (N : R.lieAlgebra),
      Z ∈ R.realKAlgebra ∧ (N : 𝔸) ∈ P.nilradical ∧ (W : 𝔸) = Z + H + N ∧
      ∃ (κ : ℝ → R.maximalCompact) (Ht : ℝ → P.splitPart) (η : ℝ → G),
        R.IsPairTangent (fun t => (κ t)⁻¹) ((1 : ℂ) ⊗ₜ[ℝ] (-Z)) ∧ Ht 0 = 0 ∧
        (∀ l : P.splitPart →ₗ[ℝ] ℂ, HasDerivAt (fun t => l (Ht t)) (l H) 0) ∧
        (∀ t, η t ∈ P.nilradicalSubgroup) ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), R.exp (t • W) =
          (κ t : G) * R.exp ⟨(Ht t : 𝔸), P.splitPart_le (Ht t).2⟩ * η t := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  obtain ⟨p, q, r, Y, hYk, hYa, hYn⟩ := P.exists_basis_compact_split_nilradical hP
  obtain ⟨ψ, hψd, hψ0, hψ⟩ := R.exists_hasFDerivAt_productChart_inverse Y
  set c : Fin (p + (q + r)) → ℝ := Y.equivFun W with hc
  set z : ℝ → Fin (p + (q + r)) → ℝ := fun t => ψ (t • c) with hz_def
  have hz : HasDerivAt z c 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • c) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
    have h2 : HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Fin (p + (q + r)) → ℝ))
        ((0 : ℝ) • c) := by
      rw [zero_smul]
      exact hψd
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hz0 : z 0 = 0 := by simp [z, hψ0]
  let Yk : Fin p → R.lieAlgebra := fun i => Y (Fin.castAdd (q + r) i)
  let Ya : Fin q → R.lieAlgebra := fun j => Y (Fin.natAdd p (Fin.castAdd r j))
  let Yn : Fin r → R.lieAlgebra := fun l => Y (Fin.natAdd p (Fin.natAdd q l))
  let Ya' : Fin q → P.splitPart := fun j => ⟨Ya j, hYa j⟩
  have hYk' : ∀ i, Yk i ∈ R.realKAlgebra := fun i =>
    R.mem_realKAlgebra.mpr (R.dagger_eq_neg_of_mem_compactLieAlgebra (hYk i))
  let zk : ℝ → Fin p → ℝ := fun t i => z t (Fin.castAdd (q + r) i)
  let za : ℝ → Fin q → ℝ := fun t j => z t (Fin.natAdd p (Fin.castAdd r j))
  let zn : ℝ → Fin r → ℝ := fun t l => z t (Fin.natAdd p (Fin.natAdd q l))
  let ck : Fin p → ℝ := fun i => c (Fin.castAdd (q + r) i)
  let ca : Fin q → ℝ := fun j => c (Fin.natAdd p (Fin.castAdd r j))
  let cn : Fin r → ℝ := fun l => c (Fin.natAdd p (Fin.natAdd q l))
  have hzk : HasDerivAt zk ck 0 := hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 hz _
  have hza : ∀ j, HasDerivAt (fun t => za t j) (ca j) 0 := fun j => hasDerivAt_pi.1 hz _
  have hzk0 : zk 0 = 0 := funext fun i => by simp [zk, hz0]
  let Z : R.lieAlgebra := ∑ i, ck i • Yk i
  let H : P.splitPart := ∑ j, ca j • Ya' j
  let N : R.lieAlgebra := ∑ l, cn l • Yn l
  have hZ : Z ∈ R.realKAlgebra := sum_mem fun i _ => SMulMemClass.smul_mem _ (hYk' i)
  have hN : (N : 𝔸) ∈ P.nilradical := by
    simp only [N]
    push_cast
    exact sum_mem fun l _ => P.nilradical.smul_mem _ (hYn l)
  have hW : (W : 𝔸) = Z + H + N := by
    have h : ((∑ i, Y.equivFun W i • Y i : R.lieAlgebra) : 𝔸) = W :=
      congrArg Subtype.val (Y.sum_equivFun W)
    rw [← h]
    push_cast
    rw [Fin.sum_univ_add, Fin.sum_univ_add, ← add_assoc]
    show _ = ((∑ i, ck i • Yk i : R.lieAlgebra) : 𝔸) + ((∑ j, ca j • Ya' j : P.splitPart) : 𝔸) +
      ((∑ l, cn l • Yn l : R.lieAlgebra) : 𝔸)
    push_cast
    rfl
  let κ : ℝ → R.maximalCompact := fun t => ⟨R.productChart Yk (zk t),
    R.productChart_mem R.maximalCompact Yk (zk t) fun i =>
      R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem (zk t i) (hYk' i))⟩
  let Ht : ℝ → P.splitPart := fun t => ∑ j, za t j • Ya' j
  let η : ℝ → G := fun t => R.productChart Yn (zn t)
  refine ⟨Z, H, N, hZ, hN, hW, κ, Ht, η, ⟨?_, -Z, rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show (κ 0)⁻¹ = 1
    have hk0 : κ 0 = 1 := Subtype.ext (by
      change R.productChart Yk (zk 0) = 1
      rw [hzk0, R.productChart_zero])
    rw [hk0, inv_one]
  · have hval : ∀ t, ((R.toUnits (((κ t)⁻¹ : R.maximalCompact) : G) : 𝔸ˣ) : 𝔸) =
        Ring.inverse (Langlands.LinearLieGroup.prodExpVal (fun i => (Yk i : 𝔸)) (zk t)) :=
      fun t => by
        rw [InvMemClass.coe_inv, map_inv, ← Ring.inverse_unit]
        exact congrArg Ring.inverse (R.coe_toUnits_productChart Yk (zk t))
    have hP0 : HasDerivAt
        (fun t => Langlands.LinearLieGroup.prodExpVal (fun i => (Yk i : 𝔸)) (zk t))
        (Z : 𝔸) 0 := by
      have h := Langlands.LinearLieGroup.hasFDerivAt_prodExpVal_zero (fun i => (Yk i : 𝔸))
      rw [← hzk0] at h
      have h' := h.comp_hasDerivAt (0 : ℝ) hzk
      refine h'.congr_deriv ?_
      rw [sum_apply]
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
      show _ = ((∑ i, ck i • Yk i : R.lieAlgebra) : 𝔸)
      push_cast
      rfl
    have hone : Langlands.LinearLieGroup.prodExpVal (fun i => (Yk i : 𝔸)) (zk 0) =
        ((1 : 𝔸ˣ) : 𝔸) := by
      rw [hzk0, Langlands.LinearLieGroup.prodExpVal_zero, Units.val_one]
    have hR : HasFDerivAt Ring.inverse (-(ContinuousLinearMap.mulLeftRight ℝ 𝔸 1 1))
        (Langlands.LinearLieGroup.prodExpVal (fun i => (Yk i : 𝔸)) (zk 0)) := by
      rw [hone]
      simpa using hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : 𝔸ˣ)
    have hinv := hR.comp_hasDerivAt (0 : ℝ) hP0
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, one_mul,
      mul_one] at hinv
    rw [show (fun t => ((R.toUnits (((κ t)⁻¹ : R.maximalCompact) : G) : 𝔸ˣ) : 𝔸)) =
      Ring.inverse ∘ fun t => Langlands.LinearLieGroup.prodExpVal (fun i => (Yk i : 𝔸)) (zk t)
      from funext hval]
    push_cast
    exact hinv
  · show ∑ j, za 0 j • Ya' j = 0
    simp [za, hz0]
  · intro l
    have h1 : (fun t => l (Ht t)) = fun t => ∑ j, za t j • l (Ya' j) :=
      funext fun t => by simp [Ht, map_sum, map_smul]
    have h2 : l H = ∑ j, ca j • l (Ya' j) := by simp [H, map_sum, map_smul]
    rw [h1, h2]
    exact HasDerivAt.fun_sum fun j _ => (hza j).smul_const (l (Ya' j))
  · intro t
    refine R.productChart_mem P.nilradicalSubgroup Yn (zn t) fun l => ?_
    refine P.exp_mem_nilradicalSubgroup ?_
    push_cast
    exact P.nilradical.smul_mem _ (hYn l)
  · have hc0 : Tendsto (fun t : ℝ => t • c) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const : Continuous fun t : ℝ => t • c).tendsto' 0 0
        (zero_smul ℝ c)
    filter_upwards [hc0.eventually hψ] with t ht
    have hsum : ∑ i, (t • c) i • Y i = t • W := by
      conv_rhs => rw [← Y.sum_equivFun W]
      rw [Finset.smul_sum]
      simp [c, smul_smul]
    have hcomm : ∀ i j, Commute (Ya i : 𝔸) (Ya j : 𝔸) := fun i j =>
      P.commute _ (hYa i) _ (hYa j)
    rw [← hsum, ht, R.productChart_add, R.productChart_add,
      R.productChart_eq_exp_sum _ hcomm, ← mul_assoc]
    congr 2
    congr 1
    apply Subtype.ext
    simp only [Ht, Ya']
    push_cast
    rfl

end ParabolicPair

end Langlands.RealReductive
