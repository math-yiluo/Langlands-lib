import Langlands.BaseChange.Unitary.PrincipalSeriesBruhatCut
import Langlands.BaseChange.Unitary.PrincipalSeriesCyclicStages
import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalVector

/-! # The canonical cyclic grading from Bruhat representatives -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction

open Langlands.Group.RelativeWeyl
open scoped NNReal Pointwise

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  (σ : CyclicBorelAction B)

/-- The Borel subgroup is preserved since both factors are. -/
theorem preserves_borel (g : G) : σ.automorphism g ∈ B.borel.P ↔ g ∈ B.borel.P := by
  change σ.automorphism g ∈ (B.borel.P : Set G) ↔ g ∈ (B.borel.P : Set G)
  rw [B.borel.product_eq]
  constructor
  · rintro ⟨m, hm, u, hu, he⟩
    refine ⟨σ.automorphism.symm m, (σ.preserves_torus _).mp (by simpa using hm),
      σ.automorphism.symm u, (σ.preserves_radical _).mp (by simpa using hu), ?_⟩
    dsimp only at he ⊢
    rw [← map_mul, he, MulEquiv.symm_apply_apply]
  · rintro ⟨m, hm, u, hu, rfl⟩
    exact ⟨_, (σ.preserves_torus m).mpr hm, _, (σ.preserves_radical u).mpr hu,
      (map_mul _ _ _).symm⟩

variable [NonarchimedeanGroup G] [LocallyCompactSpace G]

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
/-- Intersect all translates in a period to get an invariant open subgroup. -/
theorem exists_invariant_subgroup (hc : Continuous σ.automorphism) (L : OpenSubgroup G) :
    ∃ K : OpenSubgroup G, K ≤ L ∧ ∀ g, σ.automorphism g ∈ K ↔ g ∈ K := by
  let H := fun i : Fin σ.degree => L.comap (σ.automorphism ^ i.val).toMonoidHom
    (continuous_mulAut_pow hc i.val)
  let K := OpenSubgroup.iInfOfFinite H
  have he (g : G) : g ∈ K ↔ ∀ i : Fin σ.degree, (σ.automorphism ^ i.val) g ∈ L := by
    change g ∈ ⨅ i, (H i).toSubgroup ↔ _
    exact Subgroup.mem_iInf
  have h0 : K ≤ L := by
    intro g hg
    simpa using (he g).mp hg ⟨0, σ.degree_pos⟩
  have hs (g : G) (hg : g ∈ K) : σ.automorphism g ∈ K := by
    rw [he]
    intro i
    change (σ.automorphism ^ i.val * σ.automorphism) g ∈ L
    rw [← pow_succ]
    rcases (Nat.succ_le_of_lt i.isLt).eq_or_lt with h|h
    · rw [← Nat.succ_eq_add_one, h, σ.period]
      exact h0 hg
    · exact (he g).mp hg ⟨_, h⟩
  refine ⟨K, h0, fun g => ⟨fun hg => ?_, hs g⟩⟩
  have hpow (k : ℕ) : (σ.automorphism ^ (k + 1)) g ∈ K := by
    induction k with
    | zero => simpa using hg
    | succ k ih => rw [pow_succ']; exact hs _ ih
  have hh := hpow (σ.degree - 1)
  rw [Nat.sub_add_cancel σ.degree_pos, σ.period] at hh
  exact hh

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem doubleCoset_eq_iff (K : OpenSubgroup G)
    (hK : ∀ g, σ.automorphism g ∈ K ↔ g ∈ K) (x y : G) :
    DoubleCoset.mk B.borel.P K.toSubgroup x = DoubleCoset.mk B.borel.P K.toSubgroup y ↔
    DoubleCoset.mk B.borel.P K.toSubgroup (σ.automorphism x) =
      DoubleCoset.mk B.borel.P K.toSubgroup (σ.automorphism y) := by
  rw [DoubleCoset.eq, DoubleCoset.eq]
  constructor
  · rintro ⟨p, hp, k, hk, rfl⟩
    exact ⟨_, (σ.preserves_borel p).mpr hp, _, (hK k).mpr hk, by rw [map_mul, map_mul]⟩
  · rintro ⟨p, hp, k, hk, he⟩
    refine ⟨σ.automorphism.symm p, (σ.preserves_borel _).mp (by simpa using hp),
      σ.automorphism.symm k, (hK _).mp (by simpa using hk), ?_⟩
    apply σ.automorphism.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, he]

variable {σ} {χ : B.UnramifiedCharacter} {A : σ.Intertwiner (B.principalSeries χ)}

/-- A translated section cut down to the double coset through the inverse representative. -/
def translatedCut (f : B.principalSeries χ) (x : G) (K : OpenSubgroup G) : B.principalSeries χ :=
  B.bruhatCut χ x K ((B.principalSeries χ).representation x f)

theorem IsCanonical.translatedCut_eq (hA : σ.IsCanonical A) (f : B.principalSeries χ)
    (hf : A.equiv f = f) (x : G) (K : OpenSubgroup G)
    (hK : ∀ g, σ.automorphism g ∈ K ↔ g ∈ K) :
    A.equiv (translatedCut f x K) = translatedCut f (σ.automorphism x) K := by
  apply B.principalSeries_ext
  intro g
  rw [hA, translatedCut, translatedCut, B.eval_bruhatCut, B.eval_bruhatCut,
    σ.doubleCoset_eq_iff K hK, map_inv, MulEquiv.apply_symm_apply]
  split
  · change B.eval χ f (σ.automorphism.symm g * x) = B.eval χ f (g * σ.automorphism x)
    have he := hA f (g * σ.automorphism x)
    rw [hf, map_mul, MulEquiv.symm_apply_apply] at he
    exact he.symm
  · rfl

variable (σ)

set_option maxHeartbeats 600000 in
/-- Equivariant Bruhat representatives give a permuted grading of the canonical extension.
The order of the orbits need not be invariant under the generator. -/
theorem hasCanonicalGrading_of_bruhat [T2Space G] [SigmaCompactSpace G]
    [CompactSpace (Induction.LeftQuotient B.borel.P)] [Finite B.W]
    (hc : Continuous σ.automorphism) (hIw : B.IsIwasawa)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection)
    (rep : B.W → normalizer B.borel.M) (hrep : ∀ w, (QuotientGroup.mk (rep w) : B.W) = w)
    (hσ : ∀ w, σ.automorphism (rep w) = (rep (σ.weyl w) : G))
    (hbij : Function.Bijective fun w =>
      DoubleCoset.mk B.borel.P B.borel.P ((rep w : G))⁻¹)
    (hx : ∀ w, ∀ h ∈ B.borel.U, ((rep w : G))⁻¹ * h * rep w ∈ B.borel.P →
      ((rep w : G))⁻¹ * h * rep w ∈ B.borel.U)
    (hmod : ∀ w l, (B.borel.modulus l : ℝ≥0) * B.borel.modulus (B.leviConj (rep w) l) =
      (B.cellModulus (rep w) l : ℝ≥0) ^ 2) : σ.HasCanonicalGrading := by
  classical
  intro χ A hA
  let : Fintype B.W := Fintype.ofFinite _
  obtain ⟨m, e, s, C, hs, hgr, hmem⟩ :=
    B.exists_bruhatSupportFiltration hlim hproj rep hrep hbij hx hmod χ
  let f := hIw.sphericalVector χ
  have hf : B.IsStandardSphericalVector χ f := hIw.isStandardSphericalVector_sphericalVector χ
  have hfix := hA.apply_eq_of_fixed hIw.exists_mul_mem hf.1
  have hcut (i : Fin m) : ∃ L : OpenSubgroup G, ∀ K : OpenSubgroup G, K ≤ L →
      (∀ g, B.eval χ (translatedCut f (rep (e i)) K) g ≠ 0 →
        Induction.quotientMap B.borel.P g ∈ s.initialOrbits i.succ) ∧
      B.eval χ (translatedCut f (rep (e i)) K) (s.representative i)⁻¹ = 1 ∧
      ∀ u : B.borel.U, 0 ≤ (B.eval χ (translatedCut f (rep (e i)) K)
        ((s.representative i)⁻¹ * u)).re := by
    rw [hs i]
    have hloc := s.cosetOrbit_isLocallyClosed i
    have hin := s.cosetOrbit_subset_initialOrbits_succ i
    rw [hs i] at hloc hin
    apply B.exists_bruhatCut χ _ (rep (e i)) hloc (hx _) _ _ (s.initial_open _)
    · apply hin
      exact ⟨1, by simp⟩
    · change B.eval χ f ((rep (e i) : G)⁻¹ * rep (e i)) = 1
      rw [inv_mul_cancel, hf.2]
  choose L hL using hcut
  obtain ⟨K, hK, hσK⟩ := σ.exists_invariant_subgroup hc (OpenSubgroup.iInfOfFinite L)
  have htest (i : Fin m) := hL i K (hK.trans (OpenSubgroup.iInfOfFinite_le L i))
  let v (w : B.W) := B.principalClass χ (translatedCut f (rep w) K)
  refine ⟨Finset.univ, Finset.coe_univ, hasPermutedJacquetGrading_of_filtration A χ e C hgr v
    (fun w => ?_) (fun i => ?_) (fun i => ?_)⟩
  · exact (A.isJacquetAction (translatedCut f (rep w) K)).trans
      (congrArg (B.principalClass χ) (by rw [hA.translatedCut_eq f hfix _ K hσK, hσ]))
  · exact (hmem _ _).mpr ⟨_, (htest i).1, rfl⟩
  · intro hm
    obtain ⟨g, hg, he⟩ := (hmem _ _).mp hm
    exact B.principalClass_ne_of_positive χ hlim s i _ g
      (by rw [(htest i).2.1]; simp) (htest i).2.2 hg he.symm

end Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction
