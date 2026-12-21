import Langlands.Stabilization.Local.UniformExtension
import Langlands.Global.AdelicFunctoriality.MixedWeakApproximation
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! # Uniform realization of local Galois extensions -/

noncomputable section

open Langlands.Global Langlands.Global.AdelicFunctoriality Polynomial IntermediateField
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped TensorProduct

namespace Langlands.Stabilization.Local

universe u v w

private theorem local_polynomial (k : Type u) [Field k] [CharZero k]
    (E : Type v) [Field E] [Algebra k E] [FiniteDimensional k E] [IsGalois k E]
    (d : ℕ) (hd : Module.finrank k E ≤ d) :
    ∃ f : k[X], f.Monic ∧ f.natDegree = d ∧ f.Separable ∧ IsSplittingField k E f := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element k E
  have hi := Algebra.IsIntegral.isIntegral (R := k) x
  have h : ∃ f : k[X], f.Monic ∧ f.natDegree = d ∧ f.Separable ∧
      (f.map (algebraMap k E)).Splits ∧ aeval x f = 0 := by
    induction d, hd using Nat.le_induction with
    | base =>
      refine ⟨minpoly k x, minpoly.monic hi, ?_, (minpoly.irreducible hi).separable,
        Normal.splits inferInstance x, minpoly.aeval k x⟩
      rw [← IntermediateField.adjoin.finrank hi, hx, IntermediateField.finrank_top']
    | succ n _ ih =>
      obtain ⟨f, hf, hn, hs, hsp, hr⟩ := ih
      obtain ⟨a, ha⟩ := (finite_setOfPred_isRoot hf.ne_zero).exists_notMem
      have hc := ((irreducible_X_sub_C a).isCoprime_or_dvd f).resolve_right
        (fun h => ha (dvd_iff_isRoot.mp h))
      refine ⟨f * (X - C a), hf.mul (monic_X_sub_C a), ?_, hs.mul separable_X_sub_C hc.symm,
        ?_, by rw [map_mul, hr, zero_mul]⟩
      · rw [natDegree_mul hf.ne_zero (monic_X_sub_C a).ne_zero, hn, natDegree_X_sub_C]
      · rw [Polynomial.map_mul]
        exact hsp.mul ((Splits.X_sub_C a).map _)
  obtain ⟨f, hf, hn, hs, hsp, hr⟩ := h
  refine ⟨f, hf, hn, hs, isSplittingField_iff_intermediateField.mpr ⟨hsp, ?_⟩⟩
  apply top_unique
  rw [← hx]
  exact IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr (hf.mem_rootSet.mpr hr))

private theorem degree_bound {F : Type u} [Field F] [CharZero F] (f : F[X]) :
    Module.finrank F f.SplittingField ≤ f.natDegree.factorial := by
  classical
  let : IsGalois F f.SplittingField := ⟨⟩
  let : Fact (f.map (algebraMap F f.SplittingField)).Splits := ⟨SplittingField.splits f⟩
  rw [← IsGalois.card_aut_eq_finrank]
  apply (Nat.card_le_card_of_injective _ (Gal.galActionHom_injective f f.SplittingField)).trans
  rw [Nat.card_perm, Nat.card_eq_fintype_card]
  apply Nat.factorial_le
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  exact (Multiset.toFinset_card_le _).trans f.card_roots_map_le_natDegree

private theorem norm_le_of_aut {k : Type u} [NontriviallyNormedField k] [CompleteSpace k]
    {L : Type v} [NormedField L] [NormedAlgebra k L] [Algebra.IsAlgebraic k L]
    (σ : L ≃ₐ[k] L) (x : L) : ‖σ x‖ ≤ ‖x‖ := by
  let := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := k) x)
  let φ := LinearMap.toContinuousLinearMap (σ.toAlgHom.comp (k⟮x⟯).val).toLinearMap
  by_cases hx : x = 0
  · simp [hx]
  by_contra! h
  have hp := norm_pos_iff.mpr hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖φ‖ ((one_lt_div hp).mpr h)
  rw [div_pow, lt_div_iff₀ (pow_pos hp n)] at hn
  have hb : ‖σ (x ^ n)‖ ≤ ‖φ‖ * ‖x ^ n‖ := φ.le_opNorm ((AdjoinSimple.gen k x) ^ n)
  rw [map_pow, norm_pow, norm_pow] at hb
  exact hn.not_ge hb

private theorem fixes_adjoin_iff {k : Type u} [Field k] {L : Type v} [Field L] [Algebra k L]
    (σ : L ≃ₐ[k] L) (S : Set L) :
    σ ∈ (adjoin k S).fixingSubgroup ↔ ∀ x : S, σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x => h x (subset_adjoin _ _ x.property), fun h x hx => ?_⟩
  exact adjoin_induction k (motive := fun y _ => σ y = y) (fun a ha => h ⟨a, ha⟩)
    (fun a => σ.commutes a) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb])
    (fun _ _ ha => by rw [map_inv₀, ha]) (fun _ _ _ _ ha hb => by rw [map_mul, ha, hb]) hx

private theorem root_matching {k : Type u} [NormedField k] (L : Type v) [NormedField L]
    [NormedAlgebra k L] [IsAlgClosed L] {f : k[X]} (hf : f.Monic) (hs : f.Separable)
    (hd : 0 < f.natDegree) :
    ∃ ε > 0, ∀ g : k[X], g.Monic → g.natDegree = f.natDegree →
      (∀ i, ‖g.coeff i - f.coeff i‖ < ε) →
      ∃ (β : f.rootSet L → g.rootSet L) (r : ℝ), Function.Surjective β ∧
        (∀ a, ‖a.val - (β a).val‖ < r) ∧
        ∀ a b : f.rootSet L, ∀ z : L, ‖a.val - z‖ < r → ‖b.val - z‖ < r → a = b := by
  classical
  let S := f.rootSet L
  let R := insert (1 : ℝ) (Finset.univ.image (fun p : S × S =>
    if p.1 = p.2 then 1 else ‖p.1.val - p.2.val‖ / 2))
  let r := R.inf' (by simp [R]) id
  have hr : 0 < r := by
    unfold r
    rw [Finset.lt_inf'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact zero_lt_one
    obtain ⟨⟨a,b⟩, -, rfl⟩ := Finset.mem_image.mp hy
    dsimp only [id]
    split_ifs with h
    · exact zero_lt_one
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (mt Subtype.ext h))) (by norm_num)
  have hsep {a b : S} {z : L} (ha : ‖a.val - z‖ < r) (hb : ‖b.val - z‖ < r) : a = b := by
    by_contra h
    have hz : ‖a.val - b.val‖ / 2 ∈ R := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(a,b), Finset.mem_univ _, by simp [h]⟩)
    have hmin : r ≤ ‖a.val - b.val‖ / 2 := Finset.inf'_le id hz
    have htri := norm_sub_le_norm_sub_add_norm_sub a.val z b.val
    rw [norm_sub_rev z b.val] at htri
    linarith
  let B := 1 + ∑ a : S, ‖a.val‖
  have hB : 0 < B := by unfold B; positivity
  let ε := (r / B) ^ f.natDegree / (f.natDegree + 1)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, fun g hg hdeg hc => ?_⟩
  have hradius : (((f.natDegree : ℝ) + 1) * ε) ^ (f.natDegree : ℝ)⁻¹ = r / B := by
    unfold ε
    rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) hd.ne']
  have hnear (a : S) : ∃ b : g.rootSet L, ‖a.val - b.val‖ < r := by
    obtain ⟨b, hb, hdist⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε
      (hf.mem_rootSet.mp a.property) hf hg hdeg hc (IsAlgClosed.splits _)
    refine ⟨⟨b, hg.mem_rootSet.mpr (mem_aroots.mp hb).2⟩, hdist.trans_le ?_⟩
    have hsize : max ‖a.val‖ 1 ≤ B := by
      have ha : ‖a.val‖ ≤ ∑ x : S, ‖x.val‖ :=
        Finset.single_le_sum (f := fun x : S => ‖x.val‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
      unfold B
      exact max_le (by linarith) (by linarith [norm_nonneg a.val])
    rw [hradius]
    exact (mul_le_mul_of_nonneg_left hsize (div_nonneg hr.le hB.le)).trans_eq (div_mul_cancel₀ r hB.ne')
  choose β hβ using hnear
  have hi : Function.Injective β := fun a b h => hsep (hβ a) (by rw [h]; exact hβ b)
  refine ⟨β, r, ?_, hβ, fun _ _ _ ha hb => hsep ha hb⟩
  refine ((Fintype.bijective_iff_injective_and_card β).mpr ⟨hi, ?_⟩).2
  exact le_antisymm (Fintype.card_le_of_injective β hi) (by
    rw [card_rootSet_eq_natDegree hs (IsAlgClosed.splits _), ← hdeg]
    simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans g.card_roots_map_le_natDegree)

private theorem preserves_splitting_field {k : Type u} [NontriviallyNormedField k]
    [CompleteSpace k] [CharZero k] (L : Type v) [NormedField L] [NormedAlgebra k L]
    [IsAlgClosed L] [Algebra.IsAlgebraic k L] {f : k[X]} (hf : f.Monic) (hs : f.Separable)
    (hd : 0 < f.natDegree) :
    ∃ ε > 0, ∀ g : k[X], g.Monic → g.natDegree = f.natDegree →
      (∀ i, ‖g.coeff i - f.coeff i‖ < ε) → adjoin k (f.rootSet L) = adjoin k (g.rootSet L) := by
  obtain ⟨ε, hε, h⟩ := root_matching L hf hs hd
  refine ⟨ε, hε, fun g hg hdeg hc => ?_⟩
  obtain ⟨β, r, hsurj, hnear, hsep⟩ := h g hg hdeg hc
  let : Normal k L := ⟨fun _ => IsAlgClosed.splits _⟩
  let : IsGalois k L := ⟨⟩
  apply Function.LeftInverse.injective
    (show Function.LeftInverse (fun H : Subgroup (L ≃ₐ[k] L) => fixedField H)
      (fun M => M.fixingSubgroup) from fun M => InfiniteGalois.fixedField_fixingSubgroup M)
  ext σ
  rw [fixes_adjoin_iff, fixes_adjoin_iff]
  have root {p : k[X]} (hp : p.Monic) (a : p.rootSet L) : σ a.val ∈ p.rootSet L := by
    apply hp.mem_rootSet.mpr
    change aeval (σ.toAlgHom a.val) p = 0
    rw [aeval_algHom_apply σ.toAlgHom, hp.mem_rootSet.mp a.property, map_zero]
  have hσ (a : f.rootSet L) : ‖σ a.val - σ (β a).val‖ < r := by
    rw [← map_sub]
    exact (norm_le_of_aut σ _).trans_lt (hnear a)
  have comm (a : f.rootSet L) : (β ⟨σ a.val, root hf a⟩).val = σ (β a).val := by
    obtain ⟨b, hb⟩ := hsurj ⟨σ (β a).val, root hg (β a)⟩
    have he : (β b).val = σ (β a).val := congrArg Subtype.val hb
    rw [hsep ⟨σ a.val, root hf a⟩ b _ (hσ a) (he ▸ hnear b)]
    exact he
  constructor
  · intro hfix b
    obtain ⟨a, rfl⟩ := hsurj b
    exact (comm a).symm.trans (congrArg (fun x => (β x).val) (Subtype.ext (hfix a)))
  · intro hfix a
    have hx := hσ a
    rw [hfix (β a)] at hx
    exact congrArg Subtype.val (hsep ⟨σ a.val, root hf a⟩ a _ hx (hnear a))

private theorem prescribe_local (k : Type u) [NontriviallyNormedField k]
    [CompleteSpace k] [CharZero k] (L : Type v) [NormedField L] [NormedAlgebra k L]
    [IsAlgClosed L] [Algebra.IsAlgebraic k L]
    (E : Type w) [Field E] [Algebra k E] [FiniteDimensional k E] [IsGalois k E]
    (d : ℕ) (hd : Module.finrank k E ≤ d) :
    ∃ (f : k[X]) (ε : ℝ), f.Monic ∧ f.natDegree = d ∧ 0 < ε ∧
      ∀ g : k[X], g.Monic → g.natDegree = d → (∀ i, ‖g.coeff i - f.coeff i‖ < ε) →
        IsSplittingField k E g := by
  obtain ⟨f, hf, hdeg, hs, hsp⟩ := local_polynomial k E d hd
  have hd' : 0 < f.natDegree := hdeg.symm ▸ (Module.finrank_pos.trans_le hd)
  obtain ⟨ε, hε, he⟩ := preserves_splitting_field L hf hs hd'
  refine ⟨f, ε, hf, hdeg, hε, fun g hg hgdeg hc => ?_⟩
  let M := adjoin k (f.rootSet L)
  have hfM : IsSplittingField k M f := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hgM : IsSplittingField k M g := by
    unfold M
    rw [he g hg (hgdeg.trans hdeg.symm) hc]
    exact adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  exact IsSplittingField.of_algEquiv E g ((IsSplittingField.algEquiv M f).trans
    (IsSplittingField.algEquiv E f).symm)

section Places
variable {F : Type u} [Field F] [NumberField F]

private theorem prescribe_finite (p : FinitePlace F)
    (E : Type v) [Field E] [Algebra (FiniteCompletion F p) E]
    [FiniteDimensional (FiniteCompletion F p) E] [IsGalois (FiniteCompletion F p) E]
    (d : ℕ) (hd : Module.finrank (FiniteCompletion F p) E ≤ d) :
    ∃ (f : (FiniteCompletion F p)[X]) (ε : ℝ), f.Monic ∧ f.natDegree = d ∧ 0 < ε ∧
      ∀ g : (FiniteCompletion F p)[X], g.Monic → g.natDegree = d →
        (∀ i, ‖g.coeff i - f.coeff i‖ < ε) → IsSplittingField (FiniteCompletion F p) E g := by
  let k := FiniteCompletion F p
  let : NontriviallyNormedField k := Valued.toNontriviallyNormedField (FiniteCompletion F p)
    (WithZero (Multiplicative ℤ))
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : IsUltrametricDist k := ⟨fun x y z => by
    refine (Valuation.norm_add_le _ (x - y) (y - z)).trans_eq' ?_
    simp only [sub_add_sub_cancel]
    rfl⟩
  let L := AlgebraicClosure k
  let : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField k L
  let : NormedAlgebra k L := spectralNorm.normedAlgebra k L
  exact prescribe_local k L E d hd

private theorem prescribe_infinite (p : InfinitePlace F)
    (E : Type v) [Field E] [Algebra (InfiniteCompletion F p) E]
    [FiniteDimensional (InfiniteCompletion F p) E] [IsGalois (InfiniteCompletion F p) E]
    (d : ℕ) (hd : Module.finrank (InfiniteCompletion F p) E ≤ d) :
    ∃ (f : (InfiniteCompletion F p)[X]) (ε : ℝ), f.Monic ∧ f.natDegree = d ∧ 0 < ε ∧
      ∀ g : (InfiniteCompletion F p)[X], g.Monic → g.natDegree = d →
        (∀ i, ‖g.coeff i - f.coeff i‖ < ε) → IsSplittingField (InfiniteCompletion F p) E g := by
  let k := InfiniteCompletion F p
  let : NontriviallyNormedField k :=
    { (inferInstance : NormedField k) with
      non_trivial := by
        refine ⟨2, ?_⟩
        rw [← (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding p).norm_map_of_map_zero
          (map_zero (NumberField.InfinitePlace.Completion.extensionEmbedding p)) (2 : k)]
        norm_num only [map_ofNat, Complex.norm_ofNat] }
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  let L := AlgebraicClosure k
  let i := NumberField.InfinitePlace.Completion.extensionEmbedding p
  let : Algebra k ℂ := i.toAlgebra
  let j : L →ₐ[k] ℂ := IsAlgClosed.lift
  let : NormedField L := NormedField.induced L ℂ j j.injective
  let : NormedAlgebra k L :=
    { (inferInstance : Algebra k L) with
      norm_smul_le := fun a x => by
        change ‖j (a • x)‖ ≤ ‖a‖ * ‖j x‖
        rw [Algebra.smul_def, map_mul, norm_mul, j.commutes]
        have ha : ‖i a‖ = ‖a‖ :=
          (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding p).norm_map_of_map_zero
            (map_zero i) a
        exact le_of_eq (congrArg (· * ‖j x‖) ha) }
  exact prescribe_local k L E d hd

omit [NumberField F] in
private theorem splitting_of_tensor {K k L : Type u} [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra k L] [Algebra K L]
    [IsScalarTower F K L] [IsScalarTower F k L] (f : F[X]) [IsSplittingField F K f]
    (P : k ⊗[F] K →ₐ[k] L) (hs : Function.Surjective P)
    (hm : ∀ x y, P (x ⊗ₜ[F] y) = algebraMap k L x * algebraMap K L y) :
    IsSplittingField k L (f.map (algebraMap F k)) := by
  constructor
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq F K L, ← Polynomial.map_map]
    exact (IsSplittingField.splits K f).map _
  · have hroots : (f.map (algebraMap F k)).rootSet L = f.rootSet L := by
      unfold rootSet aroots
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [hroots]
    let S := Algebra.adjoin k (f.rootSet L : Set L)
    have h : (IsScalarTower.toAlgHom F K L).range ≤ S.restrictScalars F := by
      rw [← IsSplittingField.adjoin_rootSet_eq_range K f]
      apply Algebra.adjoin_le
      intro x hx
      change x ∈ Algebra.adjoin k (f.rootSet L : Set L)
      exact Algebra.subset_adjoin hx
    apply top_unique
    rintro x -
    obtain ⟨t, rfl⟩ := hs x
    change P t ∈ S
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
    | tmul a b =>
      rw [hm]
      exact S.mul_mem (S.algebraMap_mem a) (h (show algebraMap K L b ∈ _ from ⟨b, rfl⟩))

private theorem eval_surjective {k A I : Type u} [Field k] [CommRing A] [Algebra k A]
    {B : I → Type u} [∀ i, Field (B i)] [∀ i, Algebra k (B i)]
    (P : A →ₐ[k] (∀ i, B i)) (hs : Function.Surjective P) (i : I) :
    Function.Surjective ((Pi.evalAlgHom k B i).comp P) := by
  classical
  intro x
  obtain ⟨t, ht⟩ := hs (Pi.single i x)
  exact ⟨t, by change P t i = x; rw [ht, Pi.single_eq_same]⟩

variable {K : Type u} [Field K] [NumberField K] [Algebra F K]

private theorem splitting_finite (p : FinitePlace F) (q : FinitePlace K)
    [hq : q.asIdeal.LiesOver p.asIdeal] (f : F[X]) [IsSplittingField F K f] :
    IsSplittingField (FiniteCompletion F p) (FiniteCompletion K q)
      (f.map (algebraMap F (FiniteCompletion F p))) := by
  let i : FinitePlacesAbove K p := ⟨q, hq⟩
  exact splitting_of_tensor f _ (eval_surjective (finiteTensorMap p)
    (finiteTensorMap_surjective p) i) (fun _ _ => rfl)

open scoped Langlands.Global.AdelicFunctoriality.InfiniteExtension in
private theorem splitting_infinite (p : InfinitePlace F) (q : InfinitePlace K)
    [hq : q.LiesOver p] (f : F[X]) [IsSplittingField F K f] :
    IsSplittingField (InfiniteCompletion F p) (InfiniteCompletion K q)
      (f.map (algebraMap F (InfiniteCompletion F p))) := by
  let : IsScalarTower F K q.Completion := .of_algebraMap_eq fun x => by
    apply NumberField.InfinitePlace.Completion.ext
    simp [NumberField.InfinitePlace.Completion.algebraMap_toCompletion,
      UniformSpace.Completion.algebraMap_def, WithAbs.algebraMap_right_apply]
  let i : InfinitePlacesAbove K p := ⟨q, hq⟩
  exact splitting_of_tensor f _ (eval_surjective (infiniteTensorMap p)
    (infiniteTensorMap_surjective p) i) (fun _ _ => rfl)

private theorem approximate (d : ℕ) (S : Finset (FinitePlace F)) (T : Finset (InfinitePlace F))
    (p : ∀ s : S, (FiniteCompletion F s.val)[X]) (q : ∀ t : T, (InfiniteCompletion F t.val)[X])
    (hp : ∀ s, (p s).Monic) (hp' : ∀ s, (p s).natDegree = d)
    (hq : ∀ t, (q t).Monic) (hq' : ∀ t, (q t).natDegree = d)
    (ε : S → ℝ) (η : T → ℝ) (hε : ∀ s, 0 < ε s) (hη : ∀ t, 0 < η t) :
    ∃ g : F[X], g.Monic ∧ g.natDegree = d ∧
      (∀ (s : S) (i : ℕ), ‖(g.map (algebraMap F (FiniteCompletion F s.val))).coeff i -
        (p s).coeff i‖ < ε s) ∧
      (∀ (t : T) (i : ℕ), ‖(g.map (algebraMap F (InfiniteCompletion F t.val))).coeff i -
        (q t).coeff i‖ < η t) := by
  classical
  have happrox (i : ℕ) : ∃ x : F,
      (∀ s : S, ‖algebraMap F (FiniteCompletion F s.val) x - (p s).coeff i‖ < ε s) ∧
      (∀ t : T, ‖algebraMap F (InfiniteCompletion F t.val) x - (q t).coeff i‖ < η t) := by
    let B (w : InfinitePlace F) : Set w.Completion :=
      if h : w ∈ T then Metric.ball ((q ⟨w,h⟩).coeff i) (η ⟨w,h⟩) else Set.univ
    have hB (w) : IsOpen (B w) := by
      unfold B
      split
      · exact Metric.isOpen_ball
      · exact isOpen_univ
    have hB' (w) : (B w).Nonempty := by
      unfold B
      split
      · exact ⟨_, Metric.mem_ball_self (hη _)⟩
      · exact Set.univ_nonempty
    obtain ⟨x, hx, hx'⟩ := exists_algebraMap_mem_open S
      (fun s => Metric.ball ((p s).coeff i) (ε s)) (fun _ => Metric.isOpen_ball)
      (fun s => ⟨_, Metric.mem_ball_self (hε s)⟩) B hB hB'
    exact ⟨x, fun s => by simpa only [Metric.mem_ball, dist_eq_norm] using hx s,
      fun t => by simpa only [B, dite_eq_left t.property, Metric.mem_ball, dist_eq_norm] using hx' t.val⟩
  choose b hbp hbq using happrox
  let g : F[X] := X ^ d + ∑ i ∈ Finset.range d, monomial i (b i)
  have hgcoef (i : ℕ) : g.coeff i = (if i = d then 1 else 0) + (if i < d then b i else 0) := by
    simp [g, coeff_X_pow, coeff_monomial]
  have hdeg : g.natDegree = d := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      simp [hgcoef, hi.ne', hi.not_gt]
    · simp [hgcoef]
  have hm : g.Monic := by simp [Monic, leadingCoeff, hdeg, hgcoef]
  have hnear {L : Type u} [NormedField L] [Algebra F L] (f : L[X]) (hf : f.Monic)
      (hfd : f.natDegree = d) (e : ℝ) (he : 0 < e)
      (hb : ∀ i, ‖algebraMap F L (b i) - f.coeff i‖ < e) (i : ℕ) :
      ‖(g.map (algebraMap F L)).coeff i - f.coeff i‖ < e := by
    rcases lt_trichotomy i d with hi | rfl | hi
    · simpa only [coeff_map, hgcoef, hi, hi.ne, ite_false, ite_true, zero_add] using hb i
    · rw [coeff_map, hgcoef, ite_eq_left rfl, ite_eq_right (lt_irrefl _), add_zero, map_one,
        ← hfd, hf.coeff_natDegree, sub_self, norm_zero]
      exact he
    · rw [coeff_map, coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hi),
        coeff_eq_zero_of_natDegree_lt (hfd.symm ▸ hi), map_zero, sub_self, norm_zero]
      exact he
  exact ⟨g, hm, hdeg,
    fun s => hnear (p s) (hp s) (hp' s) (ε s) (hε s) (fun i => hbp i s),
    fun t => hnear (q t) (hq t) (hq' t) (η t) (hη t) (fun i => hbq i t)⟩

end Places

/-- Uniform realization of prescribed local Galois extensions, Mœglin–Waldspurger X.3.6. -/
theorem uniformExtension : UniformExtensionStatement.{u,v,w} := by
  classical
  intro F _ _ d S T E _ _ _ _ D _ _ _ _ he hd
  choose p ε hp hp' hε hE using fun s : S => prescribe_finite s.val (E s) d (he s)
  choose q η hq hq' hη hD using fun t : T => prescribe_infinite t.val (D t) d (hd t)
  obtain ⟨g, hg, hg', hgp, hgq⟩ := approximate d S T p q hp hp' hq hq' ε η hε hη
  let K := g.SplittingField
  let : NumberField K := NumberField.of_module_finite F K
  let : IsGalois F K := ⟨⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact (degree_bound g).trans_eq (congrArg Nat.factorial hg')
  · intro s r hr
    let f := g.map (algebraMap F (FiniteCompletion F s.val))
    have := splitting_finite s.val r g
    have := hE s f (hg.map _) ((hg.natDegree_map _).trans hg') (hgp s)
    exact ⟨(IsSplittingField.algEquiv (FiniteCompletion K r) f).trans
      (IsSplittingField.algEquiv (E s) f).symm⟩
  · intro t r hr
    let f := g.map (algebraMap F (InfiniteCompletion F t.val))
    have := splitting_infinite t.val r g
    have := hD t f (hg.map _) ((hg.natDegree_map _).trans hg') (hgq t)
    exact ⟨(IsSplittingField.algEquiv (InfiniteCompletion K r) f).trans
      (IsSplittingField.algEquiv (D t) f).symm⟩

end Langlands.Stabilization.Local
