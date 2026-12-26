import Langlands.Endoscopy.Cover.ComparisonRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Comparing the second Langlands–Shelstad factor with the root tuple product -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u v w

namespace IsRootTuple

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
  {R S : Finset X} {γ : Multiplicative X →* Kˣ} {x y a : X → Kˣ}
  {χ : X → Kˣ → ℂˣ} {α : X}

theorem mem (hx : IsRootTuple ρ S γ x) (h : α ∈ S) : x α ∈ rootFieldUnits ρ α := by
  intro σ hσ
  rw [← hx.galois σ α h, hσ]

private theorem neg_mem_iff (hS : IsGaloisRootSet ρ S) : -α ∈ S ↔ α ∈ S :=
  ⟨fun h => by simpa using hS.neg_mem _ h, hS.neg_mem _⟩

private theorem gal_mem_iff (hS : IsGaloisRootSet ρ S) (σ : K ≃ₐ[F] K) : ρ σ α ∈ S ↔ α ∈ S :=
  ⟨fun h => by simpa only [Representation.inv_self_apply] using hS.galois_mem σ⁻¹ _ h,
    hS.galois_mem σ _⟩

private theorem value_neg : rootValue γ (-α) = (rootValue γ α)⁻¹ := by
  simp [rootValue]

private theorem value_ne : rootValue γ α ≠ 0 := (γ _).ne_zero

private theorem difference_ne (hx : IsRootTuple ρ S γ x) (h : α ∈ S)
    (hr : rootValue γ α ≠ 1) : (x α : K) - (x (-α) : K) ≠ 0 := by
  rw [sub_ne_zero]
  exact fun he => hr (by rw [← hx.ratio α h, he, div_self (x (-α)).ne_zero])

/-- Solve both coordinate equations for a given regular point and `a`-data. -/
theorem exists_of_datum (hS : IsGaloisRootSet ρ S) (hs : S ⊆ R)
    (hγ : IsRationalPoint ρ γ) (ha : IsADatum ρ R a) (hr : ∀ α ∈ S, rootValue γ α ≠ 1) :
    ∃ y, IsRootTuple ρ S γ y ∧ ∀ α ∈ S, (y α : K) - (y (-α) : K) = a α := by
  classical
  let y : X → Kˣ := fun α => if h : α ∈ S then
    Units.mk0 ((a α : K) * rootValue γ α / (rootValue γ α - 1))
      (div_ne_zero (mul_ne_zero (a α).ne_zero value_ne) (sub_ne_zero.mpr (hr _ h))) else 1
  have hy (α : X) (h : α ∈ S) : (y α : K) =
      (a α : K) * rootValue γ α / (rootValue γ α - 1) := by simp [y, h]
  have hn (α : X) (h : α ∈ S) : (y (-α) : K) = (a α : K) / (rootValue γ α - 1) := by
    rw [hy _ (hS.neg_mem _ h), ha.neg _ (hs h), value_neg]
    have h₀ : rootValue γ α ≠ 0 := value_ne
    have h₁ := sub_ne_zero.mpr (hr _ h)
    have h₂ : (rootValue γ α)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hr _ h)
    rw [div_eq_div_iff h₂ h₁]
    field_simp
    ring
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro σ α h
    rw [hy _ (hS.galois_mem σ _ h), hy _ h, ha.galois σ _ (hs h)]
    simp only [rootValue, hγ σ α, map_div₀, map_mul, map_sub, map_one]
  · intro α h
    rw [div_eq_iff (y (-α)).ne_zero, hy _ h, hn _ h]
    ring
  · intro α h
    rw [hy _ h, hn _ h, ← sub_div, div_eq_iff (sub_ne_zero.mpr (hr _ h))]
    ring

/-- Extend the differences over the other roots by the original `a`-data. -/
theorem extend_differences (hS : IsGaloisRootSet ρ S) (ha : IsADatum ρ R a)
    (hx : IsRootTuple ρ S γ x) (hr : ∀ α ∈ S, rootValue γ α ≠ 1) :
    ∃ b, IsADatum ρ R b ∧ (∀ α ∉ S, b α = a α) ∧
      ∀ α ∈ S, (x α : K) - (x (-α) : K) = b α := by
  classical
  let b := fun α => if h : α ∈ S then
    Units.mk0 _ (hx.difference_ne h (hr _ h)) else a α
  have hb (α : X) (h : α ∈ S) : (b α : K) = (x α : K) - (x (-α) : K) := by simp [b, h]
  have hb' (α : X) (h : α ∉ S) : b α = a α := by simp [b, h]
  refine ⟨b, ⟨?_, ?_⟩, hb', fun α h => (hb _ h).symm⟩
  · intro σ α h
    by_cases hm : α ∈ S
    · rw [hb _ (hS.galois_mem σ _ hm), hb _ hm, map_sub, ← hx.galois σ _ hm,
        ← hx.galois σ _ (hS.neg_mem _ hm), map_neg]
    · rw [hb' _ ((gal_mem_iff hS σ).not.mpr hm), hb' _ hm, ha.galois σ _ h]
  · intro α h
    by_cases hm : α ∈ S
    · rw [hb _ (hS.neg_mem _ hm), hb _ hm, neg_neg, neg_sub]
    · rw [hb' _ ((neg_mem_iff hS).not.mpr hm), hb' _ hm, ha.neg _ h]

private def opp (O : Quotient (orbitSetoid ρ)) : Quotient (orbitSetoid ρ) :=
  Quotient.mk _ (-O.out)

private theorem out_transport (O : Quotient (orbitSetoid ρ))
    (e : O = Quotient.mk _ α) : ∃ σ : K ≃ₐ[F] K, ρ σ α = O.out :=
  Quotient.exact (O.out_eq.trans e)

private theorem opp_opp (O : Quotient (orbitSetoid ρ)) : opp (opp O) = O := by
  obtain ⟨σ, he⟩ := out_transport (α := -O.out) (opp O) rfl
  refine Eq.trans ?_ O.out_eq
  apply Quotient.sound
  exact ⟨σ, by rw [← he, map_neg, neg_neg]⟩

private theorem opp_fixed (O : Quotient (orbitSetoid ρ)) :
    opp O = O ↔ IsSymmetric ρ O.out := by
  constructor
  · exact fun h => Quotient.exact (h.trans O.out_eq.symm)
  · exact fun h => (Quotient.sound (s := orbitSetoid ρ) h).trans O.out_eq

private theorem out_mem (hS : IsGaloisRootSet ρ S) {O : Quotient (orbitSetoid ρ)}
    (hO : O ∈ orbits ρ S) : O.out ∈ S := by
  classical
  obtain ⟨β, hβ, e⟩ := Finset.mem_image.mp hO
  obtain ⟨σ, he⟩ := out_transport O e.symm
  rw [← he]
  exact hS.galois_mem σ β hβ

private theorem opp_mem (hS : IsGaloisRootSet ρ S) (O : Quotient (orbitSetoid ρ))
    (hO : O ∈ orbits ρ S) : opp O ∈ orbits ρ S := by
  classical
  exact Finset.mem_image.mpr ⟨-O.out, hS.neg_mem _ (out_mem hS hO), rfl⟩

private theorem chi_out (hs : S ⊆ R) (hχ : IsChiDatum ρ R χ)
    (hx : IsRootTuple ρ S γ x) (h : α ∈ S) (O : Quotient (orbitSetoid ρ))
    (e : O = Quotient.mk _ α) : χ O.out (x O.out) = χ α (x α) := by
  obtain ⟨σ, he⟩ := out_transport O e
  have hu : x (ρ σ α) = Units.map (σ : K →* K) (x α) := Units.ext (hx.galois σ α h)
  rw [← he, hu, hχ.galois σ α (hs h) _ (hx.mem h)]

/-- A change of lift at a root is equal to the change at its negative. -/
theorem div_neg (hx : IsRootTuple ρ S γ x) (hy : IsRootTuple ρ S γ y) (h : α ∈ S) :
    x (-α) / y (-α) = x α / y α := by
  have e := (div_eq_div_iff (x (-α)).ne_zero (y (-α)).ne_zero).mp
    ((hx.ratio α h).trans (hy.ratio α h).symm)
  apply Units.ext
  rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val,
    div_eq_div_iff (y (-α)).ne_zero (y α).ne_zero, mul_comm]
  exact e.symm

/-- The quotient at a root is defined over the field of the unordered pair. -/
theorem div_mem (hx : IsRootTuple ρ S γ x) (hy : IsRootTuple ρ S γ y) (h : α ∈ S) :
    x α / y α ∈ pmRootFieldUnits ρ α := by
  intro σ hσ
  rw [Units.val_div_eq_div_val, map_div₀, ← hx.galois σ α h, ← hy.galois σ α h,
    ← Units.val_div_eq_div_val, ← Units.val_div_eq_div_val]
  rcases hσ with e | e
  · rw [e]
  · rw [e, hx.div_neg hy h]

private theorem chi_div (hs : S ⊆ R) (hχ : IsChiDatum ρ R χ)
    (hx : IsRootTuple ρ S γ x) (hy : IsRootTuple ρ S γ y) (h : α ∈ S) :
    χ α (x α) / χ α (y α) = χ α (x α / y α) := by
  have hd := (rootFieldUnits ρ α).div_mem (hx.mem h) (hy.mem h)
  rw [div_eq_iff_eq_mul, ← hχ.map_mul _ (hs h) _ hd _ (hy.mem h), div_mul_cancel]

private theorem ratio_opp (hS : IsGaloisRootSet ρ S) (hs : S ⊆ R)
    (hχ : IsChiDatum ρ R χ) (hx : IsRootTuple ρ S γ x) (hy : IsRootTuple ρ S γ y)
    (O : Quotient (orbitSetoid ρ)) (hO : O ∈ orbits ρ S) :
    χ (opp O).out (x (opp O).out) / χ (opp O).out (y (opp O).out) =
      (χ O.out (x O.out) / χ O.out (y O.out))⁻¹ := by
  have h := out_mem hS hO
  have hn := hS.neg_mem _ h
  rw [chi_out hs hχ hx hn (opp O) rfl, chi_out hs hχ hy hn (opp O) rfl,
    chi_div hs hχ hx hy hn, hx.div_neg hy h, chi_div hs hχ hx hy h,
    hχ.neg _ (hs h) _ ((rootFieldUnits ρ _).div_mem (hx.mem h) (hy.mem h))]

/-- Paired asymmetric orbits cancel. Each fixed orbit contributes a quadratic sign. -/
theorem tupleChi_div (hS : IsGaloisRootSet ρ S) (hs : S ⊆ R)
    (hχ : IsChiDatum ρ R χ) (hx : IsRootTuple ρ S γ x) (hy : IsRootTuple ρ S γ y) :
    tupleChi ρ S χ x / tupleChi ρ S χ y = tupleSign ρ S x y := by
  classical
  let d := fun O : Quotient (orbitSetoid ρ) => χ O.out (x O.out) / χ O.out (y O.out)
  let s := fun O : Quotient (orbitSetoid ρ) => if IsSymmetric ρ O.out then
    (if IsRootNorm ρ O.out (x O.out / y O.out) then (1 : ℂˣ) else -1) else 1
  have fixed (O) (hO : O ∈ orbits ρ S) (he : opp O = O) : d O / s O = 1 := by
    have h := out_mem hS hO
    have hsym := (opp_fixed O).mp he
    dsimp only [s, d]
    rw [ite_eq_left hsym, chi_div hs hχ hx hy h, hχ.quadratic _ (hs h) hsym _ (hx.div_mem hy h),
      div_self']
  unfold tupleChi
  rw [← Finset.prod_div_distrib]
  change (∏ O ∈ orbits ρ S, d O) = ∏ O ∈ orbits ρ S, s O
  rw [← div_eq_one, ← Finset.prod_div_distrib]
  refine Finset.prod_involution (fun O _ => opp O) ?_ ?_ (opp_mem hS) (fun O _ => opp_opp O)
  · intro O hO
    by_cases he : opp O = O
    · rw [he, fixed O hO he, one_mul]
    · have he' : opp (opp O) ≠ opp O := by rw [opp_opp]; exact Ne.symm he
      have hinv : d (opp O) = (d O)⁻¹ := ratio_opp hS hs hχ hx hy O hO
      dsimp only [s]
      rw [ite_eq_right ((opp_fixed O).not.mp he), ite_eq_right ((opp_fixed (opp O)).not.mp he'),
        hinv, div_one, div_one, mul_inv_cancel]
  · exact fun O hO hn he => hn (fixed O hO he)

private theorem argument (hx : IsRootTuple ρ S γ x) (h : α ∈ S)
    (he : (x α : K) - (x (-α) : K) = a α) :
    rootArgument a γ α = ((x (-α))⁻¹ : Kˣ) := by
  rw [rootArgument, ← hx.ratio _ h, Units.val_inv_eq_inv_val, div_eq_iff (a α).ne_zero, ← he]
  field_simp

private theorem chi_inv (hχ : IsChiDatum ρ R χ) (h : α ∈ R)
    {z : Kˣ} (hz : z ∈ rootFieldUnits ρ α) :
    χ α z⁻¹ = χ (-α) z := by
  have hone : χ α 1 = 1 := by
    have he := hχ.map_mul _ h _ hz _ (rootFieldUnits ρ α).one_mem
    rw [mul_one] at he
    exact mul_left_cancel (show χ α z * χ α 1 = χ α z * 1 by rw [← he, mul_one])
  rw [hχ.neg _ h z hz, eq_inv_iff_mul_eq_one,
    ← hχ.map_mul _ h _ ((rootFieldUnits ρ α).inv_mem hz) _ hz, inv_mul_cancel, hone]

private theorem chi_argument (hS : IsGaloisRootSet ρ S) (hs : S ⊆ R)
    (hχ : IsChiDatum ρ R χ) (hx : IsRootTuple ρ S γ x) (h : α ∈ S)
    (he : (x α : K) - (x (-α) : K) = a α) :
    chiValue (χ α) (rootArgument a γ α) = (χ (-α) (x (-α)) : ℂ) := by
  have hz : x (-α) ∈ rootFieldUnits ρ α := by
    intro σ hσ
    rw [← hx.galois σ _ (hS.neg_mem _ h), map_neg, hσ]
  have hv (z : Kˣ) : chiValue (χ α) (z : K) = (χ α z : ℂ) := by
    simp [chiValue]
  rw [hx.argument h he, hv, chi_inv hχ (hs h) hz]

open Classical in
/-- With differences prescribed on all the complementary roots, reindexing by
negation gives the tuple product. -/
theorem deltaII_of_differences {RH : Finset X} (hS : IsGaloisRootSet ρ (R \ RH))
    (hχ : IsChiDatum ρ R χ) (hx : IsRootTuple ρ (R \ RH) γ x)
    (he : ∀ α ∈ R \ RH, (x α : K) - (x (-α) : K) = a α) :
    deltaII ρ R RH a χ γ = (tupleChi ρ (R \ RH) χ x : ℂ) := by
  unfold deltaII tupleChi
  rw [Units.coe_prod]
  refine Finset.prod_nbij' opp opp (opp_mem hS) (opp_mem hS)
    (fun O _ => opp_opp O) (fun O _ => opp_opp O) ?_
  intro O hO
  have h := out_mem hS hO
  rw [chi_argument hS Finset.sdiff_subset hχ hx h (he _ h),
    chi_out Finset.sdiff_subset hχ hx (hS.neg_mem _ h) (opp O) rfl]

private theorem eq_of_difference (hx : IsRootTuple ρ S γ x) (hy : IsRootTuple ρ S γ y)
    (h : α ∈ S) (hr : rootValue γ α ≠ 1)
    (he : (x α : K) - (x (-α) : K) = (y α : K) - (y (-α) : K)) :
    x α = y α := by
  have ex := (div_eq_iff (x (-α)).ne_zero).mp (hx.ratio _ h)
  have ey := (div_eq_iff (y (-α)).ne_zero).mp (hy.ratio _ h)
  rw [ex, ey, ← sub_one_mul, ← sub_one_mul] at he
  have hn := mul_left_cancel₀ (sub_ne_zero.mpr hr) he
  exact Units.ext (by rw [ex, ey, hn])

open Classical in
/-- The values for two lifts coincide if their differences agree at symmetric roots. -/
theorem tupleChi_eq (hS : IsGaloisRootSet ρ S) (hs : S ⊆ R) (hχ : IsChiDatum ρ R χ)
    (hr : ∀ α ∈ S, rootValue γ α ≠ 1) (hx : IsRootTuple ρ S γ x) (hy : IsRootTuple ρ S γ y)
    (he : ∀ α ∈ S, IsSymmetric ρ α →
      (x α : K) - (x (-α) : K) = (y α : K) - (y (-α) : K)) :
    tupleChi ρ S χ x = tupleChi ρ S χ y := by
  rw [← div_eq_one, tupleChi_div hS hs hχ hx hy]
  apply Finset.prod_eq_one
  intro O hO
  have h := out_mem hS hO
  by_cases ht : IsSymmetric ρ O.out
  · have hn : IsRootNorm ρ O.out 1 := by
      obtain ⟨τ, hτ⟩ := ht
      exact ⟨1, (rootFieldUnits ρ _).one_mem, τ, hτ, by simp⟩
    rw [ite_eq_left ht, eq_of_difference hx hy h (hr _ h) (he _ h ht), div_self', ite_eq_left hn]
  · rw [ite_eq_right ht]

open Classical in
/-- Only the symmetric coordinates need to realize the given `a`-data. -/
theorem deltaII_of_symmetric {RH : Finset X} (hS : IsGaloisRootSet ρ (R \ RH))
    (hγ : IsRationalPoint ρ γ) (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ)
    (hr : ∀ α ∈ R \ RH, rootValue γ α ≠ 1) (hx : IsRootTuple ρ (R \ RH) γ x)
    (he : ∀ α ∈ R \ RH, IsSymmetric ρ α → (x α : K) - (x (-α) : K) = a α) :
    deltaII ρ R RH a χ γ = (tupleChi ρ (R \ RH) χ x : ℂ) := by
  obtain ⟨y, hy, hd⟩ := exists_of_datum hS Finset.sdiff_subset hγ ha hr
  rw [deltaII_of_differences hS hχ hy hd,
    tupleChi_eq hS Finset.sdiff_subset hχ hr hy hx (fun α h ht => (hd α h).trans (he α h ht).symm)]

end IsRootTuple

open Classical in
/-- The complement of the endoscopic roots is Galois stable and closed under negation. -/
theorem isGaloisRootSet_sdiff {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
    {X : Type w} [AddCommGroup X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    {R RH : Finset X} (hR : IsGaloisRootSet ρ R)
    (hg : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ RH, ρ σ α ∈ RH)
    (hn : ∀ α ∈ RH, -α ∈ RH) : IsGaloisRootSet ρ (R \ RH) := by
  refine ⟨?_, ?_, fun h => hR.zero_not_mem (Finset.sdiff_subset h)⟩
  · intro σ α h
    obtain ⟨hr, hm⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨hR.galois_mem σ _ hr, fun h' =>
      hm (by simpa only [Representation.inv_self_apply] using hg σ⁻¹ _ h')⟩
  · intro α h
    obtain ⟨hr, hm⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨hR.neg_mem _ hr, fun h' => hm (by simpa using hn _ h')⟩

open Classical in
theorem comparisonRoots : ComparisonRootsStatement := by
  intro F K _ _ _ G H _ _ T U i j f hG hH hi hj hT hU γH a χ ρ R S γ ha hχ hr
  have hfin := roots_baseChange_finite hG i hT
  have hS : IsGaloisRootSet ρ S :=
    isGaloisRootSet_sdiff (rootFinset_isGaloisRootSet hG hi hT)
      (fun σ _ h => rootFinsetFrom_galois hfin σ h)
      (fun _ h => rootFinsetFrom_neg hfin (fun _ => neg_mem_roots_baseChange hG hi hT)
        (fun _ => neg_mem_roots_baseChange hH hj hU) h)
  have hγ : IsRationalPoint ρ γ := isRationalPoint_pointValues F K T (pointImage f.hom γH)
  refine ⟨IsRootTuple.exists_of_datum hS Finset.sdiff_subset hγ ha hr,
    fun _ _ hx hy => IsRootTuple.tupleChi_div hS Finset.sdiff_subset hχ hx hy,
    fun _ hx he => IsRootTuple.deltaII_of_symmetric hS hγ ha hχ hr hx he, ?_⟩
  intro x hx
  obtain ⟨b, hb, he, hd⟩ := IsRootTuple.extend_differences hS ha hx hr
  exact ⟨b, hb, he, hd, IsRootTuple.deltaII_of_differences hS hχ hx hd⟩

end Langlands.Endoscopy.Cover
