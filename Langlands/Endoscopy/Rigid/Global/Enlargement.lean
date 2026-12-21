import Langlands.Endoscopy.Rigid.Global.Admissible

/-! # Enlarging a finite set of places to satisfy Conditions 3.3.1

Only the covering of a finite Galois group by the decomposition images
of the chosen lifts is required of the embeddings.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois IsDedekindDomain
open scoped nonZeroDivisors

universe u

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}

omit [NumberField F] in
/-- Any two primes over the same rational prime contain the same natural numbers. -/
theorem natCast_mem_of_same_under {v w : HeightOneSpectrum (𝓞 F)}
    (h : v.asIdeal.under ℤ = w.asIdeal.under ℤ) {n : ℕ} (hn : (n : 𝓞 F) ∈ v.asIdeal) :
    (n : 𝓞 F) ∈ w.asIdeal := by
  have hm : (n : ℤ) ∈ v.asIdeal.under ℤ := by simpa only [Ideal.mem_under, map_natCast] using hn
  rw [h, Ideal.mem_under, map_natCast] at hm
  exact hm

/-- A finite set lies in a finite full set containing the archimedean places. -/
theorem exists_full_superset {A : Set (Place F)} (ha : A.Finite) :
    ∃ S : Finset (Place F), A ⊆ ↑S ∧ FullFinitePart S ∧ ∀ v : InfinitePlace F, Sum.inl v ∈ S := by
  let B : Set (HeightOneSpectrum (𝓞 F)) := Sum.inr ⁻¹' A
  have hb : B.Finite := ha.preimage Sum.inr_injective.injOn
  let C (v : HeightOneSpectrum (𝓞 F)) :=
    {w : HeightOneSpectrum (𝓞 F) | v.asIdeal.under ℤ = w.asIdeal.under ℤ}
  have hc (v) : (C v).Finite := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
    exact (finite_setOf_natCast_mem (K := F) h0).subset fun _ hw =>
      natCast_mem_of_same_under hw (Ideal.absNorm_mem _)
  obtain ⟨S, hS⟩ := ((Set.finite_range (Sum.inl : InfinitePlace F → Place F)).union
    ((hb.biUnion (fun v _ => hc v)).image Sum.inr)).exists_finset
  have ha' (v : InfinitePlace F) : Sum.inl v ∈ S := (hS _).mpr (.inl ⟨v, rfl⟩)
  have hf (w : HeightOneSpectrum (𝓞 F)) : w ∈ finitePart S ↔ ∃ v ∈ B, w ∈ C v := by
    change Sum.inr w ∈ S ↔ _
    simp [hS]
  refine ⟨S, ?_, ?_, ha'⟩
  · rintro (v | w) hm
    · exact ha' v
    · exact (hf w).mpr ⟨w, hm, rfl⟩
  · intro v hv w he
    obtain ⟨t, ht, ht'⟩ := (hf v).mp hv
    exact (hf w).mpr ⟨t, ht, Eq.trans ht' he⟩

omit [NumberField F] in
private theorem class_support (E : Type u) [Field E] [NumberField E] [Algebra F E] :
    ∃ A : Set (Place F), A.Finite ∧ ∀ S : Finset (Place F), A ⊆ ↑S → ClassRepresentatives E S := by
  choose I hI using (ClassGroup.mk0_surjective (R := 𝓞 E))
  let T (c : ClassGroup (𝓞 E)) := {w : HeightOneSpectrum (𝓞 E) | w.asIdeal ∣ (I c : Ideal (𝓞 E))}
  have ht (c) : (T c).Finite := Ideal.finite_factors (nonZeroDivisors.ne_zero (I c).property)
  refine ⟨(fun w : HeightOneSpectrum (𝓞 E) => Sum.inr (w.under (𝓞 F))) '' (⋃ c, T c),
    (Set.finite_iUnion ht).image _, ?_⟩
  intro S hs c
  refine ⟨I c, hI c, fun w hw => mem_finitePlacesAbove_iff_under.mpr ?_⟩
  exact hs ⟨w, Set.mem_iUnion.mpr ⟨c, Ideal.dvd_iff_le.mpr hw⟩, rfl⟩

namespace Index

variable (ι) (i : Index F)

private theorem ramification_support : ∃ A : Set (Place F), A.Finite ∧
    ∀ S : Finset (Place F), A ⊆ ↑S → IsUnramifiedOutside (finitePart S) i.field := by
  refine ⟨_, (finite_setOf_ramificationIdx_ne_one F i.field).image
    (fun w => Sum.inr (w.under (𝓞 F))), ?_⟩
  intro S hs
  apply isUnramifiedOutside_of_ramificationIdx_eq_one
  intro v hv w hw
  by_contra he
  exact hv (hs ⟨w, he, congrArg Sum.inr (liesOver_iff_eq_under.mp hw).symm⟩)

private theorem stabilizer_support : ∃ A : Set (Place F), A.Finite ∧
    ∀ S : Finset (Place F), A ⊆ ↑S → (i.withPlaces S).RealizesStabilizers ι := by
  let st (p : Σ v, i.Above ι v) := MulAction.stabilizer i.level.Quot p.2
  let t (H : Set.range st) := H.property.choose
  refine ⟨Set.range (fun H => (t H).1), Set.finite_range _, ?_⟩
  intro S hs v w
  let H : Set.range st := ⟨st ⟨v, w⟩, ⟨⟨v, w⟩, rfl⟩⟩
  exact ⟨(t H).1, hs ⟨H, rfl⟩, (t H).2, H.property.choose_spec.symm⟩

variable {ι i}

/-- With the lifts fixed, the only obstruction to enlarging the set of
places is failure to cover the finite quotient by decomposition images. -/
theorem exists_admissible_enlargement (h : ∀ σ : i.level.Quot, ∃ v, σ ∈ (i.incl ι v).range) :
    ∃ S, i.places ⊆ S ∧ (i.withPlaces S).Admissible ι := by
  choose place hp using h
  obtain ⟨A, ha, hr⟩ := ramification_support i
  obtain ⟨B, hb, hc⟩ := class_support (F := F) i.field
  obtain ⟨C, hd, hst⟩ := stabilizer_support ι i
  have hn := (finite_setOf_natCast_mem (K := F) i.level.order.ne_zero).image
    (Sum.inr : HeightOneSpectrum (𝓞 F) → Place F)
  obtain ⟨S, hs, hf, hi⟩ := exists_full_superset (i.places.finite_toSet.union (hn.union
    (ha.union (hb.union (hd.union (Set.finite_range place))))))
  simp only [Set.union_subset_iff] at hs
  obtain ⟨hs₀, hs₁, hs₂, hs₃, hs₄, hs₅⟩ := hs
  exact ⟨S, hs₀, hf, fun v hv => hs₁ ⟨v, hv, rfl⟩, hi, hr S hs₂, hc S hs₃, hst S hs₄,
    fun σ => ⟨place σ, hs₅ ⟨σ, rfl⟩, hp σ⟩⟩

end Index

/-- Each finite Galois quotient is covered by the images of the decomposition
homomorphisms attached to the chosen embeddings. -/
def CoversQuotients (ι : PlaceEmbeddings F (AlgebraicClosure F)) : Prop :=
  ∀ (i : Index F) (σ : i.level.Quot), ∃ v, σ ∈ (i.incl ι v).range

theorem Tower.Admissible.coversQuotients {T : Tower F} (h : T.Admissible ι) : CoversQuotients ι := by
  intro i σ
  obtain ⟨n, hn⟩ := T.covers i
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective σ
  obtain ⟨v, _, τ, hτ⟩ := (h n).2.2.2.2.2.2 (QuotientGroup.mk γ)
  refine ⟨v, quotMap (Index.atPlace_le ι hn v) τ, ?_⟩
  rw [← Index.quotMap_incl ι hn v τ, hτ]
  rfl

end Langlands.Endoscopy.Rigid.Global
