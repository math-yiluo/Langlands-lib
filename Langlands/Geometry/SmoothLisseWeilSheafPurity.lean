import Langlands.Geometry.EtaleSmoothProperPurityInputs

/-!
# Purity for lisse Weil sheaves on smooth proper schemes of arbitrary dimension

The package theorem `AlgebraicGeometry.WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse` says:
for `X` proper over a finite field `k₀` and smooth of pure relative dimension `d`, and `F` a lisse
Weil sheaf on `X`, punctually `ι`-pure of weight `w`, the Frobenius module `Hⁱ(X ⊗ k̄, F)` is
`ι`-pure of weight `w + i`. This module removes the hypothesis of pure relative dimension and
proves `SmoothLisseWeilSheafPurityStatement` (module
`Langlands.Geometry.EtaleSmoothProperPurityInputs`).

The relative dimension of a smooth morphism is locally constant, so `X` is the disjoint union of
the finitely many open and closed loci `dimLocus g n` where `g : X ⟶ Spec k₀` is smooth of
relative dimension `n`. The proof is an induction on the largest relative dimension `m`: the
open–closed exact sequence `H_c^r(U, F|_U) ⟶ H_c^r(X, F) ⟶ H_c^r(Z, F|_Z)` for
`U = dimLocus g m` and its complement `Z` shows that an eigenvalue of the Frobenius on
`H_c^r(X, F)` is one on `H_c^r(U, F|_U)` or on `H_c^r(Z, F|_Z)`. All three schemes are proper over
`k₀`, so compactly supported and ordinary cohomology agree; the package theorem applies to `U`
and the induction hypothesis to `Z`.

## Main statements

In the namespace `Langlands.Geometry.SmoothLisseWeilSheafPurity`:

- `isClosed_dimLocus`, `exists_dimLocus_eq_bot`: the loci of fixed relative dimension are closed,
  and only finitely many are nonempty;
- `isPureOfWeightOver_compactlySupportedCohomology_of_openClosed`: purity of `H_c^r` through the
  open–closed sequence.

In the namespace `Langlands.Geometry.EtaleSmoothProperPurity`:

- `smoothLisseWeilSheafPurity`: the statement `SmoothLisseWeilSheafPurityStatement`.
-/

noncomputable section

namespace Langlands.Geometry.SmoothLisseWeilSheafPurity

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section Locus

variable {k : Type u} [Field k] {X : Scheme.{u}} (g : X ⟶ Spec (.of k))

/-- The open subset of `X` of the points near which `g` is smooth of relative dimension `n`. -/
def dimLocus (n : ℕ) : X.Opens :=
  ⨆ V : {V : X.Opens // SmoothOfRelativeDimension n (V.ι ≫ g)}, V.1

theorem mem_dimLocus {n : ℕ} {x : X} :
    x ∈ dimLocus g n ↔ ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ g) := by
  rw [dimLocus, TopologicalSpace.Opens.mem_iSup]
  constructor
  · rintro ⟨⟨V, hV⟩, hx⟩
    exact ⟨V, hx, hV⟩
  · rintro ⟨V, hx, hV⟩
    exact ⟨⟨V, hV⟩, hx⟩

/-- Smoothness of relative dimension `n` passes to smaller opens. -/
theorem smoothOfRelativeDimension_of_le {W W' : X.Opens} (h : W ≤ W') {n : ℕ}
    (hW' : SmoothOfRelativeDimension n (W'.ι ≫ g)) : SmoothOfRelativeDimension n (W.ι ≫ g) := by
  rw [← X.homOfLE_ι h, Category.assoc]
  have := hW'
  have : SmoothOfRelativeDimension (0 + n) (X.homOfLE h ≫ W'.ι ≫ g) := inferInstance
  simpa using this

/-- The loci of different relative dimensions are disjoint. -/
theorem eq_of_mem_dimLocus {x : X} {m n : ℕ} (hm : x ∈ dimLocus g m) (hn : x ∈ dimLocus g n) :
    m = n := by
  obtain ⟨V, hxV, hV⟩ := (mem_dimLocus g).mp hm
  obtain ⟨V', hxV', hV'⟩ := (mem_dimLocus g).mp hn
  have : Nonempty (V ⊓ V' : X.Opens) := ⟨⟨x, hxV, hxV'⟩⟩
  exact SmoothOfRelativeDimension.eq_of_field _ (smoothOfRelativeDimension_of_le g inf_le_left hV)
    (smoothOfRelativeDimension_of_le g inf_le_right hV')

/-- For `g` smooth, every point lies in the locus of some relative dimension. -/
theorem exists_mem_dimLocus [Smooth g] (x : X) : ∃ n, x ∈ dimLocus g n := by
  obtain ⟨U, V, -, -, hx, e, d, hd⟩ := Smooth.exists_smoothOfRelativeDimension_resLE g x
  refine ⟨d, (mem_dimLocus g).mpr ⟨V, hx, ?_⟩⟩
  rw [← Scheme.Hom.resLE_comp_ι g e]
  have : SmoothOfRelativeDimension (d + 0) (g.resLE U V e ≫ U.ι) := inferInstance
  simpa using this

/-- On the locus of relative dimension `n`, `g` is smooth of relative dimension `n`. -/
theorem smoothOfRelativeDimension_dimLocus (n : ℕ) :
    SmoothOfRelativeDimension n ((dimLocus g n).ι ≫ g) := by
  refine smoothOfRelativeDimension_of_forall_exists_mem _ n fun y => ?_
  obtain ⟨V, hyV, hV⟩ := (mem_dimLocus g).mp y.2
  refine ⟨(dimLocus g n).ι ⁻¹ᵁ V, ?_, ?_⟩
  · exact hyV
  have : IsOpenImmersion ((dimLocus g n).ι.resLE V ((dimLocus g n).ι ⁻¹ᵁ V) le_rfl) := by
    delta Scheme.Hom.resLE; infer_instance
  rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι (dimLocus g n).ι (le_refl _),
    Category.assoc]
  have : SmoothOfRelativeDimension (0 + n)
      ((dimLocus g n).ι.resLE V ((dimLocus g n).ι ⁻¹ᵁ V) le_rfl ≫ V.ι ≫ g) := inferInstance
  simpa using this

/-- For `g` smooth, the locus of relative dimension `n` is closed. -/
theorem isClosed_dimLocus [Smooth g] (n : ℕ) : IsClosed (dimLocus g n : Set X) := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨m, hm⟩ := exists_mem_dimLocus g x
  refine ⟨dimLocus g m, fun y hy hyn => ?_, (dimLocus g m).isOpen, hm⟩
  obtain rfl := eq_of_mem_dimLocus g hy hyn
  exact hx hm

/-- For `g` smooth and `X` quasi-compact, only finitely many relative dimensions occur. -/
theorem exists_dimLocus_eq_bot [Smooth g] [CompactSpace X] :
    ∃ m : ℕ, ∀ n, m < n → dimLocus g n = ⊥ := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun n => (dimLocus g n : Set X))
    (fun n => (dimLocus g n).isOpen)
    (fun x _ => Set.mem_iUnion.mpr (exists_mem_dimLocus g x))
  refine ⟨t.sup id, fun n hn => ?_⟩
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨n', hn't, hxn'⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  obtain rfl := eq_of_mem_dimLocus g hx hxn'
  exact absurd (Finset.le_sup (f := id) hn't) (not_le.mpr hn)

/-- If every point lies in the locus of relative dimension `n`, then `g` is smooth of relative
dimension `n`. -/
theorem smoothOfRelativeDimension_of_forall_mem {n : ℕ} (h : ∀ x, x ∈ dimLocus g n) :
    SmoothOfRelativeDimension n g :=
  smoothOfRelativeDimension_of_forall_exists_mem g n fun x => (mem_dimLocus g).mp (h x)

/-- The locus of relative dimension `n` of `f ≫ g`, for an open immersion `f`, maps into the locus
of relative dimension `n` of `g`. -/
theorem mem_dimLocus_of_comp {Z : Scheme.{u}} (f : Z ⟶ X) [IsOpenImmersion f] {n : ℕ} {z : Z}
    (hz : z ∈ dimLocus (f ≫ g) n) : f z ∈ dimLocus g n := by
  obtain ⟨V, hzV, hV⟩ := (mem_dimLocus _).mp hz
  refine (mem_dimLocus g).mpr ⟨f ''ᵁ V, ⟨z, hzV, rfl⟩, ?_⟩
  have h : (f ''ᵁ V).ι ≫ g = (f.isoImage V).inv ≫ V.ι ≫ f ≫ g := by simp
  rw [h]
  have : SmoothOfRelativeDimension (0 + n) ((f.isoImage V).inv ≫ V.ι ≫ f ≫ g) := inferInstance
  simpa using this

end Locus

section OpenClosed

variable {k₀ : Type u} [Field k₀] [Finite k₀] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k₀ ≠ ℓ)]

/-- **Purity through the open–closed sequence.** Let `j : U ⟶ X` be a quasi-compact open immersion
with closed complement `i : Z ⟶ X`. If `H_c^r(U ⊗ k̄, G|_U)` and `H_c^r(Z ⊗ k̄, G|_Z)` are pure of
weight `w`, so is `H_c^r(X ⊗ k̄, G)`: an eigenvalue of the Frobenius in the middle of the exact
sequence `H_c^r(U, G|_U) ⟶ H_c^r(X, G) ⟶ H_c^r(Z, G|_Z)` is one in an outer term. -/
theorem isPureOfWeightOver_compactlySupportedCohomology_of_openClosed {X U Z : Scheme.{u}}
    [X.Over (Spec (.of k₀))] [IsSeparated (X ↘ Spec (.of k₀))]
    [LocallyOfFiniteType (X ↘ Spec (.of k₀))] [QuasiCompact (X ↘ Spec (.of k₀))]
    [U.Over (Spec (.of k₀))] [IsSeparated (U ↘ Spec (.of k₀))]
    [LocallyOfFiniteType (U ↘ Spec (.of k₀))] [QuasiCompact (U ↘ Spec (.of k₀))]
    [Z.Over (Spec (.of k₀))] [IsSeparated (Z ↘ Spec (.of k₀))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k₀))] [QuasiCompact (Z ↘ Spec (.of k₀))]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k₀))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k₀))]
    (hij : IsCompl (Set.range j.base) (Set.range i.base)) (G : WeilSheaf k₀ ℓ X) (r : ℤ)
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}
    (hU : (((WeilSheaf.upperStar j).obj G).compactlySupportedCohomology r).IsPureOfWeightOver
      k₀ ι w)
    (hZ : (((WeilSheaf.upperStar i).obj G).compactlySupportedCohomology r).IsPureOfWeightOver
      k₀ ι w) :
    (G.compactlySupportedCohomology r).IsPureOfWeightOver k₀ ι w := by
  obtain ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := WeilComplex.exists_distTriang_derivedLowerShriek_openClosed
    j i hij (X ↘ Spec (.of k₀)) (WeilSheaf.toComplex.obj G)
  let E₁ := WeilComplex.cohomologyEquivOfIso (e₁ ≪≫
    (WeilComplex.derivedLowerShriekCongr (comp_over j _)).app _ ≪≫
    (WeilComplex.derivedLowerShriek k₀ ℓ (U ↘ Spec (.of k₀))).mapIso
      (WeilComplex.upperStarToComplexIso j G)) r
  let E₃ := WeilComplex.cohomologyEquivOfIso (e₃ ≪≫
    (WeilComplex.derivedLowerShriekCongr (comp_over i _)).app _ ≪≫
    (WeilComplex.derivedLowerShriek k₀ ℓ (Z ↘ Spec (.of k₀))).mapIso
      (WeilComplex.upperStarToComplexIso i G)) r
  let E₂ := WeilComplex.cohomologyEquivOfIso e₂ r
  intro α hα
  rcases FrobeniusModule.hasEigenvalue_of_exact (WeilComplex.cohomologyMap T.mor₁ r)
      (WeilComplex.cohomologyMap T.mor₂ r) (WeilComplex.cohomologyMap_frobenius _ _)
      (WeilComplex.cohomologyMap_frobenius _ _) (WeilComplex.exact_cohomologyMap T r hT)
      (E₂.symm.hasEigenvalue hα) with h | h
  · exact hU α (E₁.hasEigenvalue h)
  · exact hZ α (E₃.hasEigenvalue h)

/-- Purity of `Hʳ(X ⊗ k̄, F)` for a smooth proper `k₀`-scheme `X` whose relative dimensions are
at most `m`, by induction on `m`: split off the open and closed locus of relative dimension `m`,
on which the package's purity theorem applies, and use the induction hypothesis on its
complement. -/
theorem isPureOfWeightOver_cohomology_of_dimLocus_eq_bot (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ)
    (m : ℕ) :
    ∀ (X : Scheme.{u}) [X.Over (Spec (.of k₀))] [IsProper (X ↘ Spec (.of k₀))]
      [Smooth (X ↘ Spec (.of k₀))],
      (∀ n, m < n → dimLocus (X ↘ Spec (.of k₀)) n = ⊥) →
      ∀ F : WeilSheaf k₀ ℓ X, F.IsLisse → F.IsPunctuallyPureOfWeight ι w →
      ∀ r : ℤ, (F.cohomology r).IsPureOfWeightOver k₀ ι (w + r) := by
  induction m with
  | zero =>
    intro X _ _ _ hX F hF hw r
    have : SmoothOfRelativeDimension 0 (X ↘ Spec (.of k₀)) := by
      refine smoothOfRelativeDimension_of_forall_mem _ fun x => ?_
      obtain ⟨n, hn⟩ := exists_mem_dimLocus (X ↘ Spec (.of k₀)) x
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact hn
      · rw [hX n hpos] at hn
        exact absurd hn (by simp)
    exact WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse 0 hF hw r
  | succ m ih =>
    intro X _ _ _ hX F hF hw r
    set g := X ↘ Spec (.of k₀) with hg
    let U := dimLocus g (m + 1)
    have hUc : IsClosed (U : Set X) := isClosed_dimLocus g _
    let Zo : X.Opens := ⟨(U : Set X)ᶜ, hUc.isOpen_compl⟩
    have : IsClosedImmersion U.ι :=
      IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hUc)
    have : IsClosedImmersion Zo.ι :=
      IsClosedImmersion.of_isPreimmersion _ (by
        rw [Scheme.Opens.range_ι]; exact U.isOpen.isClosed_compl)
    let : U.toScheme.Over (Spec (.of k₀)) := ⟨U.ι ≫ g⟩
    let : Zo.toScheme.Over (Spec (.of k₀)) := ⟨Zo.ι ≫ g⟩
    have : U.ι.IsOver (Spec (.of k₀)) := ⟨rfl⟩
    have : Zo.ι.IsOver (Spec (.of k₀)) := ⟨rfl⟩
    have : IsProper (U.toScheme ↘ Spec (.of k₀)) := by
      change IsProper (U.ι ≫ g); infer_instance
    have : IsProper (Zo.toScheme ↘ Spec (.of k₀)) := by
      change IsProper (Zo.ι ≫ g); infer_instance
    have : Smooth (Zo.toScheme ↘ Spec (.of k₀)) := by
      change Smooth (Zo.ι ≫ g); infer_instance
    have : SmoothOfRelativeDimension (m + 1) (U.toScheme ↘ Spec (.of k₀)) :=
      smoothOfRelativeDimension_dimLocus g (m + 1)
    have hZbot : ∀ n, m < n → dimLocus (Zo.toScheme ↘ Spec (.of k₀)) n = ⊥ := by
      intro n hn
      refine eq_bot_iff.mpr fun z hz => ?_
      have hz' := mem_dimLocus_of_comp g Zo.ι (n := n) hz
      rcases Nat.lt_or_ge (m + 1) n with h | h
      · rw [hX n h] at hz'
        exact absurd hz' (by simp)
      · obtain rfl : n = m + 1 := le_antisymm h hn
        exact z.2 hz'
    have hU := WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse (m + 1) (hF.upperStar U.ι)
      (hw.upperStar U.ι) r
    have hZ := ih Zo hZbot _ (hF.upperStar Zo.ι) (hw.upperStar Zo.ι) r
    obtain ⟨eX⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology k₀ ℓ X F r
    obtain ⟨eU⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology k₀ ℓ U
      ((WeilSheaf.upperStar U.ι).obj F) r
    obtain ⟨eZ⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology k₀ ℓ Zo
      ((WeilSheaf.upperStar Zo.ι).obj F) r
    have hij : IsCompl (Set.range U.ι.base) (Set.range Zo.ι.base) := by
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      exact isCompl_compl
    exact FrobeniusModule.IsPureOfWeight.of_equiv eX.symm
      (isPureOfWeightOver_compactlySupportedCohomology_of_openClosed U.ι Zo.ι hij F r
        (FrobeniusModule.IsPureOfWeight.of_equiv eU hU)
        (FrobeniusModule.IsPureOfWeight.of_equiv eZ hZ))

end OpenClosed

end Langlands.Geometry.SmoothLisseWeilSheafPurity

namespace Langlands.Geometry.EtaleSmoothProperPurity

open _root_.AlgebraicGeometry Langlands.Geometry.SmoothLisseWeilSheafPurity

/-- **Purity for lisse Weil sheaves on smooth proper schemes.** For `X` smooth and proper over a
finite field `k₀` and `F` a lisse Weil sheaf on `X`, punctually `ι`-pure of weight `w`,
`Hⁱ(X ⊗ k̄, F)` is `ι`-pure of weight `w + i`, without a hypothesis of pure relative dimension. -/
theorem smoothLisseWeilSheafPurity : SmoothLisseWeilSheafPurityStatement.{u} := by
  intro k₀ _ _ ℓ _ _ X _ _ _ F hF ι w hw i
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k₀))
  obtain ⟨m, hm⟩ := exists_dimLocus_eq_bot (X ↘ Spec (.of k₀))
  exact isPureOfWeightOver_cohomology_of_dimLocus_eq_bot ι w m X hm F hF hw i

end Langlands.Geometry.EtaleSmoothProperPurity
