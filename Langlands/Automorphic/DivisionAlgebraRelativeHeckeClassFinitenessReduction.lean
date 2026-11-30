import Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessStatement
import Langlands.Automorphic.DivisionOutsideComponentsCommonLevelStatement
import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessReduction
import Langlands.Global.CompactQuotientFixedLevelFinitenessStatement
import Langlands.Global.CompactQuotientArchimedeanIsotypicStatement
import Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof

/-! # Finiteness of the relative Hecke class on a division algebra from three premises

The module proves the conditional reduction
`DivisionAlgebraRelativeHeckeClassFinitenessReductionStatement`: the finiteness of the Hecke
class of an irreducible summand `T₀` of `L²([G'])`, for the unit group `G'` of a central division
algebra (`DivisionAlgebraRelativeHeckeClassFinitenessStatement`, after Deligne–Kazhdan–Vignéras
1984, B.1.d–e), follows from

* a common open level for the irreducible summands of `L²([G'])` with prescribed spherical Hecke
  characters at the finite places outside `Ω` and prescribed archimedean type
  (`DivisionOutsideComponentsCommonLevelStatement`, DKV B.1.e, Corollary);
* the finiteness of the irreducible summands of fixed level and fixed archimedean type on a
  compact canonical quotient
  (`RestrictionSplitCentre.CompactQuotientFixedLevelFinitenessStatement`, after DKV
  Appendix 2);
* the isotypy of an irreducible summand of `L²([G])` under `G(F_∞)` when `[G]` is compact
  (`RestrictionSplitCentre.CompactQuotientArchimedeanIsotypicStatement`).

The compactness of `[G']` is the proved theorem `divisionAlgebraUnitsCompactQuotient`. The three
premises are stated in their modules and proved neither there nor here. See
`DivisionAlgebraRelativeHeckeClassFinitenessReduction.md`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.DiscreteHeckeIsolation

section InvariantSubspace

variable {M V : Type} [Group M] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : Representation ℂ M V) {W : Submodule ℂ V}

/-- The action of `M` on a `ρ`-invariant subspace `W`, by restriction of `ρ`. -/
def invariantSubspaceAction (hW : ∀ (g : M), ∀ x ∈ W, ρ g x ∈ W) : Representation ℂ M W where
  toFun g := (ρ g).restrict (fun x hx => hW g x hx)
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp

@[simp]
theorem invariantSubspaceAction_coe (hW : ∀ (g : M), ∀ x ∈ W, ρ g x ∈ W) (g : M) (x : W) :
    ((invariantSubspaceAction ρ hW g x : W) : V) = ρ g x :=
  rfl

/-- If `W` is an irreducible subrepresentation of `ρ`, the whole space `W` is an irreducible
subrepresentation of the restricted action `invariantSubspaceAction ρ`. -/
theorem isIrreducibleSubrepresentation_invariantSubspaceAction
    (hirr : Langlands.Analysis.IsIrreducibleSubrepresentation ρ W) :
    Langlands.Analysis.IsIrreducibleSubrepresentation
      (invariantSubspaceAction ρ hirr.2.2.1) ⊤ := by
  have hclosed := hirr.1
  have hmax := hirr.2.2.2
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hirr.2.1
  refine ⟨by simp, top_ne_bot, fun _ _ _ => Submodule.mem_top, ?_⟩
  intro U _ hUclosed hUinv
  have hmapclosed : IsClosed ((U.map W.subtype : Submodule ℂ V) : Set V) := by
    rw [Submodule.map_coe]
    exact hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ hUclosed
  have hmapinv : ∀ (g : M), ∀ x ∈ U.map W.subtype, ρ g x ∈ U.map W.subtype := by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨invariantSubspaceAction ρ hirr.2.2.1 g y, hUinv g y hy, rfl⟩
  have hle : U.map W.subtype ≤ W := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  rcases hmax _ hle hmapclosed hmapinv with h | h
  · left
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [h, Submodule.map_bot]
  · right
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [h, Submodule.map_top, Submodule.range_subtype]

/-- Irreducible subrepresentations do not change under composition with a surjective group
homomorphism. -/
theorem isIrreducibleSubrepresentation_comp_iff {N : Type} [Group N] (φ : N →* M)
    (hφ : Function.Surjective φ) :
    Langlands.Analysis.IsIrreducibleSubrepresentation (ρ.comp φ) W ↔
      Langlands.Analysis.IsIrreducibleSubrepresentation ρ W := by
  have key : ∀ U : Submodule ℂ V, (∀ (n : N), ∀ x ∈ U, ρ.comp φ n x ∈ U) ↔
      ∀ (m : M), ∀ x ∈ U, ρ m x ∈ U := by
    intro U
    constructor
    · intro h m x hx
      obtain ⟨n, rfl⟩ := hφ m
      exact h n x hx
    · intro h n x hx
      exact h (φ n) x hx
  unfold Langlands.Analysis.IsIrreducibleSubrepresentation
  simp only [key]

end InvariantSubspace

/-- A subspace has at most one spherical Hecke character at a finite place: the character is
determined by its eigenvalues on a nonzero fixed vector. -/
theorem hasSphericalHeckeCharacterOn_unique {F : Type} [Field F] [NumberField F]
    {p : Langlands.Global.FinitePlace F} {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (FiniteLocalGL F (r + 1) p) V} {W : Submodule ℂ V}
    {χ χ' : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ}
    (h : HasSphericalHeckeCharacterOn σ W χ) (h' : HasSphericalHeckeCharacterOn σ W χ') :
    χ = χ' := by
  obtain ⟨⟨x, hxW, hx0⟩, hχ⟩ := h
  refine AlgHom.ext fun a => ?_
  have e : χ a • x = χ' a • x := (hχ a x hxW).symm.trans (h'.2 a x hxW)
  exact smul_left_injective ℂ hx0 e

/-- **Finiteness of the relative Hecke class on a division algebra from three premises.** A
common open level for the summands of `L²([G'])` with prescribed components off `Ω`, the
finiteness of the irreducible summands of fixed level and archimedean type on a compact canonical
quotient, and the archimedean isotypy of an irreducible summand of `L²([G])` for compact `[G]`
together imply `DivisionAlgebraRelativeHeckeClassFinitenessStatement`. -/
def DivisionAlgebraRelativeHeckeClassFinitenessReductionStatement : Prop :=
  DivisionOutsideComponentsCommonLevelStatement →
    RestrictionSplitCentre.CompactQuotientFixedLevelFinitenessStatement →
    RestrictionSplitCentre.CompactQuotientArchimedeanIsotypicStatement →
    DivisionAlgebraRelativeHeckeClassFinitenessStatement

section HeckeClass

variable {E : Type} [Field E] [NumberField E] {r : ℕ}
  {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A]
  (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
  {Ω : Finset (Langlands.Global.FinitePlace E)}
  (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
    (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
  (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
    Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))

/-- A closed subspace of `L²([G'])` is an irreducible subrepresentation of
`divisionL2InfiniteAction hG' sInf` exactly when it is one for the right translations by the
points of `G'(E_∞)`. -/
theorem isIrreducibleSubrepresentation_divisionL2InfiniteAction_iff
    (W : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))) :
    Langlands.Analysis.IsIrreducibleSubrepresentation (divisionL2InfiniteAction hG' sInf) W ↔
      Langlands.Analysis.IsIrreducibleSubrepresentation
        ((RestrictionSplitCentre.canonicalL2RightAction E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter
          hG').comp
        (AdelicGroupPoints.ofInfinite E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))).toMonoidHom) W := by
  have key : ∀ U : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))),
      (∀ (g : InfiniteAdelicGL E (r + 1)), ∀ x ∈ U, divisionL2InfiniteAction hG' sInf g x ∈ U) ↔
        ∀ (g : InfiniteAdelicGroupPoints E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))), ∀ x ∈ U,
          ((RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter
            hG').comp
          (AdelicGroupPoints.ofInfinite E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))).toMonoidHom) g x ∈ U := by
    intro U
    constructor
    · intro h g x hx
      have e := LinearMap.congr_fun (divisionL2InfiniteAction_infiniteChart hG' sInf g) x
      have hx' := h (infiniteChart sInf g) x hx
      rw [e] at hx'
      exact hx'
    · intro h g x hx
      have e := LinearMap.congr_fun
        (divisionL2InfiniteAction_infiniteChart hG' sInf ((infiniteChart sInf).symm g)) x
      rw [MulEquiv.apply_symm_apply] at e
      rw [e]
      exact h ((infiniteChart sInf).symm g) x hx
  unfold Langlands.Analysis.IsIrreducibleSubrepresentation
  simp only [key]

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance divisionRelativeUnitsIsAffine {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance divisionRelativeUnitsSmooth {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

/-- Let `T` be in the Hecke class of `T₀` off `Ω` and let `W₀ ⊆ T₀` be a closed subspace, an
irreducible subrepresentation for the right translations by `G'(E_∞)`. Assuming that `T₀` is
isotypic under `G'(E_∞)` (`RestrictionSplitCentre.CompactQuotientArchimedeanIsotypicStatement`),
there is a linear isometry from `W₀` to `L²([G'])` with image in `T` intertwining the action of
`G'(E_∞)` on `W₀` with the right translations by `G'(E_∞)`. -/
theorem exists_intertwining_of_isInDivisionHeckeClass
    (hI : RestrictionSplitCentre.CompactQuotientArchimedeanIsotypicStatement)
    (hcompact : CompactSpace (RestrictionSplitCentre.CanonicalQuotient E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))
    {T₀ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))}
    (hT₀ : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
        centralSplitTorusCharacter hG') T₀)
    {W₀ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))}
    (hW₀T₀ : W₀ ≤ T₀)
    (hW₀irr : Langlands.Analysis.IsIrreducibleSubrepresentation
      ((RestrictionSplitCentre.canonicalL2RightAction E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter
          hG').comp
        (AdelicGroupPoints.ofInfinite E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))).toMonoidHom) W₀)
    {T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))}
    (hT : IsInDivisionHeckeClass hG' T₀ Ω s sInf T) :
    ∃ f : W₀ →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))),
      (∀ x : W₀, f x ∈ T) ∧
      ∀ (g : InfiniteAdelicGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
        (x : W₀),
        f (invariantSubspaceAction _ hW₀irr.2.2.1 g x) =
          RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
            (AdelicGroupPoints.ofInfinite E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) g) (f x) := by
  refine hT.2.elim fun W hW => ?_
  have hWT₀ := hW.1
  have hWirr := (isIrreducibleSubrepresentation_divisionL2InfiniteAction_iff hG' sInf W).mp hW.2.1
  refine hW.2.2.elim fun f hf => ?_
  refine (hI E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) hG' hcompact T₀ W₀ W hT₀
    hW₀T₀ hWT₀ hW₀irr hWirr).elim fun u hu => ?_
  refine ⟨f.comp u.toLinearIsometry, fun x => hf.1 (u x), fun g x => ?_⟩
  have h1 := hu g x (invariantSubspaceAction _ hW₀irr.2.2.1 g x) rfl
  have h2 := hf.2 (infiniteChart sInf g) (u x) (u (invariantSubspaceAction _ hW₀irr.2.2.1 g x))
    (h1.trans
      (LinearMap.congr_fun (divisionL2InfiniteAction_infiniteChart hG' sInf g) (u x)).symm)
  exact h2.trans
    (LinearMap.congr_fun (divisionL2InfiniteAction_infiniteChart hG' sInf g) (f (u x)))

-- The elaboration of the whole proof needs somewhat more than the default heartbeats.
set_option maxHeartbeats 400000 in
/-- The three premises of `DivisionAlgebraRelativeHeckeClassFinitenessReductionStatement` give
the finiteness of the relative Hecke class for fixed data `E, r, A, Ω, s, sInf, T₀` and a
Hilbert sum decomposition `P` of `L²([G'])`. -/
theorem finite_setOf_isInDivisionHeckeClass_of_premises
    (hL : DivisionOutsideComponentsCommonLevelStatement)
    (hF : RestrictionSplitCentre.CompactQuotientFixedLevelFinitenessStatement)
    (hI : RestrictionSplitCentre.CompactQuotientArchimedeanIsotypicStatement)
    (hcen : Algebra.IsCentral E A) (hrank : Module.finrank E A = (r + 1) ^ 2)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hΩ : ∀ v ∈ Ω, (∀ a : FiniteCompletion E v ⊗[E] A, a ≠ 0 → IsUnit a) ∨
      Nonempty (FiniteCompletion E v ⊗[E] A ≃ₐ[FiniteCompletion E v]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E v)))
    {T₀ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))}
    (hT₀ : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
        centralSplitTorusCharacter hG') T₀)
    {I : Type} (P : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
    (hP : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
        centralSplitTorusCharacter hG') (P i))
    (hHS : IsHilbertSum ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ)) :
    {i : I | IsInDivisionHeckeClass hG' T₀ Ω s sInf (P i)}.Finite := by
  by_cases hne : ∃ i₀, IsInDivisionHeckeClass hG' T₀ Ω s sInf (P i₀)
  swap
  · push Not at hne
    have : {i : I | IsInDivisionHeckeClass hG' T₀ Ω s sInf (P i)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr hne
    rw [this]
    exact Set.finite_empty
  refine hne.elim fun i₀ hi₀ => ?_
  refine hi₀.2.elim fun W₀ hW₀ => ?_
  have hW₀T₀ := hW₀.1
  have hW₀irr := (isIrreducibleSubrepresentation_divisionL2InfiniteAction_iff hG' sInf W₀).mp
    hW₀.2.1
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (by rw [hrank]; positivity)
  have := hcen
  have hcompact : CompactSpace (RestrictionSplitCentre.CanonicalQuotient E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) :=
    (divisionAlgebraUnitsCompactQuotient E A hdiv hG').2.1
  have : CompleteSpace W₀ := hW₀irr.1.completeSpace_coe
  let χ₀ : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
      (Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ) :=
    fun p hp => (hi₀.1 p hp).choose
  have hχ₀ : ∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ Ω),
      HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T₀ (χ₀ p hp) :=
    fun p hp => (hi₀.1 p hp).choose_spec.2
  refine (hL E r A hcen hrank hdiv hG' Ω hΩ s χ₀ W₀ (invariantSubspaceAction _ hW₀irr.2.2.1)
    (isIrreducibleSubrepresentation_invariantSubspaceAction _ hW₀irr)).elim fun L hL' => ?_
  have hfin := hF E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) hG' hcompact L hL'.1
    W₀ (invariantSubspaceAction _ hW₀irr.2.2.1)
    (isIrreducibleSubrepresentation_invariantSubspaceAction _ hW₀irr) I P hP hHS.OrthogonalFamily
  refine hfin.subset ?_
  intro i hi
  have hint := exists_intertwining_of_isInDivisionHeckeClass hG' s sInf hI hcompact hT₀ hW₀T₀
    hW₀irr hi
  have hχ : ∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ Ω),
      HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) (P i) (χ₀ p hp) := by
    intro p hp
    refine (hi.1 p hp).elim fun χ hχ => ?_
    have e : χ = χ₀ p hp := hasSphericalHeckeCharacterOn_unique hχ.2 (hχ₀ p hp)
    rw [← e]
    exact hχ.1
  exact ⟨hL'.2 (P i) (hP i) hχ hint, hint⟩

/-- **Finiteness of the relative Hecke class on a division algebra from three premises**: the
proof of `DivisionAlgebraRelativeHeckeClassFinitenessReductionStatement`. -/
theorem divisionAlgebraRelativeHeckeClassFinitenessReduction :
    DivisionAlgebraRelativeHeckeClassFinitenessReductionStatement := by
  intro hL hF hI E _ _ r A _ _ _ hcen hrank hdiv hG' Ω hΩ s sInf T₀ hT₀ _ I P hP hHS
  exact finite_setOf_isInDivisionHeckeClass_of_premises hG' s sInf hL hF hI hcen hrank hdiv hΩ
    hT₀ P hP hHS

end HeckeClass

end Langlands.Automorphic.DivisionHeckeClass
