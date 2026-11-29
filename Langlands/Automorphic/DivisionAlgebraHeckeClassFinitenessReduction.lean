import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement
import Langlands.Automorphic.DivisionHeckeClassCommonLevelStatement
import Langlands.Global.CompactQuotientFixedLevelFinitenessStatement
import Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicStatement
import Langlands.Global.DivisionAlgebraUnitsCompactQuotientStatement

/-! # Finiteness of the Hecke class on a division algebra from four premises

The module proves the conditional reduction `DivisionAlgebraHeckeClassFinitenessReductionStatement`:
the finiteness of the Hecke class of a cuspidal representation of `GL_n` on a central division
algebra (`DivisionAlgebraHeckeClassFinitenessStatement`, Deligne–Kazhdan–Vignéras 1984, B.1.e,
Corollary) follows from

* the compactness of the canonical quotient of the unit group of a central division algebra
  (`Langlands.Global.DivisionAlgebraUnitsCompactQuotientStatement`);
* a common open level for the members of the Hecke class
  (`DivisionHeckeClassCommonLevelStatement`, adapted from DKV B.1.d–e);
* the finiteness of the irreducible summands of fixed level and fixed archimedean type on a
  compact canonical quotient
  (`RestrictionSplitCentre.CompactQuotientFixedLevelFinitenessStatement`, after DKV
  Appendix 2);
* the isotypy of the `L²` closure `V_S` of a cuspidal representation under `GL_n(E_∞)`
  (`CuspidalRealizationArchimedeanIsotypicStatement`).

The four premises are stated in their modules and proved neither there nor here. See
`DivisionAlgebraHeckeClassFinitenessReduction.md`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.DiscreteHeckeIsolation

local instance divisionReductionGeneralLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance divisionReductionGeneralLinearLocallyOfFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

section Transport

variable {E : Type} [Field E] [NumberField E] {r : ℕ} {M : Type} [Group M]
  (χ : M ≃* InfiniteAdelicGL E (r + 1))
  {W : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E))))}
  (hW : ∀ (g : InfiniteAdelicGL E (r + 1)), ∀ x ∈ W, canonicalL2InfiniteAction E r g x ∈ W)

/-- The action of a group `M` on an invariant subspace `W` of `L²([GL_{r+1}])`, obtained from the
action of `GL_{r+1}(E_∞)` (`canonicalL2InfiniteAction E r`) through a group isomorphism
`χ : M ≃* GL_{r+1}(E_∞)`. -/
def transportedInfiniteAction : Representation ℂ M W where
  toFun g := (canonicalL2InfiniteAction E r (χ g)).restrict (fun x hx => hW (χ g) x hx)
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp

@[simp]
theorem transportedInfiniteAction_coe (g : M) (x : W) :
    ((transportedInfiniteAction χ hW g x : W) :
        Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
          (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))) =
      canonicalL2InfiniteAction E r (χ g) x :=
  rfl

set_option maxRecDepth 8000 in
/-- If `W` is an irreducible subrepresentation of `canonicalL2InfiniteAction E r`, the whole
space `W` is an irreducible subrepresentation of the transported action. -/
theorem isIrreducibleSubrepresentation_transportedInfiniteAction
    (hirr : Langlands.Analysis.IsIrreducibleSubrepresentation (canonicalL2InfiniteAction E r) W) :
    Langlands.Analysis.IsIrreducibleSubrepresentation
      (transportedInfiniteAction χ hirr.2.2.1) ⊤ := by
  have hclosed := hirr.1
  have hmax := hirr.2.2.2
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hirr.2.1
  refine ⟨by simp, top_ne_bot, fun _ _ _ => Submodule.mem_top, ?_⟩
  intro V _ hVclosed hVinv
  have hmapclosed : IsClosed ((V.map W.subtype : Submodule ℂ _) :
      Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E))))) := by
    rw [Submodule.map_coe]
    exact hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ hVclosed
  have hmapinv : ∀ (g : InfiniteAdelicGL E (r + 1)), ∀ x ∈ V.map W.subtype,
      canonicalL2InfiniteAction E r g x ∈ V.map W.subtype := by
    rintro g _ ⟨y, hy, rfl⟩
    refine ⟨transportedInfiniteAction χ hirr.2.2.1 (χ.symm g) y, hVinv _ y hy, ?_⟩
    simp
  have hle : V.map W.subtype ≤ W := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  rcases hmax _ hle hmapclosed hmapinv with h | h
  · left
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [h, Submodule.map_bot]
  · right
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [h, Submodule.map_top, Submodule.range_subtype]

end Transport

/-- **Finiteness of the Hecke class on a division algebra from four premises.** The
compactness of the canonical quotient of the units of a central division algebra, a common open
level for the Hecke class, the finiteness of the irreducible summands of fixed level and
archimedean type on a compact canonical quotient, and the isotypy of `V_S` under
`GL_{r+1}(E_∞)` together imply `DivisionAlgebraHeckeClassFinitenessStatement`. -/
def DivisionAlgebraHeckeClassFinitenessReductionStatement : Prop :=
  DivisionAlgebraUnitsCompactQuotientStatement →
    DivisionHeckeClassCommonLevelStatement →
    RestrictionSplitCentre.CompactQuotientFixedLevelFinitenessStatement →
    CuspidalRealizationArchimedeanIsotypicStatement →
    DivisionAlgebraHeckeClassFinitenessStatement

section HeckeClass

variable {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)] {r : ℕ}
  {S : CuspidalOperatorRealization E r} {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A]
  (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
  {Ω : Finset (Langlands.Global.FinitePlace E)}
  (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
    (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
  (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
    Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))


omit [CompactSpace (AdeleQuotient E)] in
/-- The restriction of the right regular representation of `G'(𝔸_E)` to `GL_{r+1}(E_∞)` through
the archimedean chart `sInf`, evaluated at the image of a point `g` of `G'(E_∞)` under the chart,
is the right translation by `g`. -/
theorem divisionL2InfiniteAction_infiniteChart
    (g : InfiniteAdelicGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) :
    divisionL2InfiniteAction hG' sInf (infiniteChart sInf g) =
      RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
        (AdelicGroupPoints.ofInfinite E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) g) := by
  simp only [divisionL2InfiniteAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  rfl

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance divisionReductionUnitsIsAffine {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance divisionReductionUnitsSmooth {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

/-- Let `T` be in the Hecke class of `S` off `Ω` and let `W₀ ⊆ V_S` be a closed
`GL_{r+1}(E_∞)`-invariant subspace without closed invariant subspaces other than `0` and `W₀`.
Assuming that `V_S` is isotypic under `GL_{r+1}(E_∞)`
(`CuspidalRealizationArchimedeanIsotypicStatement`), there is a linear isometry from `W₀` to
`L²([G'])` with image in `T` intertwining the action of `G'(E_∞)` on `W₀` transported through the
archimedean chart (`transportedInfiniteAction (infiniteChart sInf)`) with the right translations
by `G'(E_∞)`. -/
theorem exists_intertwining_of_isInHeckeClass
    (hI : CuspidalRealizationArchimedeanIsotypicStatement)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    {W₀ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E))))}
    (hW₀S : W₀ ≤ cuspidalRealizationClosure E r S)
    (hW₀irr : Langlands.Analysis.IsIrreducibleSubrepresentation (canonicalL2InfiniteAction E r) W₀)
    {T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))}
    (hT : IsInHeckeClass hG' S Ω s sInf T) :
    ∃ f : W₀ →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))),
      (∀ x : W₀, f x ∈ T) ∧
      ∀ (g : InfiniteAdelicGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
        (x : W₀),
        f (transportedInfiniteAction (infiniteChart sInf) hW₀irr.2.2.1 g x) =
          RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
            (AdelicGroupPoints.ofInfinite E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) g) (f x) := by
  obtain ⟨-, W, hWS, hWirr, f, hfT, hfint⟩ := hT
  obtain ⟨u, hu⟩ := hI E r S hS W₀ W hW₀S hWS hW₀irr hWirr
  refine ⟨f.comp u.toLinearIsometry, fun x => ?_, fun g x => ?_⟩
  · exact hfT (u x)
  have h1 := hu (infiniteChart sInf g) x
    (transportedInfiniteAction (infiniteChart sInf) hW₀irr.2.2.1 g x)
    (transportedInfiniteAction_coe _ _ g x)
  have h2 := hfint (infiniteChart sInf g) (u x)
    (u (transportedInfiniteAction (infiniteChart sInf) hW₀irr.2.2.1 g x)) h1
  have h3 := h2.trans
    (LinearMap.congr_fun (divisionL2InfiniteAction_infiniteChart hG' sInf g) (f (u x)))
  exact h3

/-- The four premises of `DivisionAlgebraHeckeClassFinitenessReductionStatement` give the
finiteness of the Hecke class for fixed data `E, r, S, A, Ω, s, sInf` and a Hilbert sum
decomposition `P` of `L²([G'])`. -/
theorem finite_setOf_isInHeckeClass_of_premises
    (hC : DivisionAlgebraUnitsCompactQuotientStatement)
    (hL : DivisionHeckeClassCommonLevelStatement)
    (hF : RestrictionSplitCentre.CompactQuotientFixedLevelFinitenessStatement)
    (hI : CuspidalRealizationArchimedeanIsotypicStatement)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S) (hcen : Algebra.IsCentral E A)
    (hrank : Module.finrank E A = (r + 1) ^ 2) (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hΩ : ∀ v ∈ Ω, (∀ a : FiniteCompletion E v ⊗[E] A, a ≠ 0 → IsUnit a) ∨
      Nonempty (FiniteCompletion E v ⊗[E] A ≃ₐ[FiniteCompletion E v]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E v)))
    {I : Type} (P : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
    (hP : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
        centralSplitTorusCharacter hG') (P i))
    (hHS : IsHilbertSum ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ)) :
    {i : I | IsInHeckeClass hG' S Ω s sInf (P i)}.Finite := by
  by_cases hne : ∃ i₀, IsInHeckeClass hG' S Ω s sInf (P i₀)
  swap
  · push Not at hne
    have : {i : I | IsInHeckeClass hG' S Ω s sInf (P i)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr hne
    rw [this]
    exact Set.finite_empty
  refine hne.elim fun i₀ hi₀ => ?_
  refine hi₀.2.elim fun W₀ hW₀ => ?_
  have hW₀S := hW₀.1
  have hW₀irr := hW₀.2.1
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (by rw [hrank]; positivity)
  have := hcen
  have hcompact : CompactSpace (RestrictionSplitCentre.CanonicalQuotient E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) :=
    (hC E A hdiv hG').2.1
  refine (hL E r S hS A hcen hrank hdiv hG' Ω hΩ s sInf).elim fun L hL' => ?_
  have : CompleteSpace W₀ := hW₀irr.1.completeSpace_coe
  have hfin := hF E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) hG' hcompact L hL'.1
    W₀ (transportedInfiniteAction (infiniteChart sInf) hW₀irr.2.2.1)
    (isIrreducibleSubrepresentation_transportedInfiniteAction (infiniteChart sInf) hW₀irr)
    I P hP hHS.OrthogonalFamily
  refine hfin.subset ?_
  intro i hi
  exact ⟨hL'.2 (P i) (hP i) hi,
    exists_intertwining_of_isInHeckeClass hG' s sInf hI hS hW₀S hW₀irr hi⟩

/-- **Finiteness of the Hecke class on a division algebra from four premises**: the proof of
`DivisionAlgebraHeckeClassFinitenessReductionStatement`. -/
theorem divisionAlgebraHeckeClassFinitenessReduction :
    DivisionAlgebraHeckeClassFinitenessReductionStatement := by
  intro hC hL hF hI E _ _ _ r S hS A _ _ _ hcen hrank hdiv hG' Ω hΩ s sInf I P hP hHS
  exact finite_setOf_isInHeckeClass_of_premises hG' s sInf hC hL hF hI hS hcen hrank hdiv hΩ P hP
    hHS

end HeckeClass

end Langlands.Automorphic.DivisionHeckeClass
