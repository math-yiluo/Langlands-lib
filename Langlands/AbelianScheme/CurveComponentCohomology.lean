import WeilConjectures.AlgebraicGeometry.Curve.ZeroDimensional
import WeilConjectures.AlgebraicGeometry.NoetherianComponents
import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.BettiCardinalities

/-! # Cohomology of connected components of proper curves -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

namespace Langlands.AbelianScheme

/-- The order of degree-zero constant cyclic étale cohomology is one factor of the
coefficient order for each connected component. -/
theorem card_sheafH_zero_constantZMod_of_isNoetherian (X : Scheme.{u}) [IsNoetherian X]
    (n : ℕ) :
    Nat.card (Sheaf.H (X.constantZMod n) 0) = n ^ Nat.card (ConnectedComponents X) := by
  classical
  letI : Fintype (ConnectedComponents X) := Fintype.ofFinite _
  rw [Scheme.natCard_sheafH_constantZMod_eq_prod]
  have h (c : ConnectedComponents X) : Nat.card (Sheaf.H
      ((X.connectedComponentOpens c).toScheme.constantZMod n) 0) = n := by
    haveI : ConnectedSpace (X.connectedComponentOpens c).toScheme :=
      Scheme.connectedSpace_connectedComponentOpens c
    obtain ⟨e⟩ := Scheme.nonempty_addEquiv_sheafH_zero_constantZMod
      (X.connectedComponentOpens c).toScheme n
    exact (Nat.card_congr e.toEquiv).trans (Nat.card_zmod n)
  rw [Finset.prod_congr rfl fun c _ ↦ h c, Finset.prod_const, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- The dimension of global functions on a reduced proper scheme over an algebraically
closed field is the number of connected components. -/
theorem finrankH_zero_unit_of_isProper_reduced {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsReduced X] (p : X ⟶ Spec (.of k)) [IsProper p] :
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    Scheme.Modules.finrankH k (SheafOfModules.unit X.ringCatSheaf) 0 = Nat.card (ConnectedComponents X) := by
  classical
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  haveI : IsProper (X ↘ Spec (.of k)) := ‹IsProper p›
  haveI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  letI : Fintype (ConnectedComponents X) := Fintype.ofFinite _
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsInvertible :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u}
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsFiniteLocallyFree :=
    SheafOfModules.IsInvertible.isFiniteLocallyFree.{u, u, u} _
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
    SheafOfModules.IsFiniteLocallyFree.isFinitePresentation.{u, u, u} _
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  haveI : FiniteDimensional k (M.H 0) := Scheme.Modules.finiteDimensional_H_of_isProper (k := k) M 0
  have hsum := Scheme.Modules.finrankH_eq_sum_of_pairwise_disjoint k X.connectedComponentOpens
    Scheme.pairwise_disjoint_on_connectedComponentOpens Scheme.iSup_connectedComponentOpens M 0
  refine hsum.trans ?_
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let U := X.connectedComponentOpens c
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  haveI : IsProper (U.toScheme ↘ Spec (.of k)) :=
    Scheme.isProper_ι_comp p (Scheme.isClosed_connectedComponentOpens c)
  haveI : ConnectedSpace U.toScheme := Scheme.connectedSpace_connectedComponentOpens c
  haveI : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  exact (Scheme.Modules.finrankH_congr k (Scheme.Modules.pullbackObjUnitIso U.ι) 0).trans
    (Scheme.Modules.finrankH_unit_zero (k := k) (X := U.toScheme))

private theorem card_sheafH_one_constantZMod_of_connected {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [ConnectedSpace X] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hX : topologicalKrullDim X ≤ 1) (n : ℕ) (hn : (n : k) ≠ 0) :
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    Nat.card (Sheaf.H (X.constantZMod n) 1) = n ^ (2 * Scheme.arithmeticGenus k X) := by
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  haveI : IsProper (X ↘ Spec (.of k)) := ‹IsProper p›
  by_cases hd : topologicalKrullDim X ≤ 0
  · haveI : Subsingleton (Sheaf.H (X.constantZMod n) 1) :=
      subsingleton_sheafH_of_topologicalKrullDim_le_zero p hd _ 0
    haveI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
    have hdim : topologicalKrullDim X < (↑(1 : ℕ) : WithBot ℕ∞) :=
      hd.trans_lt (by decide)
    have hz : Scheme.arithmeticGenus k X = 0 :=
      Scheme.Modules.finrankH_eq_zero_of_topologicalKrullDim_lt k
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) hdim
    simp [hz]
  · have hd₁ : topologicalKrullDim X = 1 :=
      le_antisymm hX (le_of_not_gt fun hlt ↦ hd (by
        have hlt' : topologicalKrullDim X < (↑(0 : ℕ) : WithBot ℕ∞) + 1 := by
          simpa using hlt
        simpa using ENat.WithBot.lt_add_one_iff.mp hlt'))
    haveI : IsConnectedCurve p :=
      { krullDim_le_one := hX, connectedSpace := inferInstance, krullDim_eq_one := hd₁ }
    haveI : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) :=
      IsConnectedCurve.smoothOfRelativeDimension_one p
    obtain ⟨e⟩ := (IsConnectedCurve.sheafH_constantZMod_of_isProper p n hn).2.1
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    exact congrArg (fun g : ℕ ↦ n ^ (2 * g)) (Scheme.genus_eq_arithmeticGenus (k := k) (X := X))

/-- In dimension at most one, the order of first étale cohomology of a smooth proper
scheme with invertible cyclic coefficients is the coefficient order to twice the genus. -/
theorem card_sheafH_one_constantZMod_of_smooth_isProper {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hX : topologicalKrullDim X ≤ 1) (n : ℕ) (hn : (n : k) ≠ 0) :
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    Nat.card (Sheaf.H (X.constantZMod n) 1) = n ^ (2 * Scheme.arithmeticGenus k X) := by
  classical
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  haveI : IsProper (X ↘ Spec (.of k)) := ‹IsProper p›
  haveI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  letI : Fintype (ConnectedComponents X) := Fintype.ofFinite _
  let U := X.connectedComponentOpens
  let q (c : ConnectedComponents X) := (U c).ι ≫ p
  letI (c : ConnectedComponents X) : (U c).toScheme.Over (Spec (.of k)) := ⟨q c⟩
  haveI (c : ConnectedComponents X) : ConnectedSpace (U c).toScheme :=
    Scheme.connectedSpace_connectedComponentOpens c
  haveI (c : ConnectedComponents X) : IsProper (q c) :=
    Scheme.isProper_ι_comp p (Scheme.isClosed_connectedComponentOpens c)
  haveI (c : ConnectedComponents X) : Smooth (q c) := inferInstanceAs (Smooth ((U c).ι ≫ p))
  have h (c : ConnectedComponents X) : Nat.card
      (Sheaf.H ((U c).toScheme.constantZMod n) 1) =
        n ^ (2 * Scheme.arithmeticGenus k (U c).toScheme) :=
    card_sheafH_one_constantZMod_of_connected (q c)
      ((U c).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hX) n hn
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsInvertible :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u}
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsFiniteLocallyFree :=
    SheafOfModules.IsInvertible.isFiniteLocallyFree.{u, u, u} _
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
    SheafOfModules.IsFiniteLocallyFree.isFinitePresentation.{u, u, u} _
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  haveI : FiniteDimensional k (M.H 1) := Scheme.Modules.finiteDimensional_H_of_isProper (k := k) M 1
  have ha : Scheme.arithmeticGenus k X = ∑ c, Scheme.arithmeticGenus k (U c).toScheme := by
    have hsum := Scheme.Modules.finrankH_eq_sum_of_pairwise_disjoint k U
      Scheme.pairwise_disjoint_on_connectedComponentOpens Scheme.iSup_connectedComponentOpens M 1
    refine hsum.trans ?_
    exact Finset.sum_congr rfl fun c _ ↦
      Scheme.Modules.finrankH_congr k (Scheme.Modules.pullbackObjUnitIso (U c).ι) 1
  rw [Scheme.natCard_sheafH_constantZMod_eq_prod, Finset.prod_congr rfl fun c _ ↦ h c,
    Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ha]

end Langlands.AbelianScheme
