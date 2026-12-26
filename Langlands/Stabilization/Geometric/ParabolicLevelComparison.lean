import Langlands.Stabilization.Geometric.CentralJordan
import Langlands.Stabilization.Geometric.CoefficientRecursionProof
import Langlands.Stabilization.Geometric.EndoscopicLevel
import Langlands.Stabilization.Geometric.OrbitalSupportProof
import Langlands.Stabilization.Geometric.ProductAdmissibilityProof

/-! # Cancellation of the proper Levi rows before the local induction -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

namespace CoefficientCase.Enlargement

variable (Y : A.Enlargement S)

/-- Projection of the three elliptic ranges under the indexed product.
The ordinary condition is included in `EllipticInputs` for an enlargement. -/
structure EllipticProjection : Prop where
  ordinary : Y.EllipticInputs
  extended : ∀ γ k, Y.I.product γ k ∈ Y.C.ΓEell → γ ∈ A.C.ΓEell
  stable : ∀ δ l, Y.I.productE δ l ∈ Y.C.ΔEell → δ ∈ A.C.ΔEell

private theorem indicator_row {ι κ : Type*} (s : Set ι) (t : Set κ) (a : ι → κ → ℂ)
    (r : κ → ℂ) (x : ι) (hs : ∀ k, a x k ≠ 0 → x ∈ s) :
    s.indicator (fun y => ∑ᶠ k ∈ t, a y k * r k) x = ∑ᶠ k ∈ t, a x k * r k := by
  by_cases hx : x ∈ s
  · exact Set.indicator_of_mem hx _
  have hz (k) : a x k = 0 := not_ne_iff.mp (mt (hs k) hx)
  simp [hx, hz]

/-- For a proper Levi, only its own elliptic comparison on admissible
products is needed. The weights can be arbitrary. -/
theorem levi_row_eq (hc : Y.C.EllipticInputs) (hi : Y.C.EllipticComparison)
    (r : A.Z.unramifiedClasses A.V S → ℂ) (μ : A.D.Γ)
    (hadm : ∀ k, Y.I.product μ k ∈ Y.C.ΓEell → Y.D.admissibleΓ (Y.I.product μ k)) :
    Y.I.leviEndoscopicCoefficient Y.C r μ = Y.row r μ := by
  have hsub := (coefficientRecursion Y.C).2.2.2.2.2.1
  have hsupport := ((coefficientRecursion Y.C).2.2.2.2.2.2 hc).2
  unfold GlobalCentralTorus.UnramifiedProduct.Indexed.leviEndoscopicCoefficient row
  rw [finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun k => ?_
  let x := Y.I.product μ k
  have he : Y.C.aEndEll x = Y.C.aEll x := by
    by_cases hx : x ∈ Y.C.ΓEell
    · exact hi.1 x hx (hadm k hx)
    have h₁ : Y.C.aEndEll x = 0 := not_ne_iff.mp (mt (hsupport x) hx)
    have h₂ : Y.C.aEll x = 0 := by
      by_contra h
      exact hx (hsub (hc.1 x h).1)
    exact h₁.trans h₂.symm
  dsimp only [x] at he
  simp only [Set.indicator_apply]
  rw [he]
  by_cases hz : Y.C.aEll (Y.I.product μ k) = 0
  · simp [hz]
  have hell := (hc.1 x hz).1
  have hk : k ∈ Y.I.endoscopicEllipticClasses Y.C := ⟨μ, hsub hell⟩
  have hk' : k ∈ Y.P.ellipticClasses := ⟨μ, Y.I.product μ k, by simp [Y.I.pair_eq], hell⟩
  simp only [ite_eq_left hk, ite_eq_left hk']

end CoefficientCase.Enlargement

namespace OrbitalLevis.Level

variable {L : OrbitalLevis A} (X : L.Level S) (W : L.WeylOrders)

/-- The two coefficient identities used in III, Proposition 2.2, on
specified sets of coordinates. The full group enters only by its rows. -/
def ParabolicIdentitiesOn (E : Set A.D.Γ) (D : Set A.D.ΔE) : Prop :=
  (∀ γ ∈ E, A.C.aEnd γ - A.C.a γ =
    A.C.ΓEell.indicator (X.full.I.aEndEllS X.full.C X.unit) γ -
    A.D.Γell.indicator (X.full.I.aEllS X.full.C X.unit) γ) ∧
  ∀ h, ∀ δ ∈ D, δ ∉ A.D.Δ →
    A.C.b h δ = A.C.ΔEell.indicator (X.full.I.bEllS X.full.C h X.unit) δ

/-- At one coordinate the two proper sums agree, with the same Weyl
ratios. Only Levi coordinates present in the restriction are used. -/
theorem proper_rows_eq
    (hsub : ∀ i, (X.sub i).C.EllipticInputs ∧ (X.sub i).C.EllipticComparison)
    (γ : A.D.Γ) (hadm : ∀ i μ, (L.levi i).resΓ γ μ ≠ 0 → ∀ k,
      (X.sub i).I.product μ k ∈ (X.sub i).C.ΓEell →
      (X.sub i).D.admissibleΓ ((X.sub i).I.product μ k)) :
    X.properEndoscopicRow W γ = X.properRow W γ := by
  unfold properEndoscopicRow properRow
  refine finsum_congr fun i => congrArg (W.ratio i * ·) ?_
  unfold LeviInduction.endoscopicTerm restricted
  refine finsum_congr fun μ => ?_
  by_cases hμ : (L.levi i).resΓ γ μ = 0
  · simp only [hμ, zero_mul]
  rw [(X.sub i).levi_row_eq (hsub i).1 (hsub i).2 _ μ (hadm i μ hμ)]

/-- No proper stable term contributes outside the stable basis at `V`. -/
theorem proper_stable_zero (hr : ∀ i, (L.levi i).RestrictionLaws)
    (hM : ∀ i, (L.levi i).M.G.toMultipleGroup.IsQuasiSplit)
    (s : ∀ i, (X.sub i).I.Stable → ℂ) (δ : A.D.ΔE) (hd : δ ∉ A.D.Δ) :
    X.properStableRow W hM s δ = 0 := by
  have hn : δ ∉ L.Δ := by
    rw [(orbitalSupport L).2.2.1 hr]
    exact fun h => hd h.2
  unfold properStableRow OrbitalLevis.stableTerm
  simp [hn]

open CoefficientCase.Enlargement in
theorem parabolic_identities (E : Set A.D.Γ) (D : Set A.D.ΔE)
    (hr : ∀ i, (L.levi i).RestrictionLaws)
    (hcov : A.C.Covers orbital L.ΓE L.ΔE)
    (hp : X.full.EllipticProjection)
    (hsub : ∀ i, (X.sub i).C.EllipticInputs ∧ (X.sub i).C.EllipticComparison)
    (hrows : ∀ γ ∈ E, γ ∈ L.ΓE →
      X.FormulaAt W γ ∧ X.EndoscopicFormulaAt W γ ∧
        ∀ i μ, (L.levi i).resΓ γ μ ≠ 0 → ∀ k,
          (X.sub i).I.product μ k ∈ (X.sub i).C.ΓEell →
          (X.sub i).D.admissibleΓ ((X.sub i).I.product μ k))
    (hM : A.G.toMultipleGroup.IsQuasiSplit →
      ∀ i, (L.levi i).M.G.toMultipleGroup.IsQuasiSplit)
    (s : ∀ i, (X.sub i).I.Stable → ℂ)
    (hst : ∀ h, ∀ δ ∈ D, δ ∈ L.ΔE → δ ∉ A.D.Δ → X.StableFormulaAt W h (hM h) s δ) :
    X.ParabolicIdentitiesOn E D := by
  have hs := (coefficientRecursion X.full.C).2.2.2.2.2.2 hp.ordinary.1
  constructor
  · intro γ he
    by_cases hg : γ ∈ L.ΓE
    · obtain ⟨ho, hx, ha⟩ := hrows γ he hg
      have h₁ : A.C.ΓEell.indicator (X.full.I.aEndEllS X.full.C X.unit) γ =
          X.fullEndoscopicRow γ :=
        indicator_row _ _ (fun e k => X.full.C.aEndEll (X.full.I.product e k)) _ γ
          fun k hk => hp.extended γ k (hs.2 _ hk)
      have h₂ : A.D.Γell.indicator (X.full.I.aEllS X.full.C X.unit) γ = X.fullRow γ :=
        indicator_row _ _ (fun e k => X.full.C.aEll (X.full.I.product e k)) _ γ
          fun k hk => hp.ordinary.2 γ k (hp.ordinary.1.1 _ hk).1
      rw [h₁, h₂, hx, ho.2.2, X.proper_rows_eq W hsub γ ha, add_sub_add_right_eq_sub]
    have hz₁ : A.C.aEnd γ = 0 := not_ne_iff.mp (mt (hcov.2.1 γ) hg)
    have hz₂ : A.C.a γ = 0 := not_ne_iff.mp (mt (hcov.1 γ) hg)
    have hx : γ ∉ A.C.ΓEell := fun h => hg (Or.inl h)
    have ho : γ ∉ A.D.Γell := fun h => hg ((orbitalSupport L).2.1 (Or.inl h))
    rw [hz₁, hz₂, Set.indicator_of_notMem hx, Set.indicator_of_notMem ho]
  intro h δ he hd
  by_cases hg : δ ∈ L.ΔE
  · have h₁ : A.C.ΔEell.indicator (X.full.I.bEllS X.full.C h X.unit) δ =
        X.fullStableRow h δ :=
      indicator_row _ _ (fun d l => X.full.C.bEll h (X.full.I.productE d l)) _ δ
        fun l hl => hp.stable δ l (hs.1 _ hl)
    rw [h₁, hst h δ he hg hd, X.proper_stable_zero W hr (hM h) s δ hd, add_zero]
  have hz : A.C.b h δ = 0 := not_ne_iff.mp (mt (hcov.2.2 h δ) hg)
  have hx : δ ∉ A.C.ΔEell := fun t => hg (Or.inl t)
  rw [hz, Set.indicator_of_notMem hx]

namespace ParabolicIdentitiesOn

variable {X} {E : Set A.D.Γ} {D : Set A.D.ΔE}

/-- Passing from the complement of the full stable basis to the complement
of the induced stable domain uses vanishing outside the extended domain. -/
theorem outside_induced_stable (H : X.ParabolicIdentitiesOn E D)
    (hr : ∀ i, (L.levi i).RestrictionLaws)
    (hcov : A.C.Covers orbital L.ΓE L.ΔE)
    (h : A.G.toMultipleGroup.IsQuasiSplit) (δ : A.D.ΔE) (hd : δ ∈ D) (hn : δ ∉ L.Δ) :
    A.C.b h δ = A.C.ΔEell.indicator (X.full.I.bEllS X.full.C h X.unit) δ := by
  by_cases hg : δ ∈ L.ΔE
  · rw [(orbitalSupport L).2.2.1 hr] at hn
    exact H.2 h δ hd fun hs => hn ⟨hg, hs⟩
  have hz : A.C.b h δ = 0 := not_ne_iff.mp (mt (hcov.2.2 h δ) hg)
  have hx : δ ∉ A.C.ΔEell := fun t => hg (Or.inl t)
  rw [hz, Set.indicator_of_notMem hx]

private theorem zero_outside {ι : Type*} {g : ι → ℂ} {U : Set ι} {i : ι}
    (hs : Function.support g ⊆ U) (hi : i ∉ U) : g i = 0 :=
  not_ne_iff.mp fun h => hi (hs h)

/-- At a fixed test, a finite set covering all four evaluated supports
suffices to subtract the orbital expansions and obtain the elliptic difference. -/
theorem orbital_difference (H : X.ParabolicIdentitiesOn E D) (f : A.T.space) (he : E.Finite)
    (hI : Function.support (A.C.invariantTerm orbital f) ⊆ E)
    (hE : Function.support (A.C.endoscopicTerm orbital f) ⊆ E)
    (hi : A.D.Γell ∩ Function.support (fun γ =>
      X.full.I.aEllS X.full.C X.unit γ * A.D.invariant γ f) ⊆ E)
    (hx : A.C.ΓEell ∩ Function.support (fun γ =>
      X.full.I.aEndEllS X.full.C X.unit γ * A.D.invariant γ f) ⊆ E) :
    (∑ᶠ γ, A.C.endoscopicTerm orbital f γ) - ∑ᶠ γ, A.C.invariantTerm orbital f γ =
      X.full.I.endoscopicEllipticForm X.full.C A.C X.unit f -
        X.full.I.ellipticForm X.full.C X.unit f := by
  let a := A.D.Γell.indicator fun γ => X.full.I.aEllS X.full.C X.unit γ * A.D.invariant γ f
  let b := A.C.ΓEell.indicator fun γ => X.full.I.aEndEllS X.full.C X.unit γ * A.D.invariant γ f
  have ha : Function.support a ⊆ E := by unfold a; rwa [Set.support_indicator]
  have hb : Function.support b ⊆ E := by unfold b; rwa [Set.support_indicator]
  unfold GlobalCentralTorus.UnramifiedProduct.Indexed.endoscopicEllipticForm
    GlobalCentralTorus.UnramifiedProduct.Indexed.ellipticForm
  rw [finsum_mem_def, finsum_mem_def]
  change _ = (∑ᶠ γ, b γ) - ∑ᶠ γ, a γ
  rw [← finsum_sub_distrib (he.subset hE) (he.subset hI),
    ← finsum_sub_distrib (he.subset hb) (he.subset ha)]
  refine finsum_congr fun γ => ?_
  by_cases hg : γ ∈ E
  · change A.C.aEnd γ * A.D.invariant γ f - A.C.a γ * A.D.invariant γ f = _
    unfold b a
    rw [← sub_mul, H.1 γ hg, sub_mul, Set.indicator_mul_left, Set.indicator_mul_left]
  rw [zero_outside hE hg, zero_outside hI hg, zero_outside hb hg, zero_outside ha hg]

/-- On an unstable test the residual orbital sum reduces to the stable
elliptic expansion. No comparison is needed on the stable indices. -/
theorem residual_sum (H : X.ParabolicIdentitiesOn E D) (h : A.G.toMultipleGroup.IsQuasiSplit)
    (f : A.T.space) (hf : f ∈ A.D.stablyNull)
    (hr : Function.support (A.C.residualTerm orbital f) ⊆ D)
    (hs : A.C.ΔEell ∩ Function.support (fun δ =>
      X.full.I.bEllS X.full.C h X.unit δ * A.D.endoscopic δ f) ⊆ D) :
    ∑ᶠ δ, A.C.residualTerm orbital f δ =
      X.full.I.stableEllipticForm X.full.C A.C h X.unit f := by
  unfold GlobalCentralTorus.UnramifiedProduct.Indexed.stableEllipticForm
  rw [finsum_mem_def]
  rw [← Set.support_indicator] at hs
  refine finsum_congr fun δ => ?_
  by_cases hd : δ ∈ D
  · change A.C.b h δ * A.D.endoscopic δ f = _
    by_cases ht : δ ∈ A.D.Δ
    · have hz : A.D.endoscopic δ f = 0 := LinearMap.mem_ker.mp (ht hf)
      simp [Set.indicator_apply, hz]
    rw [H.2 h δ hd ht, Set.indicator_mul_left]
  rw [zero_outside hr hd, zero_outside hs hd]

end ParabolicIdentitiesOn

end OrbitalLevis.Level

namespace OrbitalLevis

variable {L : OrbitalLevis A}

/-- A common threshold for any two fixed finite sets of coordinates. In
particular the exceptional sets for the individual expansions and the
admissibility of all the proper Levi products may be enlarged together. -/
theorem eventually_parabolic_identities
    (W : L.WeylOrders) (X : ∀ S, A.V ⊆ S → L.Level S)
    (s : ∀ S (h : A.V ⊆ S) i, ((X S h).sub i).I.Stable → ℂ)
    (hM : A.G.toMultipleGroup.IsQuasiSplit → ∀ i, (L.levi i).M.G.toMultipleGroup.IsQuasiSplit)
    (hr : ∀ i, (L.levi i).RestrictionLaws)
    (hI : L.InvariantGenerated) (hP : L.ProperGenerated)
    (hweyl : A.D.WeylFinite) (hlevi : ∀ i, (L.levi i).M.D.WeylFinite)
    (hsupp : ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      (X S h).full.ProductSupport ∧ ∀ i, ((X S h).sub i).ProductSupport)
    (hInv : InvariantFormula W X) (hEnd : EndoscopicFormula W X s hM)
    (hS : ∀ᶠ S in atTop, ∀ h : A.V ⊆ S, (X S h).full.EllipticProjection ∧
      ∀ i, ((X S h).sub i).C.EllipticInputs ∧ ((X S h).sub i).C.EllipticComparison)
    {E : Set A.D.Γ} {D : Set A.D.ΔE} (he : E.Finite) (hd : D.Finite) :
    ∀ᶠ S in atTop, ∀ h : A.V ⊆ S, (X S h).ParabolicIdentitiesOn E D := by
  have hadm := (productAdmissibility L X hr hweyl hlevi hsupp).1
  have hcov := ((orbitalSupport L).2.2.2.2 hI hP).2.2.1
  have hE : (E ∩ L.ΓE).Finite := he.subset Set.inter_subset_left
  have hD : (D ∩ L.ΔE).Finite := hd.subset Set.inter_subset_left
  have hstab : ∀ᶠ S in atTop, ∀ hG, ∀ δ ∈ D ∩ L.ΔE, ∀ h : A.V ⊆ S,
      (X S h).StableFormulaAt W hG (hM hG) (s S h) δ :=
    eventually_all.mpr fun hG => (eventually_all_finite hD).mpr fun δ hδ => hEnd.2 hG δ hδ.2
  filter_upwards [hS, (eventually_all_finite he).mpr (fun γ _ => hInv γ),
    (eventually_all_finite hE).mpr (fun γ hγ => hEnd.1 γ hγ.2),
    (eventually_all_finite hE).mpr (fun γ hγ => hadm γ hγ.2), hstab] with S h₀ ho hx ha hs
  intro h
  refine (X S h).parabolic_identities W E D hr hcov (h₀ h).1 (h₀ h).2 ?_ hM (s S h) ?_
  · exact fun γ hγ hg => ⟨ho γ hγ h, hx γ ⟨hγ, hg⟩ h, (ha γ ⟨hγ, hg⟩ h).2⟩
  · exact fun hG δ hδ hg _ => hs hG δ ⟨hδ, hg⟩ h

end OrbitalLevis

end Langlands.Stabilization.Geometric
