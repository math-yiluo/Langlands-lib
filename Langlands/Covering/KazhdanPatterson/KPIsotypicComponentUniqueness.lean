import Langlands.Covering.KazhdanPatterson.KPAdelicDiscreteSpectrum
import Langlands.Representation.Unitary.HermitianDual
import Langlands.Representation.Unitary.HermitianAdmissibleProof

/-! # Uniqueness of an irreducible admissible isotypic component -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Global

attribute [local instance] trivialCoefficientAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W}

section Pairing

variable {U : Type*} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G U}
  (b : InvariantPositiveForm ρ) (f : π.IntertwiningMap ρ) (s : τ.IntertwiningMap ρ)

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] in
private theorem mixed_dual_action (g : G) (w : W) :
    π.dual g ((b.rightFunctional (s w)).comp f.toLinearMap) =
      (b.rightFunctional (s (τ g w))).comp f.toLinearMap := by
  apply LinearMap.ext
  intro v
  change b.inner (s w) (f (π g⁻¹ v)) = b.inner (s (τ g w)) (f v)
  rw [Representation.IntertwiningMap.isIntertwining, Representation.IntertwiningMap.isIntertwining,
    ← b.invariant g (s w), Representation.self_inv_apply]

/-- The smooth functional on the first representation obtained by pairing
its image with a smooth vector from the second representation. -/
def kpMixedSmoothDual (hτ : IsSmooth τ) : W →ₗ⋆[ℂ] SmoothDual π where
  toFun w := ⟨(b.rightFunctional (s w)).comp f.toLinearMap, by
    obtain ⟨K, hK⟩ := hτ w
    refine ⟨K, fun k => ?_⟩
    exact (mixed_dual_action b f s k.val w).trans (congrArg
      (fun z => (b.rightFunctional (s z)).comp f.toLinearMap) (hK k))⟩
  map_add' w w' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change b.inner (s (w + w')) (f v) = b.inner (s w) (f v) + b.inner (s w') (f v)
    rw [map_add, b.add_left]
  map_smul' c w := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change b.inner (s (c • w)) (f v) = _
    rw [map_smul]
    exact b.smul_left _ _ _

private theorem equiv_of_mixed_ne_zero (hπ : IsAdmissible π) (hτ : IsSmooth τ)
    (hi : π.IsIrreducible) (hj : τ.IsIrreducible) (w : W) (v : V)
    (hne : b.inner (s w) (f v) ≠ 0) : Nonempty (τ.Equiv π) := by
  let := hi
  let := hj
  have hf : Function.Injective f := by
    apply (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right
    intro he
    apply hne
    rw [he]
    exact map_zero (b.rightFunctional (s w))
  let a := b.comap f hf
  let e := a.smoothDualEquiv (Renard.CompactRepresentation.HermitianProof.compactOpenCofinal G) hπ
  let L := kpMixedSmoothDual b f s hτ
  let P : τ.IntertwiningMap π :=
    { toLinearMap := e.symm.toLinearMap.comp L
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro y
        change e.symm (L (τ g y)) = π g (e.symm (L y))
        apply e.injective
        rw [e.apply_symm_apply]
        refine Eq.trans ?_ (a.toSmoothDual_apply_action hπ.1 g (e.symm (L y))).symm
        change L (τ g y) = smoothContragredient π g (e (e.symm (L y)))
        rw [e.apply_symm_apply]
        exact Subtype.ext (mixed_dual_action b f s g y).symm }
  have hP : P ≠ 0 := by
    intro h0
    have hw : e.symm (L w) = 0 := show P w = 0 by rw [h0]; rfl
    have hz : L w = 0 := by rw [← e.apply_symm_apply (L w), hw, map_zero]
    exact hne (congrArg (fun q : SmoothDual π => q.val v) hz)
  exact ⟨P.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero P).resolve_right hP)⟩

end Pairing

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension} [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {j : G →* D.cocycle.Extension} {X : Submodule ℂ (Lp ℂ 2 ν)}

set_option maxHeartbeats 800000 in
/-- Two irreducible local types generating the same closed span in the quotient
are equivalent if one is admissible and the other is smooth. -/
theorem IsKPL2RightTranslationIsotypic.nonempty_equiv
    (h : IsKPL2RightTranslationIsotypic ν hν π j X)
    (h' : IsKPL2RightTranslationIsotypic ν hν τ j X)
    (hπ : IsAdmissible π) (hτ : IsSmooth τ) (hi : π.IsIrreducible) (hj : τ.IsIrreducible) :
    Nonempty (π.Equiv τ) := by
  let R : Representation ℂ G (Lp ℂ 2 ν) := (kpL2RightAction ν hν).comp j
  let b : InvariantPositiveForm R :=
    ⟨InnerProductSpace.toCore, fun g x y => (kpL2RightTranslate ν hν (j g)).inner_map_map x y⟩
  obtain ⟨⟨s, ⟨hsX, hs⟩, hs0⟩, _⟩ := h'
  obtain ⟨w, hw⟩ : ∃ w, s w ≠ 0 := by
    by_contra! hzero
    exact hs0 (LinearMap.ext hzero)
  let S : τ.IntertwiningMap R := ⟨s, fun g => LinearMap.ext (hs g)⟩
  by_contra hne
  have hker : X ≤ (innerSL ℂ (s w)).ker := by
    refine h.2.trans (Submodule.topologicalClosure_minimal _ ?_ (innerSL ℂ (s w)).isClosed_ker)
    refine iSup₂_le fun f hf => ?_
    rintro _ ⟨v, rfl⟩
    apply LinearMap.mem_ker.mpr
    let F : π.IntertwiningMap R := ⟨f, fun g => LinearMap.ext (hf.2 g)⟩
    change b.inner (S w) (F v) = 0
    by_contra hh
    obtain ⟨e⟩ := equiv_of_mixed_ne_zero b F S hπ hτ hi hj w v hh
    exact hne ⟨e.symm⟩
  have hz : innerSL ℂ (s w) (s w) = 0 := LinearMap.mem_ker.mp (hker (hsX w))
  exact hw (inner_self_eq_zero.mp hz)

end Langlands.KazhdanPatterson
