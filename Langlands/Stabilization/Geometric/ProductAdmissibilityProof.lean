import Langlands.Stabilization.Geometric.ProductAdmissibility

/-! # Proof of the admissibility of products at large sets of places -/

noncomputable section

open Langlands.Global Filter Polynomial

universe u v w r

namespace Langlands.Stabilization.Geometric

section Arithmetic

variable {F : Type u} [Field F] [NumberField F]

/-- The restriction of a polynomial tuple to a smaller set of places. -/
def restrictTuple {V S : Finset (Place F)} (h : V ⊆ S) (t : PolynomialTuple F S) :
    PolynomialTuple F V :=
  fun v => t ⟨v.val, h v.property⟩

/-- A nonzero element of `F` is a unit at all but finitely many finite places. -/
theorem finite_valuation_ne_one {a : F} (ha : a ≠ 0) :
    {v : FinitePlace F | v.valuation F a ≠ 1}.Finite := by
  refine ((IsDedekindDomain.HeightOneSpectrum.Support.finite
    (NumberField.RingOfIntegers F) a).union
    (IsDedekindDomain.HeightOneSpectrum.Support.finite
      (NumberField.RingOfIntegers F) a⁻¹)).subset ?_
  intro v hv
  rcases lt_or_gt_of_ne hv with h | h
  · right
    change 1 < v.valuation F a⁻¹
    rw [Valuation.one_lt_val_iff _ (inv_ne_zero ha), inv_inv]
    exact h
  · left
    exact h

/-- If the restrictions to `V` of the tuples in a set lie in a fixed finite set, the set is
admissible for every large `S` not containing `0`. -/
theorem eventually_admissible_of_restrict {V : Finset (Place F)}
    (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {T : Set (PolynomialTuple F V)} (hT : T.Finite) :
    ∀ᶠ S in atTop, ∀ (h : V ⊆ S) (C : Set (PolynomialTuple F S)), 0 ∉ C →
      (∀ t ∈ C, restrictTuple h t ∈ T) → Admissible F S C := by
  classical
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have inj := localizePolynomial_injective F V ⟨_, harch w⟩
  let P : Set (Polynomial F) := {p | p ≠ 0 ∧ localizePolynomial F V p ∈ T}
  have hP : P.Finite := (hT.preimage inj.injOn).subset fun p hp => hp.2
  let B : Set (Place F) :=
    ⋃ p ∈ P, Sum.inr '' {v : FinitePlace F | v.valuation F p.trailingCoeff ≠ 1}
  have hB : B.Finite := hP.biUnion fun p hp =>
    (finite_valuation_ne_one (trailingCoeff_nonzero_iff_nonzero.mpr hp.1)).image _
  filter_upwards [eventually_ge_atTop (V ∪ hB.toFinset)] with S hS
  intro h C h0 hC
  refine ⟨fun w => h (harch w), h0, fun p hp _ => ?_⟩
  have hpT : localizePolynomial F V p ∈ T := hC _ hp
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply h0
    convert hp using 1
    funext v
    exact (Polynomial.map_zero (algebraMap F (placeCompletion F v.val))).symm
  intro v hv
  by_contra hne
  apply hv
  apply hS
  apply Finset.mem_union_right
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_biUnion (show p ∈ P from ⟨hp0, hpT⟩) ⟨v, hne, rfl⟩

end Arithmetic

section Points

variable {F : Type u} [Field F] [NumberField F]

/-- A Weyl tuple on a set containing a place is nonzero: its component at that place is the
image of a monic polynomial under a ring isomorphism. -/
theorem weylTuple_ne_zero (G : GlobalKGroup F) {S : Finset (Place F)} {v : Place F}
    (hv : v ∈ S) (x : G.Points S) : G.weylTuple S x ≠ 0 := by
  intro h
  have h1 := congrFun h ⟨v, hv⟩
  exact (weylPolynomial_monic _ _).ne_zero
    ((Polynomial.map_eq_zero_iff (AtPlace.equiv F v).toRingEquiv.injective).mp h1)

/-- The restriction to `V` of the Weyl tuple of a point on `S` is the Weyl tuple of the
restricted point. -/
theorem restrictTuple_weylTuple (G : GlobalKGroup F) {V S : Finset (Place F)} (h : V ⊆ S)
    (x : G.Points S) :
    restrictTuple h (G.weylTuple S x) = G.weylTuple V (G.restrictPoints h x) :=
  rfl

/-- A set of points on `S` whose restrictions to `V` lie in a set with finitely many Weyl tuples
is admissible for every large `S`. -/
theorem eventually_admissibleSet (G : GlobalKGroup F) {V : Finset (Place F)}
    (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ V) {X : Set (G.Points V)}
    (hX : (G.weylTuple V '' X).Finite) :
    ∀ᶠ S in atTop, ∀ (h : V ⊆ S) (Y : Set (G.Points S)),
      (∀ x ∈ Y, G.restrictPoints h x ∈ X) → G.AdmissibleSet S Y := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  filter_upwards [eventually_admissible_of_restrict harch hX] with S hS
  intro h Y hY
  apply hS h
  · rintro ⟨x, -, hx0⟩
    exact weylTuple_ne_zero G (h (harch w)) x hx0
  · rintro _ ⟨x, hx, rfl⟩
    rw [restrictTuple_weylTuple]
    exact ⟨_, hY x hx, rfl⟩

end Points

/-- Under `WeylFinite`, the semisimple classes in the transfer row of an extended endoscopic
basis element have finitely many Weyl tuples. -/
theorem DistributionBasis.weylFinite_semisimplePart {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T} (hD : D.WeylFinite) (δ : D.ΔE) :
    (G.weylTuple V '' D.semisimplePart δ).Finite := by
  rw [DistributionBasis.semisimplePart, Set.image_iUnion₂]
  exact (D.transfer δ).support.finite_toSet.biUnion fun γ _ => hD γ

/-- Admissibility of products for large `S` (J. Arthur, *A stable trace formula I* (2002),
§2, p. 31; §8, pp. 108–109; §10, pp. 137–141). -/
theorem productAdmissibility : ProductAdmissibilityStatement.{u,v,w,r} := by
  intro F _ _ _ A L X hR hWA hWM hPS
  have := L.finite
  refine ⟨fun γ _ => ?_, fun δ _ => ?_⟩
  · have hsub : ∀ j, ∀ᶠ S in atTop, ∀ μ ∈ Function.support ((L.levi j).resΓ γ),
        ∀ (h : (L.levi j).M.V ⊆ S) (Y : Set ((L.levi j).M.G.Points S)),
          (∀ x ∈ Y, (L.levi j).M.G.restrictPoints h x ∈ ((L.levi j).M.D.semisimple μ).val) →
          (L.levi j).M.G.AdmissibleSet S Y := fun j =>
      (Filter.eventually_all_finite ((hR j).1 γ)).mpr fun μ _ =>
        eventually_admissibleSet _ (L.levi j).M.T.arch (hWM j μ)
    filter_upwards [hPS, eventually_admissibleSet A.G A.T.arch (hWA γ),
      Filter.eventually_all.mpr hsub] with S hP hA hM
    intro h
    obtain ⟨hfull, hsubs⟩ := hP h
    exact ⟨fun k _ => hA (X S h).full.P.subset _ (hfull.1 γ k),
      fun j μ hμ k _ => hM j μ hμ ((X S h).sub j).P.subset _ ((hsubs j).1 μ k)⟩
  · filter_upwards [hPS, eventually_admissibleSet A.G A.T.arch
      (DistributionBasis.weylFinite_semisimplePart hWA δ)] with S hP hA
    intro h l _
    exact hA (X S h).full.P.subset _ ((hP h).1.2 δ l)

end Langlands.Stabilization.Geometric
