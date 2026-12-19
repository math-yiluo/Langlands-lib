import Langlands.Endoscopy.Weighted.CentralizerSideWall
import Langlands.Endoscopy.Weighted.CentralizerSideSign
import Langlands.Endoscopy.Weighted.CentralizerSideFibre
import Langlands.Endoscopy.Weighted.CentralizerPositivityCentral

/-! # Positivity of the negative heights on one side of the centralizer descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w

section Sums

/-- A conditional finite sum over a type, supported on a finset, is the sum over the filtered
finset. -/
theorem finsum_cond_eq_sum {Idx M : Type*} [AddCommMonoid M] (s : Finset Idx) (P : Idx → Prop)
    [DecidablePred P] (g : Idx → M) (hg : ∀ x ∉ s, g x = 0) :
    ∑ᶠ (x) (_ : P x), g x = ∑ x ∈ s.filter P, g x := by
  rw [finsum_eq_sum_of_support_subset (s := s)]
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun x _ => finsum_eq_if)
  · intro x hx
    by_contra h
    exact hx (by simp [hg x h])

/-- Regrouping a weighted sum over the image of a finset by the fibres of the map. -/
theorem sum_image_fibre_mul {Idx E : Type*} [DecidableEq E] (s : Finset Idx) (g : Idx → E)
    (c : Idx → ℝ) (Q : E → Prop) [DecidablePred Q] (h : E → ℝ) :
    ∑ β ∈ (s.image g).filter Q, (∑ α ∈ s.filter (fun α => g α = β), c α) * h β =
      ∑ α ∈ s.filter (fun α => Q (g α)), c α * h (g α) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun α => Q (g α)))
    (t := (s.image g).filter Q) (g := g)]
  · refine Finset.sum_congr rfl (fun β hβ => ?_)
    have hQ := (Finset.mem_filter.1 hβ).2
    rw [Finset.sum_mul]
    refine Finset.sum_congr ?_ (fun α hα => ?_)
    · ext α
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hα, rfl⟩
        exact ⟨⟨hα, hQ⟩, rfl⟩
      · rintro ⟨⟨hα, -⟩, rfl⟩
        exact ⟨hα, rfl⟩
    · rw [(Finset.mem_filter.1 hα).2]
  · intro α hα
    obtain ⟨hα, hQ⟩ := Finset.mem_filter.1 hα
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem g hα, hQ⟩

end Sums

namespace RootRealization

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  (Rr : RootRealization i R) {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The linear form on the realized space given by pairing with a character `χ` of `A₀`. -/
def characterFunctional (χ : characterLattice A₀) : Rr.space →ₗ[ℝ] ℝ :=
  (((Int.castAddHom ℝ).toIntLinearMap ∘ₗ latticePairing A₀ χ).liftBaseChange ℝ) ∘ₗ
    Rr.equiv.symm.toLinearMap

omit [FiniteDimensional ℝ E] in
theorem characterFunctional_equiv (χ : characterLattice A₀) (ν : cocharacterLattice A₀) :
    Rr.characterFunctional χ (Rr.equiv (1 ⊗ₜ ν)) = (latticePairing A₀ χ ν : ℝ) := by
  simp [characterFunctional, LinearMap.liftBaseChange_tmul]

/-- The vector of the realized space representing a character `χ` of `A₀`:
`⟪e(χ), ν⟫ = ⟨χ, ν⟩` for every cocharacter `ν`. -/
def charVector (χ : characterLattice A₀) : E :=
  ((InnerProductSpace.toDual ℝ Rr.space).symm
    (LinearMap.toContinuousLinearMap (Rr.characterFunctional χ)) : E)

theorem charVector_mem (χ : characterLattice A₀) : Rr.charVector χ ∈ Rr.space :=
  Submodule.coe_mem _

theorem inner_charVector (χ : characterLattice A₀) (ν : cocharacterLattice A₀) :
    ⟪Rr.charVector χ, Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ) := by
  rw [charVector, vector, ← Submodule.coe_inner, InnerProductSpace.toDual_symm_apply,
    LinearMap.coe_toContinuousLinearMap', characterFunctional_equiv]

/-- The vector of a character is the only vector of the realized space computing it. -/
theorem eq_charVector {χ : characterLattice A₀} {x : E} (hx : x ∈ Rr.space)
    (h : ∀ ν : cocharacterLattice A₀, ⟪x, Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ)) :
    x = Rr.charVector χ := by
  rw [← sub_eq_zero]
  refine Rr.eq_zero_of_inner_vector (Rr.space.sub_mem hx (Rr.charVector_mem χ)) (fun ν => ?_)
  rw [inner_sub_left, h ν, inner_charVector, sub_self]

/-- The vectors of characters, as an additive map. -/
def charVectorHom : characterLattice A₀ →+ E where
  toFun := Rr.charVector
  map_zero' := (Rr.eq_charVector Rr.space.zero_mem (fun ν => by simp)).symm
  map_add' χ χ' := (Rr.eq_charVector
    (Rr.space.add_mem (Rr.charVector_mem χ) (Rr.charVector_mem χ')) (fun ν => by
      rw [inner_add_left, inner_charVector, inner_charVector, map_add, LinearMap.add_apply,
        Int.cast_add])).symm

@[simp] theorem charVectorHom_apply (χ : characterLattice A₀) :
    Rr.charVectorHom χ = Rr.charVector χ := rfl

/-- **Direction and sign from the weight pairings.** -/
theorem exists_neg_eq_smul_of_weightPairings [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom]
    (f : A ⟶ A₀)
    {S S' : Finset E}
    (hS : S ∈ parabolics R (Rr.subtorusSpace f)) (hS' : S' ∈ parabolics R (Rr.subtorusSpace f))
    {v : Rr.subtorusSpace f} (hv : IsAdjacentAlong R (Rr.subtorusSpace f) S S' v)
    {H : E} (hH : H ∈ Rr.subtorusSpace f)
    (hkill : ∀ q : cocharacterLattice A, ⟪(v : E), Rr.vector (q ≫ f)⟫ = 0 →
      (∀ α ∈ R, (∀ t : ℝ, restrictedRoot (Rr.subtorusSpace f) α ≠ t • v) →
        (α ∈ S → 0 ≤ ⟪α, Rr.vector (q ≫ f)⟫) ∧ (α ∉ S → ⟪α, Rr.vector (q ≫ f)⟫ ≤ 0)) →
      ∀ (β : characterLattice (Gm (Spec (CommRingCat.of F)))) (d : E),
        (∀ ν : cocharacterLattice A₀, ⟪d, Rr.vector ν⟫ =
          (latticePairing A₀ (∑ᶠ (α : characterLattice A₀) (_ : (q ≫ f) ≫ α = β),
            (Module.finrank F (weightSpace i α) : ℤ) • α) ν : ℝ)) → ⟪d, H⟫ = 0)
    (hrefl : ∀ q : cocharacterLattice A, ⟪(v : E), Rr.vector (q ≫ f)⟫ = 0 →
      ∀ (β : characterLattice (Gm (Spec (CommRingCat.of F)))) (d : E), d ∈ Rr.space →
        (∀ ν : cocharacterLattice A₀, ⟪d, Rr.vector ν⟫ =
          (latticePairing A₀ (∑ᶠ (α : characterLattice A₀) (_ : (q ≫ f) ≫ α = β),
            (Module.finrank F (weightSpace i α) : ℤ) • α) ν : ℝ)) → ⟪d, (v : E)⟫ = 0)
    (hsign : ∀ τ : cocharacterLattice A,
      IsRegular R (Rr.subtorusSpace f) (Rr.vector (τ ≫ f)) → posSet R (Rr.vector (τ ≫ f)) = S →
      ∀ d : E, (∀ ν : cocharacterLattice A₀, ⟪d, Rr.vector ν⟫ =
          (latticePairing A₀ (∑ᶠ (α : characterLattice A₀) (_ : 0 < latticePairing A₀ α (τ ≫ f)),
            (Module.finrank F (weightSpace i α) : ℤ) • α) ν : ℝ)) → ⟪d, H⟫ ≤ 0)
    (hcentral : ∀ z ∈ Rr.subtorusSpace f, (∀ β ∈ R, ⟪β, z⟫ = 0) → ⟪z, H⟫ = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ -H = r • (v : E) := by
  classical
  set Wc := (finite_weightSpace_ne_bot Rr.split i).toFinset with hWc
  have hWc_mem : ∀ α, α ∈ Wc ↔ weightSpace i α ≠ ⊥ := fun α => Set.Finite.mem_toFinset _
  have hc0 : ∀ α ∉ Wc, (Module.finrank F (weightSpace i α) : ℤ) • α = 0 := by
    intro α hα
    have h : weightSpace i α = ⊥ := not_not.1 (fun h => hα ((hWc_mem α).2 h))
    rw [h, finrank_bot, Nat.cast_zero, zero_smul]
  have hcpos : ∀ α ∈ Wc, (0 : ℝ) < ((Module.finrank F (weightSpace i α) : ℤ) : ℝ) := by
    intro α hα
    have hne := (hWc_mem α).1 hα
    have h : 0 < Module.finrank F (weightSpace i α) :=
      Nat.pos_of_ne_zero (fun h => hne (Submodule.finrank_eq_zero.1 h))
    exact_mod_cast h
  have hvec : ∀ (P : characterLattice A₀ → Prop) [DecidablePred P] (ν : cocharacterLattice A₀),
      ⟪Rr.charVector (∑ α ∈ Wc.filter P, (Module.finrank F (weightSpace i α) : ℤ) • α),
        Rr.vector ν⟫ = (latticePairing A₀ (∑ᶠ (α : characterLattice A₀) (_ : P α),
          (Module.finrank F (weightSpace i α) : ℤ) • α) ν : ℝ) := by
    intro P _ ν
    rw [inner_charVector, finsum_cond_eq_sum Wc P _ hc0]
  have hinner : ∀ (P : characterLattice A₀ → Prop) [DecidablePred P] (y : E),
      ⟪Rr.charVector (∑ α ∈ Wc.filter P, (Module.finrank F (weightSpace i α) : ℤ) • α), y⟫ =
        ∑ α ∈ Wc.filter P,
          ((Module.finrank F (weightSpace i α) : ℤ) : ℝ) * ⟪Rr.charVector α, y⟫ := by
    intro P _ y
    rw [← Rr.charVectorHom_apply, map_sum, sum_inner]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [map_zsmul, charVectorHom_apply, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left]
  set c : characterLattice A₀ → ℝ :=
    fun α => ((Module.finrank F (weightSpace i α) : ℤ) : ℝ) with hc
  set mW : E → ℝ := fun β => ∑ α ∈ Wc.filter (fun α => Rr.charVector α = β), c α with hmW
  have hfib : ∀ (Q : E → Prop) [DecidablePred Q] (h : E → ℝ),
      ∑ β ∈ (Wc.image Rr.charVector).filter Q, mW β * h β =
        ∑ α ∈ Wc.filter (fun α => Q (Rr.charVector α)), c α * h (Rr.charVector α) :=
    fun Q _ h => sum_image_fibre_mul Wc Rr.charVector c Q h
  refine Rr.exists_neg_eq_smul_of_rootWeights f hS hS' hv (Wc.image Rr.charVector) mW ?_ ?_ ?_
    hH ?_ ?_ ?_ hcentral
  · intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ
    exact Finset.sum_pos' (fun α' hα' => (hcpos α' (Finset.mem_filter.1 hα').1).le)
      ⟨α, Finset.mem_filter.2 ⟨hα, rfl⟩, hcpos α hα⟩
  · intro β hβ
    rcases (Rr.roots β).1 hβ with hp | ⟨hs, χ, hχ, hpair⟩
    · right
      intro y hy
      have h0 : β ∈ Rr.spaceᗮ := Rr.padSpan ▸ Submodule.subset_span hp
      exact Submodule.inner_left_of_mem_orthogonal (Rr.subtorusSpace_le_space f hy) h0
    · left
      have hχW : χ ∈ Wc := (hWc_mem χ).2 (mem_relativeRoots.1 hχ).2
      exact Finset.mem_image.2 ⟨χ, hχW, (Rr.eq_charVector hs hpair).symm⟩
  · intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ
    by_cases h0 : α = 0
    · right
      intro y _
      rw [h0, ← Rr.charVectorHom_apply, map_zero, inner_zero_left]
    · left
      exact (Rr.roots _).2 (Or.inr ⟨Rr.charVector_mem α, α,
        mem_relativeRoots.2 ⟨h0, (hWc_mem α).1 hα⟩, fun ν => Rr.inner_charVector α ν⟩)
  · intro q hqv hq k
    have hiff : ∀ α, ⟪Rr.charVector α, Rr.vector (q ≫ f)⟫ = (k : ℝ) ↔
        (q ≫ f) ≫ α = (gmEndEquiv F).symm k := by
      intro α
      rw [Rr.inner_charVector, Int.cast_inj, latticePairing_apply, AddEquiv.eq_symm_apply]
    rw [hfib, Finset.filter_congr (fun α _ => hiff α),
      ← hinner (fun α => (q ≫ f) ≫ α = (gmEndEquiv F).symm k)]
    exact hkill q hqv hq _ _ (hvec _)
  · intro q hqv _ k
    have hiff : ∀ α, ⟪Rr.charVector α, Rr.vector (q ≫ f)⟫ = (k : ℝ) ↔
        (q ≫ f) ≫ α = (gmEndEquiv F).symm k := by
      intro α
      rw [Rr.inner_charVector, Int.cast_inj, latticePairing_apply, AddEquiv.eq_symm_apply]
    rw [hfib, Finset.filter_congr (fun α _ => hiff α),
      ← hinner (fun α => (q ≫ f) ≫ α = (gmEndEquiv F).symm k)]
    exact hrefl q hqv _ _ (Rr.charVector_mem _) (hvec _)
  · intro τ hτ hτS
    have hiff : ∀ α, 0 < ⟪Rr.charVector α, Rr.vector (τ ≫ f)⟫ ↔
        0 < latticePairing A₀ α (τ ≫ f) := by
      intro α
      rw [Rr.inner_charVector, Int.cast_pos]
    rw [hfib, Finset.filter_congr (fun α _ => hiff α),
      ← hinner (fun α => 0 < latticePairing A₀ α (τ ≫ f))]
    exact hsign τ hτ hτS _ (hvec _)

end RootRealization

section Side

attribute [local instance] twistedHeightTopology

/-- **Positivity of the negative heights on one side.** -/
theorem TwistedHeightData.exists_neg_height_eq_smul
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
    {Rr : RootRealization i R} {m : M ⟶ G} {δ : G ≅ G} {δM : M ⟶ M}
    {θV : rationalPoints M ≃* rationalPoints M} (hG : IsConnectedReductive G)
    (hR : Rr.RealizesReflections) (V : LeviTorus Rr m δ.hom θV)
    (hlevi : IsLeviSpace R (Rr.subtorusSpace V.f))
    (D : TwistedHeightData B U M R (Rr.subtorusSpace V.f))
    (hm : m ≫ δ.hom = δM ≫ m) (hθ : ∀ x, D.θ x = rationalPoints.map δM x)
    (hembed : D.embedM = rationalPoints.map m) (hpair : Rr.RealizesPairing V.f V.fM D.pair)
    (hU : Rr.RealizesUnipotent V.f D.N)
    (hK : ∀ ν : cocharacterLattice V.torus, Dynamic.AdjointIntegralPosition U.K
      (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom V.f ≫ i))
    (hcentral : ∀ S ∈ parabolics R (Rr.subtorusSpace V.f),
      ∀ S' ∈ parabolics R (Rr.subtorusSpace V.f), ∀ n ∈ D.N S',
        ∀ z ∈ Rr.subtorusSpace V.f, (∀ β ∈ R, ⟪β, z⟫ = 0) → ⟪z, (D.height n S : E)⟫ = 0) :
    ∀ S ∈ parabolics R (Rr.subtorusSpace V.f), ∀ S' ∈ parabolics R (Rr.subtorusSpace V.f),
      ∀ v : Rr.subtorusSpace V.f, IsAdjacentAlong R (Rr.subtorusSpace V.f) S S' v →
        ∀ n ∈ D.N S', ∃ r : ℝ, 0 ≤ r ∧ -D.height n S = r • v := by
  have : Smooth G.X.hom := hG.smooth
  have : LocallyOfFiniteType G.X.hom := inferInstance
  intro S hS S' hS' v hv n hn
  obtain ⟨r, hr, h⟩ := Rr.exists_neg_eq_smul_of_weightPairings V.f hS hS' hv
    (D.height n S).2
    (fun q hqv hq β d hd => D.inner_height_eq_zero_of_wall hG V hm hθ hembed hpair hU hS hS'
      hv q hqv hq β hd hn)
    (fun q hqv β d hdsp hd => Rr.inner_eq_zero_of_wall hG hR V.f hlevi hS hv q hqv β hdsp hd)
    (fun τ hτ hτS d hd => D.inner_height_nonpos_of_regular hG V hm hθ hembed hpair hU hK hS hS'
      τ hτ hτS hd hn)
    (hcentral S hS S' hS' n hn)
  exact ⟨r, hr, Subtype.ext (by simpa using h)⟩

end Side

end Langlands.Endoscopy.Weighted
