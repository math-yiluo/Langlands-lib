import Langlands.Endoscopy.Weighted.CentralizerSideCharacter
import Langlands.Endoscopy.Weighted.CentralizerDirection
import Langlands.Endoscopy.Weighted.CentralizerPositivityCentral
import Langlands.GroupScheme.Dynamic.ParabolicCharacterWeight
import Langlands.GroupScheme.Rational.UnipotentParabolicContainment
import Langlands.GroupScheme.Rational.CentralizerRootSupport
import Langlands.GroupScheme.Dynamic.BaseRepresentabilityProof

/-! # Heights of unipotent points along a wall cocharacter

Let `S` and `S'` be chambers of the subtorus space of a Levi torus, adjacent along `v`, and let
`q` be a cocharacter of the Levi torus whose vector lies in the closed common wall of the two
chambers. The weight-fibre determinant of the centralizer `Z(q)` at a weight `β` of `q` extends
to the dynamic parabolic `P(q)`, which contains the unipotent groups of both chambers. Hence the
vector computing its restriction to the maximal split torus is orthogonal to the height in `S`
of every point of the unipotent group of `S'`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w

attribute [local instance] twistedHeightTopology

namespace RootRealization

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  (Rr : RootRealization i R) {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- **Root signs at a wall cocharacter.** Let `S` and `S'` be chambers of the subtorus space of
`f : A → A₀`, adjacent along `v`, and let `q` be a cocharacter of `A` whose vector is orthogonal
to `v` and has the weak signs of `S` on the roots whose restriction is not a multiple of `v`. Let
`τ` be a regular cocharacter of `A` whose chamber is `S` or `S'`. Then every relative root of `A₀`
that is nonnegative on `τ` is nonnegative on `q`. -/
theorem latticePairing_nonneg_of_wall (f : A ⟶ A₀) {S S' : Finset E}
    {v : Rr.subtorusSpace f} (hv : IsAdjacentAlong R (Rr.subtorusSpace f) S S' v)
    (q : cocharacterLattice A) (hqv : ⟪(v : E), Rr.vector (q ≫ f)⟫ = 0)
    (hq : ∀ α ∈ R, (∀ t : ℝ, restrictedRoot (Rr.subtorusSpace f) α ≠ t • v) →
      (α ∈ S → 0 ≤ ⟪α, Rr.vector (q ≫ f)⟫) ∧ (α ∉ S → ⟪α, Rr.vector (q ≫ f)⟫ ≤ 0))
    (τ : cocharacterLattice A) (hτ : IsRegular R (Rr.subtorusSpace f) (Rr.vector (τ ≫ f)))
    (hτS : posSet R (Rr.vector (τ ≫ f)) = S ∨ posSet R (Rr.vector (τ ≫ f)) = S') :
    ∀ χ ∈ relativeRoots i, 0 ≤ latticePairing A₀ χ (τ ≫ f) →
      0 ≤ latticePairing A₀ χ (q ≫ f) := by
  intro χ hχ hτχ
  -- The root `α ∈ R` realizing `χ`.
  obtain ⟨α, hαR, hα⟩ := Rr.exists_root_of_mem_relativeRoots hχ
  have hαν : ∀ ν : cocharacterLattice A₀, ⟪α, Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ) := by
    intro ν
    rw [vector, hα]
    simp
  have hqa := Rr.vector_mem_subtorusSpace f q
  suffices h : 0 ≤ ⟪α, Rr.vector (q ≫ f)⟫ by
    rw [hαν] at h
    exact_mod_cast h
  have hτα : 0 ≤ ⟪α, Rr.vector (τ ≫ f)⟫ := by
    rw [hαν]
    exact_mod_cast hτχ
  rcases hτα.lt_or_eq with hpos | hzero
  · by_cases hmult : ∃ t : ℝ, restrictedRoot (Rr.subtorusSpace f) α = t • v
    · -- A multiple of `v` vanishes on the wall vector.
      obtain ⟨t, ht⟩ := hmult
      have h0 : ⟪α, Rr.vector (q ≫ f)⟫ = 0 := by
        rw [← inner_restrictedRoot_of_mem α hqa, ht, Submodule.coe_smul, real_inner_smul_left,
          hqv, mul_zero]
      exact h0.ge
    · -- Otherwise `α` is positive on the chamber of `τ`, hence lies in `S`.
      push Not at hmult
      have hαpos : α ∈ posSet R (Rr.vector (τ ≫ f)) := Finset.mem_filter.2 ⟨hαR, hpos⟩
      have hαS : α ∈ S := by
        rcases hτS with h | h
        · exact h ▸ hαpos
        · exact (hv.2.2 α hαR hmult).2 (h ▸ hαpos)
      exact (hq α hαR hmult).1 hαS
  · -- A root vanishing at the regular vector `τ` vanishes on the whole subtorus space.
    have h0 : restrictedRoot (Rr.subtorusSpace f) α = 0 := by
      by_contra hne
      exact hτ.2 α hαR hne hzero.symm
    exact (inner_eq_zero_of_restrictedRoot_eq_zero h0 hqa).ge

end RootRealization

/-- **Heights along a wall cocharacter.** Let `V` be a Levi torus with height data `D`
realizing the pairing and the unipotent groups, `S`, `S'` chambers of its subtorus space adjacent
along `v`, and `q` a cocharacter of the Levi torus whose vector `x_q` is orthogonal to `v` and has
the weak signs of `S` on the roots that are not multiples of `v`. Let `d` be a vector computing
the character `∑_{(q ∘ f) ∘ α = β} dim 𝔤_α · α` of `A₀`. Then `d` is orthogonal to the height
in `S` of every point of the unipotent group of `S'`. -/
theorem TwistedHeightData.inner_height_eq_zero_of_wall
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {X : Type v} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
    {Rr : RootRealization i R} {m : M ⟶ G} {δ : G ≅ G} {δM : M ⟶ M}
    {θV : rationalPoints M ≃* rationalPoints M} (hG : IsConnectedReductive G)
    (V : LeviTorus Rr m δ.hom θV) (D : TwistedHeightData B U M R (Rr.subtorusSpace V.f))
    (hm : m ≫ δ.hom = δM ≫ m) (hθ : ∀ x, D.θ x = rationalPoints.map δM x)
    (hembed : D.embedM = rationalPoints.map m) (hpair : Rr.RealizesPairing V.f V.fM D.pair)
    (hU : Rr.RealizesUnipotent V.f D.N)
    {S S' : Finset E} (hS : S ∈ parabolics R (Rr.subtorusSpace V.f))
    (hS' : S' ∈ parabolics R (Rr.subtorusSpace V.f)) {v : Rr.subtorusSpace V.f}
    (hv : IsAdjacentAlong R (Rr.subtorusSpace V.f) S S' v)
    (q : cocharacterLattice V.torus) (hqv : ⟪(v : E), Rr.vector (q ≫ V.f)⟫ = 0)
    (hq : ∀ α ∈ R, (∀ t : ℝ, restrictedRoot (Rr.subtorusSpace V.f) α ≠ t • v) →
      (α ∈ S → 0 ≤ ⟪α, Rr.vector (q ≫ V.f)⟫) ∧ (α ∉ S → ⟪α, Rr.vector (q ≫ V.f)⟫ ≤ 0))
    (β : characterLattice (Gm (Spec (CommRingCat.of F)))) {d : E}
    (hd : ∀ ν : cocharacterLattice A₀, ⟪d, Rr.vector ν⟫ =
      (latticePairing A₀ (∑ᶠ (α : characterLattice A₀) (_ : (q ≫ V.f) ≫ α = β),
        (Module.finrank F (weightSpace i α) : ℤ) • α) ν : ℝ))
    {n : rationalPoints G} (hn : n ∈ D.N S') :
    ⟪d, (D.height n S : E)⟫ = 0 := by
  classical
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have hμ : CommGroupScheme.groupHom (q ≫ V.f) ≫ i =
      CommGroupScheme.groupHom q ≫ CommGroupScheme.groupHom V.f ≫ i := by
    rw [← Category.assoc]
    rfl
  -- The dynamic parabolic `P` and centralizer `Z` of `μ = q ∘ f ∘ i`; `A₀` lies in `Z`.
  obtain ⟨⟨P, iP, -, -, hP⟩, -, ⟨Z, iZ, hZcl, -, hZ⟩⟩ :=
    dynamicBaseRepresentability _ G (CommGroupScheme.groupHom (q ≫ V.f) ≫ i)
  have : IsClosedImmersion iZ.hom.hom.left := hZcl
  have : IsAffineHom Z.X.hom := by
    rw [← iZ.hom.hom.w]
    infer_instance
  have hle : SubgroupFunctor.range i ≤
      Dynamic.centralizer (CommGroupScheme.groupHom (q ≫ V.f) ≫ i) :=
    range_le_centralizer_groupHom_comp i (q ≫ V.f)
  let s : A₀.toGrp ⟶ Z := hZ.liftOfLE i hle
  have hs : s ≫ iZ = i := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp hZ i hle
  -- The weight-fibre character `ψ` of `Z` at `β`; `d` computes its restriction to `A₀`.
  have hcen : IsCentral (CommGroupScheme.groupHom (q ≫ V.f) ≫ s) :=
    (isCentral_comp_iff_le_dynamicCentralizer hZ s hs (q ≫ V.f)).2 le_rfl
  let ψ : rationalCharacters Z :=
    weightFibreCharacter iZ (CommGroupScheme.groupHom (q ≫ V.f) ≫ s) isSplitTorus_gm hcen β
  have hres := weightFibreCharacter_restrict iZ (CommGroupScheme.groupHom (q ≫ V.f) ≫ s)
    isSplitTorus_gm hcen β A₀ s (q ≫ V.f) Rr.split rfl
  rw [hs] at hres
  have hdψ : ∀ ν : cocharacterLattice A₀, ⟪d, Rr.vector ν⟫ =
      (latticePairing A₀ (restrictCharacter s ψ) ν : ℝ) := by
    intro ν
    rw [hd ν, ← hres]
    rfl
  -- `ψ` is fixed by the endomorphisms of `Z` lying over `δ`, which fixes `μ`.
  have he : (CommGroupScheme.groupHom (q ≫ V.f) ≫ i) ≫ δ.hom =
      CommGroupScheme.groupHom (q ≫ V.f) ≫ i := by
    rw [hμ, Category.assoc, Category.assoc, V.fixed]
  have haμ : (CommGroupScheme.groupHom (q ≫ V.f) ≫ s) ≫ iZ =
      CommGroupScheme.groupHom (q ≫ V.f) ≫ i := by
    rw [Category.assoc, hs]
  have hψ : ∀ eZ : Z ⟶ Z, eZ ≫ iZ = iZ ≫ δ.hom → eZ ≫ ψ.toMul = ψ.toMul := fun eZ heZ =>
    Dynamic.weightFibreCharacter_invariant hZ δ he eZ heZ _ isSplitTorus_gm hcen haμ β
  -- The fixed character `χ = ψ ∘ φ` of the Levi factor pairs with heights through `d`.
  have hZ' : (Dynamic.centralizer (CommGroupScheme.groupHom q ≫ CommGroupScheme.groupHom V.f ≫
      i)).IsRepresentedBy iZ := hμ ▸ hZ
  obtain ⟨φ, hφ, χ, hχψ, hχd⟩ :=
    TwistedHeightData.exists_fixedCharacter_pair_eq_inner V D hm hθ hpair q hZ' s hs ψ hψ
  have hpairχ := hχd d hdψ
  -- The absolute value of `ψ`, extended to the parabolic `P`.
  obtain ⟨wt, hwtZ, hwtK, hwtU⟩ :=
    Dynamic.exists_parabolicCharacterWeight hP hZ ψ U.K U.isCompact
  have hleP : SubgroupFunctor.range i ≤
      Dynamic.parabolic (CommGroupScheme.groupHom (q ≫ V.f) ≫ i) :=
    hle.trans (Dynamic.centralizer_le_parabolic _)
  let sP : A₀.toGrp ⟶ P := hP.liftOfLE i hleP
  have hsP : sP ≫ iP = i := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp hP i hleP
  -- The unipotent groups of `S` and `S'` lie in `P`, and `wt` is trivial on them.
  have hNP : ∀ T : Finset E, T ∈ parabolics R (Rr.subtorusSpace V.f) → (T = S ∨ T = S') →
      ∀ u ∈ D.N T, ∃ p, rationalPoints.map iP p = u ∧ wt p = 1 := by
    intro T hT hTS u hu
    obtain ⟨τ, hτreg, hτT⟩ := Rr.exists_regular_cocharacter V.f hT
    have hu' : u ∈
        (Dynamic.unipotent (CommGroupScheme.groupHom (τ ≫ V.f) ≫ i)).rationalPoints := by
      rw [← hU τ hτreg, hτT]
      exact hu
    have hUP := RelativeRoot.unipotent_le_parabolic_of_nonnegative_rootSupport Rr.split i
      (τ ≫ V.f) (q ≫ V.f)
      (Rr.latticePairing_nonneg_of_wall V.f hv q hqv hq τ hτreg (by rw [hτT]; exact hTS))
    have huP : u ∈
        (Dynamic.parabolic (CommGroupScheme.groupHom (q ≫ V.f) ≫ i)).rationalPoints :=
      hUP _ hu'
    rw [SubgroupFunctor.rationalPoints_eq_range hP] at huP
    obtain ⟨p, rfl⟩ := MonoidHom.mem_range.1 huP
    refine ⟨p, rfl, hwtU (CommGroupScheme.groupHom (τ ≫ V.f) ≫ sP) p ?_⟩
    rw [Category.assoc, hsP]
    exact hu'
  -- The Levi factor maps to `P` through `Z`, where `wt` is the absolute value of `χ`.
  have hpz : ∀ x : rationalPoints M,
      rationalPoints.map iP (rationalPoints.map (Dynamic.centralizerToParabolic hP hZ)
        (rationalPoints.map φ x)) = rationalPoints.map iZ (rationalPoints.map φ x) := by
    intro x
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Dynamic.centralizerToParabolic_comp]
  have key : D.pair χ (D.height n S) = 0 := by
    refine TwistedHeightData.pair_height_eq_zero_of_hom D hS (rationalPoints.map iP) wt
      (hNP S hS (Or.inl rfl)) (hNP S' hS' (Or.inr rfl)) (fun p hp => hwtK p hp) χ
      (fun x => ⟨rationalPoints.map (Dynamic.centralizerToParabolic hP hZ)
        (rationalPoints.map φ x), ?_, ?_⟩) hn
    · rw [hembed, hpz]
      simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, hφ]
    · rw [hwtZ _ _ (hpz x), hχψ, rationalCharacterEval_characterRestrict]
  rw [← hpairχ _ (D.height n S).2]
  exact key

end Langlands.Endoscopy.Weighted
