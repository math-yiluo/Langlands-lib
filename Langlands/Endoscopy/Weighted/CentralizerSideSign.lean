import Langlands.Endoscopy.Weighted.CentralizerSideCharacter
import Langlands.Endoscopy.Weighted.CentralizerDirection
import Langlands.Endoscopy.Weighted.CentralizerWall
import Langlands.GroupScheme.Dynamic.IwasawaDeterminantSignProof
import Langlands.GroupScheme.Dynamic.CentralizerDeterminantRestriction
import Langlands.GroupScheme.Dynamic.BaseRepresentabilityProof

/-! # The sign of the height pairing at a regular cocharacter

For one side of the descent of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.3,
with twisted height data `D` over the space of a Levi torus `V`, let `τ` be a regular cocharacter
of `V` whose positive roots form the chamber `S`, and `d` a vector computing the sum of the
weights of the torus `A₀` on `Lie G` that are positive on `τ`, counted with multiplicity. The
theorem `TwistedHeightData.inner_height_nonpos_of_regular` shows `⟪d, H_S(n)⟫ ≤ 0` for every
point `n` of the unipotent subgroup `N(S')` of any chamber `S'` (Arthur, Invent. Math. 32
(1976), Lemma 3.6, sign of the Iwasawa height). -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w

attribute [local instance] twistedHeightTopology

/-- **The sign of the height pairing at a regular cocharacter**. Let `τ` be a regular
cocharacter of the Levi torus with chamber `S`, and `d` a vector with `⟪d, ν⟫ = ⟨∑_{⟨α, τ⟩ > 0} dim 𝔤_α · α, ν⟩` for the cocharacters `ν`
of `A₀`. If the hyperspecial subgroup `U.K` is in integral adjoint position with every
cocharacter of the Levi torus, then `⟪d, H_S(n)⟫ ≤ 0` for every `n ∈ N(S')`. -/
theorem TwistedHeightData.inner_height_nonpos_of_regular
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
    (hK : ∀ ν : cocharacterLattice V.torus, Dynamic.AdjointIntegralPosition U.K
      (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom V.f ≫ i))
    {S S' : Finset E} (hS : S ∈ parabolics R (Rr.subtorusSpace V.f))
    (hS' : S' ∈ parabolics R (Rr.subtorusSpace V.f))
    (τ : cocharacterLattice V.torus)
    (hτ : IsRegular R (Rr.subtorusSpace V.f) (Rr.vector (τ ≫ V.f)))
    (hτS : posSet R (Rr.vector (τ ≫ V.f)) = S) {d : E}
    (hd : ∀ ν : cocharacterLattice A₀, ⟪d, Rr.vector ν⟫ =
      (latticePairing A₀ (∑ᶠ (α : characterLattice A₀) (_ : 0 < latticePairing A₀ α (τ ≫ V.f)),
        (Module.finrank F (weightSpace i α) : ℤ) • α) ν : ℝ))
    {n : rationalPoints G} (hn : n ∈ D.N S') :
    ⟪d, (D.height n S : E)⟫ ≤ 0 := by
  classical
  have : Smooth G.X.hom := hG.smooth
  have hgh : ∀ ν : cocharacterLattice V.torus, CommGroupScheme.groupHom (ν ≫ V.f) =
      CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom V.f := fun _ => rfl
  -- the dynamic subgroups of `χ = i ∘ f ∘ τ`
  set χ := CommGroupScheme.groupHom τ ≫ CommGroupScheme.groupHom V.f ≫ i with hχ
  obtain ⟨⟨P, iP, hPc, -, hP⟩, ⟨Uχ, iU, hUc, hUl, hUr⟩, ⟨Z, iZ, hZc, -, hZ⟩⟩ :=
    dynamicBaseRepresentability _ G χ
  have : IsClosedImmersion iU.hom.hom.left := hUc
  have : IsAffineHom Uχ.X.hom := by
    rw [← Over.w iU.hom.hom]
    infer_instance
  have : IsClosedImmersion iP.hom.hom.left := hPc
  have : IsAffineHom P.X.hom := by
    rw [← Over.w iP.hom.hom]
    infer_instance
  have : IsAffine P.X.left := isAffine_of_isAffineHom P.X.hom
  have : IsClosedImmersion iZ.hom.hom.left := hZc
  have : IsAffineHom Z.X.hom := by
    rw [← Over.w iZ.hom.hom]
    infer_instance
  have : IsAffine Z.X.left := isAffine_of_isAffineHom Z.X.hom
  have : LocallyOfFiniteType Uχ.X.hom := inferInstance
  let c := Lie.finiteCoordinates Uχ
  -- the torus `A₀` lies in the centralizer of `χ`
  have hcent : SubgroupFunctor.range i ≤ Dynamic.centralizer χ := by
    have h := range_le_centralizer_groupHom_comp i (τ ≫ V.f)
    rwa [hgh, Category.assoc] at h
  let s : A₀.toGrp ⟶ Z := hZ.liftOfLE i hcent
  have hs : s ≫ iZ = i := hZ.liftOfLE_comp _ _
  -- the determinant character of `Z(χ)` on `Lie U(χ)`
  let ψ := (Dynamic.centralizerAdjointAction hZ hUr).determinantCharacter c
  have hχδ : χ ≫ δ.hom = χ := by
    simp only [hχ, Category.assoc]
    rw [V.fixed]
  have hψ : ∀ eZ : Z ⟶ Z, eZ ≫ iZ = iZ ≫ δ.hom → eZ ≫ ψ.toMul = ψ.toMul := fun eZ heZ =>
    Dynamic.centralizerDeterminantCharacter_invariant hZ hUr δ hχδ eZ heZ c
  obtain ⟨φ, hφ, χM, hχM, hpairχ⟩ := TwistedHeightData.exists_fixedCharacter_pair_eq_inner V D hm hθ hpair τ hZ s hs ψ hψ
  have hrest : restrictCharacter s ψ =
      ∑ᶠ (α : characterLattice A₀) (_ : 0 < latticePairing A₀ α (τ ≫ V.f)),
        (Module.finrank F (weightSpace i α) : ℤ) • α := by
    have h := Dynamic.centralizerDeterminantCharacter_restrict hZ hUr c Rr.split s (τ ≫ V.f)
      (by rw [hs, hgh, Category.assoc])
    rw [hs] at h
    exact h
  have hHpair : D.pair χM (D.height n S) = ⟪d, (D.height n S : E)⟫ :=
    hpairχ d (fun ν => by rw [hd ν, hrest]) _ (D.height n S).2
  -- the chamber subgroups as unipotent subgroups
  obtain ⟨τ', hτ', hτ'S⟩ := Rr.exists_regular_cocharacter V.f hS'
  set χ' := CommGroupScheme.groupHom τ' ≫ CommGroupScheme.groupHom V.f ≫ i with hχ'
  have hNS : D.N S = (Dynamic.unipotent χ).rationalPoints := by
    rw [← hτS, hU τ hτ, hgh, Category.assoc]
  have hNS' : D.N S' = (Dynamic.unipotent χ').rationalPoints := by
    rw [← hτ'S, hU τ' hτ', hgh, Category.assoc]
  -- the Iwasawa factorization along `S`
  obtain ⟨x, u, hu, k, hk, rfl⟩ := D.factor S hS n
  have hle : SubgroupFunctor.range χ' ≤ Dynamic.parabolic χ := by
    intro T y hy
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.1 hy
    apply Dynamic.centralizer_le_parabolic
    apply hcent
    refine SubgroupFunctor.mem_range.2
      ⟨t ≫ (CommGroupScheme.groupHom τ' ≫ CommGroupScheme.groupHom V.f).hom.hom, ?_⟩
    simp only [hχ', Grp.comp_hom_hom, Category.assoc]
  have hν : hP.liftOfLE χ' hle ≫ iP = χ' := hP.liftOfLE_comp _ _
  have heq : u * D.embedM x * k = u * rationalPoints.map iZ (rationalPoints.map φ x) * k := by
    have hmap : rationalPoints.map iZ (rationalPoints.map φ x) = rationalPoints.map m x := by
      rw [← hφ]
      change (x ≫ φ.hom.hom) ≫ iZ.hom.hom = x ≫ (φ ≫ iZ).hom.hom
      rw [Grp.comp_hom_hom, Category.assoc]
    rw [hmap, hembed]
  have hsign := Dynamic.iwasawaDeterminantSign hP hZ hUr c (hP.liftOfLE χ' hle) hν U.K (hK τ')
    _ (hNS' ▸ hn) u (hNS ▸ hu) (rationalPoints.map φ x) k hk heq
  have hχx : LocalField.residueNormalizedAbsoluteValue F
      (rationalCharacterEval χM.val x : F) ≤ 1 := by
    rw [hχM, rationalCharacterEval_characterRestrict]
    exact hsign
  rw [← hHpair]
  exact D.pair_height_nonpos hS hu x hk χM hχx

end Langlands.Endoscopy.Weighted
