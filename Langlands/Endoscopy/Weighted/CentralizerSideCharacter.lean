import Langlands.Endoscopy.Weighted.CentralizerRealization
import Langlands.GroupScheme.Dynamic.CentralizerDeterminantAutomorphism

/-! # Fixed characters of the Levi factor from characters of a dynamic centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w

attribute [local instance] twistedHeightTopology

/-- **Characters of `Z(μ)` give fixed characters of the Levi factor.** Let `V` be a Levi torus of
`m : M → G` and `μ = ν₀ ∘ f ∘ i` a cocharacter of `G` through `V`, with centralizer `Z(μ)`
represented by `iZ` and `s : A₀ → Z(μ)` a factorization of `i`. Let `ψ` be a character of
`Z(μ)` fixed by every endomorphism of `Z(μ)` lying over `δ`. Then `m` factors as `φ` through
`iZ`, the restriction `ψ ∘ φ` is a `θ`-fixed character of `M`, and its height pairing with every
vector of the subtorus space is the inner product with any vector `d` computing the restriction
of `ψ` to `A₀`. -/
theorem TwistedHeightData.exists_fixedCharacter_pair_eq_inner
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
    {Rr : RootRealization i R} {m : M ⟶ G} {δ : G ≅ G} {δM : M ⟶ M}
    {θV : rationalPoints M ≃* rationalPoints M} (V : LeviTorus Rr m δ.hom θV)
    (D : TwistedHeightData B U M R (Rr.subtorusSpace V.f))
    (hm : m ≫ δ.hom = δM ≫ m) (hθ : ∀ x, D.θ x = rationalPoints.map δM x)
    (hpair : Rr.RealizesPairing V.f V.fM D.pair)
    (ν₀ : cocharacterLattice V.torus) {Z : GroupScheme (Spec (CommRingCat.of F))}
    {iZ : Z ⟶ G}
    (hZ : (Dynamic.centralizer (CommGroupScheme.groupHom ν₀ ≫ CommGroupScheme.groupHom V.f ≫
      i)).IsRepresentedBy iZ)
    (s : A₀.toGrp ⟶ Z) (hs : s ≫ iZ = i) (ψ : rationalCharacters Z)
    (hψ : ∀ eZ : Z ⟶ Z, eZ ≫ iZ = iZ ≫ δ.hom → eZ ≫ ψ.toMul = ψ.toMul) :
    ∃ φ : M ⟶ Z, φ ≫ iZ = m ∧ ∃ χ : fixedCharacters M D.θ, χ.val = characterRestrict φ ψ ∧
      ∀ d : E, (∀ ν : cocharacterLattice A₀,
          ⟪d, Rr.vector ν⟫ = (latticePairing A₀ (restrictCharacter s ψ) ν : ℝ)) →
        ∀ (H : E) (hH : H ∈ Rr.subtorusSpace V.f), D.pair χ ⟨H, hH⟩ = ⟪d, H⟫ := by
  -- The Levi factor `M = Z_G(A)` lies in the centralizer of `μ = ν₀ ∘ f ∘ i`.
  have hle : SubgroupFunctor.range m ≤ Dynamic.centralizer
      (CommGroupScheme.groupHom ν₀ ≫ CommGroupScheme.groupHom V.f ≫ i) :=
    V.centralizer.2.le.trans (torusCentralizer_le_dynamicCentralizer _ _)
  let φ : M ⟶ Z := hZ.liftOfLE m hle
  have hφ : φ ≫ iZ = m := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp hZ m hle
  -- `δ` fixes `μ`, so `iZ ≫ δ` factors through `iZ` as an endomorphism `eZ` of `Z`.
  have hδ : (CommGroupScheme.groupHom ν₀ ≫ CommGroupScheme.groupHom V.f ≫ i) ≫ δ.hom =
      CommGroupScheme.groupHom ν₀ ≫ CommGroupScheme.groupHom V.f ≫ i := by
    rw [Category.assoc, Category.assoc, V.fixed]
  have hleZ := Dynamic.range_comp_le_centralizer_of_fixed hZ δ.hom hδ
  let eZ : Z ⟶ Z := hZ.liftOfLE (iZ ≫ δ.hom) hleZ
  have heZ : eZ ≫ iZ = iZ ≫ δ.hom :=
    SubgroupFunctor.IsRepresentedBy.liftOfLE_comp hZ (iZ ≫ δ.hom) hleZ
  have hcomm : δM ≫ φ = φ ≫ eZ := hZ.hom_ext (by
    rw [Category.assoc, Category.assoc, hφ, heZ, ← Category.assoc, hφ, hm])
  -- The restriction `ψ ∘ φ` is fixed by `δM`, hence by `θ`.
  have hfix : characterRestrict δM (characterRestrict φ ψ) = characterRestrict φ ψ := by
    change Additive.ofMul (δM ≫ φ ≫ ψ.toMul) = Additive.ofMul (φ ≫ ψ.toMul)
    rw [← Category.assoc, hcomm, Category.assoc, hψ eZ heZ]
  let χ : fixedCharacters M D.θ := ⟨characterRestrict φ ψ, fun x => by
    rw [hθ, ← rationalCharacterEval_characterRestrict, hfix]⟩
  refine ⟨φ, hφ, χ, rfl, fun d hd H hH => ?_⟩
  -- On `A`, the restriction of `ψ ∘ φ` is the restriction of `ψ ∘ s` along `f`.
  have hfM : V.fM ≫ φ = CommGroupScheme.groupHom V.f ≫ s :=
    hZ.hom_ext (by rw [Category.assoc, hφ, V.inLevi, Category.assoc, hs])
  have hgen : ∀ ν : cocharacterLattice V.torus,
      D.pair χ ⟨Rr.vector (ν ≫ V.f), Rr.vector_mem_subtorusSpace V.f ν⟩ =
        ⟪d, Rr.vector (ν ≫ V.f)⟫ := by
    intro ν
    rw [hpair χ ν, hd (ν ≫ V.f), latticePairing_apply, latticePairing_apply]
    congr 2
    change ν ≫ Additive.ofMul (V.fM ≫ φ ≫ ψ.toMul) =
      (ν ≫ V.f) ≫ Additive.ofMul (s ≫ ψ.toMul)
    rw [← Category.assoc V.fM, hfM]
    rfl
  -- Both sides are linear in `H`, and they agree on the spanning vectors of the subtorus space.
  refine Submodule.span_induction
    (p := fun H hH => D.pair χ ⟨H, hH⟩ = ⟪d, H⟫) ?_ ?_ ?_ ?_ hH
  · rintro _ ⟨ν, rfl⟩
    exact hgen ν
  · change D.pair χ 0 = ⟪d, (0 : E)⟫
    rw [map_zero, inner_zero_right]
  · intro x y hx hy ihx ihy
    change D.pair χ (⟨x, hx⟩ + ⟨y, hy⟩) = ⟪d, x + y⟫
    rw [map_add, ihx, ihy, inner_add_right]
  · intro a x hx ihx
    change D.pair χ (a • ⟨x, hx⟩) = ⟪d, a • x⟫
    rw [map_smul, ihx, real_inner_smul_right, smul_eq_mul]

end Langlands.Endoscopy.Weighted
