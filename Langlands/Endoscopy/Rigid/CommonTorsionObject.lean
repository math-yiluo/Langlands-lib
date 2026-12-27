import Langlands.Endoscopy.Rigid.TorsionDualElement
import Langlands.Endoscopy.Rigid.TorsionObjectHom
import Langlands.Endoscopy.Rigid.PointQuotientLift
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # A common torsion object for two objects of `𝒯`

Let `X₁ = [Z₁ → S₁]`, `X₂ = [Z₂ → S₂]` be valid objects of Kaletha's category `𝒯`, let
`φ : S₂_K → S₁_K` be a homomorphism over `K`, and let `P` be a Galois-stable set of pairs
`(x₁, x₂)` of `K`-points with `x₁ · φ(x₂) = 1`. The quotient `p : S₁ × S₂ → V` of the product by
the points `x₁ x₂` (`exists_productQuotient`) carries the homomorphism
`(s₁, s₂) ↦ s₁ · φ(s₂)` to a homomorphism `ρ : V_K → S₁_K`. For `N` killing `Z₁` and `Z₂`, the
two factor maps extend to morphisms of `𝒯` from `X₁` and `X₂` to `[V[N] → V]`, and dual elements
`ṡ₁`, `ṡ₂` related by the descent `φ̄` of `φ` come from one dual element of `[V[N] → V]`,
provided `ṡ₁` is trivial on the cocharacters `x` with `k x = (σ ν₂) φ - σ(ν₂ φ)` for the `ν₂`
whose pairings with the characters trivial on the second components of `P` are divisible by `k`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Points

/-- The first projection of the base change of `S₁ × S₂` sends the point `x₁ x₂` to `x₁`. -/
theorem baseChange_prodFst_productPoint (S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F)))
    (x₁ : affinePoints S₁.toGrp (CommAlgCat.of F K)) (x₂ : affinePoints S₂.toGrp (CommAlgCat.of F K)) :
    rationalPoints.map (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodFst S₁ S₂)))
      ((basePointsEquiv F K (CommGroupScheme.prod S₁ S₂)).symm
        (affinePointsTarget S₁.toGrp (CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂))
            (CommAlgCat.of F K) x₁ *
          affinePointsTarget S₂.toGrp (CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂))
            (CommAlgCat.of F K) x₂)) =
      (basePointsEquiv F K S₁).symm x₁ := by
  apply (basePointsEquiv F K S₁).injective
  rw [basePointsEquiv_map_baseChange, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    map_mul]
  simp only [affinePointsTarget_apply]
  rw [← comp_groupHom_comp, ← comp_groupHom_comp, CommGroupScheme.prodInl_fst,
    CommGroupScheme.prodInr_fst, comp_groupHom_zero, mul_one]
  exact Category.comp_id x₁

/-- The second projection of the base change of `S₁ × S₂` sends the point `x₁ x₂` to `x₂`. -/
theorem baseChange_prodSnd_productPoint (S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F)))
    (x₁ : affinePoints S₁.toGrp (CommAlgCat.of F K)) (x₂ : affinePoints S₂.toGrp (CommAlgCat.of F K)) :
    rationalPoints.map (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodSnd S₁ S₂)))
      ((basePointsEquiv F K (CommGroupScheme.prod S₁ S₂)).symm
        (affinePointsTarget S₁.toGrp (CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂))
            (CommAlgCat.of F K) x₁ *
          affinePointsTarget S₂.toGrp (CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂))
            (CommAlgCat.of F K) x₂)) =
      (basePointsEquiv F K S₂).symm x₂ := by
  apply (basePointsEquiv F K S₂).injective
  rw [basePointsEquiv_map_baseChange, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    map_mul]
  simp only [affinePointsTarget_apply]
  rw [← comp_groupHom_comp, ← comp_groupHom_comp, CommGroupScheme.prodInl_snd,
    CommGroupScheme.prodInr_snd, comp_groupHom_zero, one_mul]
  exact Category.comp_id x₂

/-- The homomorphism `(s₁, s₂) ↦ s₁ · φ(s₂)` over `K` sends the point `x₁ x₂` to `x₁ · φ(x₂)`. -/
theorem productLift_productPoint (S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F)))
    (φ : baseChanged F K S₂ ⟶ baseChanged F K S₁)
    (x₁ : affinePoints S₁.toGrp (CommAlgCat.of F K)) (x₂ : affinePoints S₂.toGrp (CommAlgCat.of F K)) :
    rationalPoints.map (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodFst S₁ S₂) +
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodSnd S₁ S₂) ≫ φ))
      ((basePointsEquiv F K (CommGroupScheme.prod S₁ S₂)).symm
        (affinePointsTarget S₁.toGrp (CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂))
            (CommAlgCat.of F K) x₁ *
          affinePointsTarget S₂.toGrp (CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂))
            (CommAlgCat.of F K) x₂)) =
      (basePointsEquiv F K S₁).symm x₁ *
        rationalPoints.map (CommGroupScheme.groupHom φ) ((basePointsEquiv F K S₂).symm x₂) := by
  rw [rationalPoints.map_apply, comp_groupHom_add]
  congr 1
  · exact baseChange_prodFst_productPoint S₁ S₂ x₁ x₂
  · rw [comp_groupHom_comp]
    exact congrArg (rationalPoints.map (CommGroupScheme.groupHom φ))
      (baseChange_prodSnd_productPoint S₁ S₂ x₁ x₂)

/-- The first factor inclusion followed by `(s₁, s₂) ↦ s₁ · φ(s₂)` is the identity. -/
theorem baseChange_prodInl_comp_productLift (S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F)))
    (φ : baseChanged F K S₂ ⟶ baseChanged F K S₁) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodInl S₁ S₂) ≫
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodFst S₁ S₂) +
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodSnd S₁ S₂) ≫ φ) =
      𝟙 _ := by
  rw [Preadditive.comp_add, ← Functor.map_comp_assoc, ← Functor.map_comp,
    CommGroupScheme.prodInl_fst, CommGroupScheme.prodInl_snd, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero,
    Limits.zero_comp, add_zero]

/-- The second factor inclusion followed by `(s₁, s₂) ↦ s₁ · φ(s₂)` is `φ`. -/
theorem baseChange_prodInr_comp_productLift (S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F)))
    (φ : baseChanged F K S₂ ⟶ baseChanged F K S₁) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodInr S₁ S₂) ≫
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodFst S₁ S₂) +
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodSnd S₁ S₂) ≫ φ) =
      φ := by
  rw [Preadditive.comp_add, ← Functor.map_comp_assoc, ← Functor.map_comp,
    CommGroupScheme.prodInr_fst, CommGroupScheme.prodInr_snd, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero,
    Category.id_comp, zero_add]

end Points

variable [IsSepClosure F K]

/-- **Galois differences through the lift `ρ`.** Let `p : S₁ × S₂ → V` be the quotient by the
points `x₁ x₂`, `(x₁, x₂) ∈ P`, with cocharacter map `ν ↦ e(χ ↦ ⟨χ, ν⟩)`, and let
`ρ : V_K → S₁_K` satisfy `p_K ≫ ρ = (s₁, s₂) ↦ s₁ · φ(s₂)`. Suppose `ṡ₁` is trivial on the class of
every `x ∈ X_*(S₁_K)` with `k x = (σ ν₂) ≫ φ - σ(ν₂ ≫ φ)`, for `k ≠ 0` and `ν₂ ∈ X_*(S₂_K)` such
that `k` divides `⟨ψ, ν₂⟩` for every character `ψ` of `S₂_K` trivial on the second components of
`P`. Then `ṡ₁` is trivial on the classes of `(σ μ - μ) ≫ ρ ≫ q₁_K` for all cocharacters `μ` of
`V_K`. -/
theorem productLift_galoisDifference_eq_one {X₁ : TorusObject F} (hX₁ : X₁.IsValid K)
    {S₂ : CommGroupScheme (Spec (CommRingCat.of F))} (h₂ : IsTorus S₂.toGrp)
    (φ : baseChanged F K S₂ ⟶ baseChanged F K X₁.S)
    (P : Set (affinePoints X₁.S.toGrp (CommAlgCat.of F K) × affinePoints S₂.toGrp (CommAlgCat.of F K)))
    {V : CommGroupScheme (Spec (CommRingCat.of F))} (p : CommGroupScheme.prod X₁.S S₂ ⟶ V)
    (e : Module.Dual ℤ (pointAnnihilator (CommGroupScheme.prod X₁.S S₂) (productPointSet X₁.S S₂ P))
      ≃+ Ylat F K V)
    (hp : ∀ ν : Ylat F K (CommGroupScheme.prod X₁.S S₂), latticeMap p ν =
      e (characterRestriction (CommGroupScheme.prod X₁.S S₂)
        (pointAnnihilator (CommGroupScheme.prod X₁.S S₂) (productPointSet X₁.S S₂ P)) ν))
    (ρ : baseChanged F K V ⟶ baseChanged F K X₁.S)
    (hρ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ ρ =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodFst X₁.S S₂) +
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodSnd X₁.S S₂) ≫ φ)
    (s₁ : TorusDualPlus (K := K) X₁)
    (hgal : ∀ (σ : K ≃ₐ[F] K) (ν₂ : Ylat F K S₂) (k : ℤ) (x : Ylat F K X₁.S), k ≠ 0 →
      (∀ ψ : characterLattice (baseChanged F K S₂),
        (∀ y ∈ P, rationalCharacterEval ((rationalCharacters.equivCharacterLattice
            ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S₂)).symm ψ)
            ((basePointsEquiv F K S₂).symm y.2) = 1) →
          k ∣ latticePairing (baseChanged F K S₂) ψ ν₂) →
      k • x = LocalDuality.torusAction F K S₂ σ ν₂ ≫ φ -
        LocalDuality.torusAction F K X₁.S σ (ν₂ ≫ φ) →
      s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q (latticeMap X₁.q x))) = 1)
    (σ : K ≃ₐ[F] K) (mu : Ylat F K V) :
    s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q
      ((LocalDuality.torusAction F K V σ mu - mu) ≫ ρ ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q))) = 1 := by
  have hB : IsTorus (CommGroupScheme.prod X₁.S S₂).toGrp := IsTorus.tensor hX₁.isTorus h₂
  obtain ⟨k, hk, hres⟩ := exists_characterRestriction_eq_zsmul (CommGroupScheme.prod X₁.S S₂) hB
    (pointAnnihilator (CommGroupScheme.prod X₁.S S₂) (productPointSet X₁.S S₂ P))
  -- `g = (inl ≫ p)_K` is a section of `ρ`
  have hg : (CommGroupScheme.baseChange (algebraBaseMap F K)).map
      (CommGroupScheme.prodInl X₁.S S₂ ≫ p) ≫ ρ = 𝟙 _ := by
    rw [Functor.map_comp, Category.assoc, hρ, baseChange_prodInl_comp_productLift]
  -- split `mu = mu' + (mu ≫ ρ) ≫ g` with `mu' ≫ ρ = 0`
  obtain ⟨mu', hmu'⟩ : ∃ mu' : Ylat F K V, mu = mu' + (mu ≫ ρ) ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (CommGroupScheme.prodInl X₁.S S₂ ≫ p) :=
    ⟨mu - (mu ≫ ρ) ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
      (CommGroupScheme.prodInl X₁.S S₂ ≫ p), (sub_add_cancel _ _).symm⟩
  have hmu'ρ : mu' ≫ ρ = 0 := by
    have h := congrArg (· ≫ ρ) hmu'
    simp only [Preadditive.add_comp, Category.assoc, hg, Category.comp_id] at h
    calc mu' ≫ ρ = (mu' ≫ ρ + mu ≫ ρ) - mu ≫ ρ := by abel
      _ = 0 := by rw [← h, sub_self]
  have hσg := cocharacterLattice.galoisRepresentation_postcompose F K
    (CommGroupScheme.prodInl X₁.S S₂ ≫ p) σ (mu ≫ ρ)
  have hσmu : LocalDuality.torusAction F K V σ mu - mu =
      (LocalDuality.torusAction F K V σ mu' - mu') +
        (LocalDuality.torusAction F K X₁.S σ (mu ≫ ρ) ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map
              (CommGroupScheme.prodInl X₁.S S₂ ≫ p) -
          (mu ≫ ρ) ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
              (CommGroupScheme.prodInl X₁.S S₂ ≫ p)) := by
    calc LocalDuality.torusAction F K V σ mu - mu =
        LocalDuality.torusAction F K V σ (mu' + (mu ≫ ρ) ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map
              (CommGroupScheme.prodInl X₁.S S₂ ≫ p)) -
          (mu' + (mu ≫ ρ) ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
              (CommGroupScheme.prodInl X₁.S S₂ ≫ p)) := by rw [← hmu']
      _ = _ := by
        rw [map_add]
        change _ + cocharacterLattice.galoisRepresentation F K V σ _ - _ = _
        rw [hσg]
        abel
  -- the second summand dies in `Ȳ₁_+`
  have hσq := cocharacterLattice.galoisRepresentation_postcompose F K X₁.q σ (mu ≫ ρ)
  have hsplit : (LocalDuality.torusAction F K V σ mu - mu) ≫ ρ ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q =
      (LocalDuality.torusAction F K V σ mu') ≫ ρ ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q +
        (LocalDuality.torusAction F K X₁.Sbar σ (latticeMap X₁.q (mu ≫ ρ)) -
          latticeMap X₁.q (mu ≫ ρ)) := by
    rw [hσmu, Preadditive.add_comp, Preadditive.sub_comp, Preadditive.sub_comp, Category.assoc,
      Category.assoc, reassoc_of% hg, ← Category.assoc mu' ρ, hmu'ρ, Limits.zero_comp,
      sub_zero, latticeMap_apply]
    change _ = _ + (cocharacterLattice.galoisRepresentation F K X₁.Sbar σ _ - _)
    rw [hσq, Category.assoc]
  have hmk : YbarPlus.mk (K := K) X₁.q ((LocalDuality.torusAction F K V σ mu - mu) ≫ ρ ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q) =
      YbarPlus.mk (K := K) X₁.q (latticeMap X₁.q (LocalDuality.torusAction F K V σ mu' ≫ ρ)) := by
    rw [hsplit]
    have hmem : LocalDuality.torusAction F K X₁.Sbar σ (latticeMap X₁.q (mu ≫ ρ)) -
        latticeMap X₁.q (mu ≫ ρ) ∈ augmentationImage (K := K) X₁.q :=
      Submodule.subset_span ⟨σ, mu ≫ ρ, rfl⟩
    unfold YbarPlus.mk
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hmem, add_zero,
      latticeMap_apply, Category.assoc]
  rw [hmk]
  -- `k mu'` is the image of a cocharacter `ν` of the product
  obtain ⟨ν, hν⟩ := hres (e.symm mu')
  have hpν : latticeMap p ν = k • mu' := by
    rw [hp, hν, map_zsmul, AddEquiv.apply_symm_apply]
  have hν₀ : ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (CommGroupScheme.prodFst X₁.S S₂) =
      -((ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (CommGroupScheme.prodSnd X₁.S S₂)) ≫ φ) := by
    have h : ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ ρ = 0 := by
      rw [← Category.assoc, ← latticeMap_apply, hpν, Preadditive.zsmul_comp, hmu'ρ, smul_zero]
    rw [hρ, Preadditive.comp_add, ← Category.assoc] at h
    exact eq_neg_of_add_eq_zero_left h
  refine hgal σ (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
    (CommGroupScheme.prodSnd X₁.S S₂)) k _ hk (fun ψ hψ => ?_) ?_
  · -- divisibility: `ψ ∘ pr₂` is trivial on the points `x₁ x₂`
    have hmem : (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (CommGroupScheme.prodSnd X₁.S S₂) ≫ ψ ∈
        pointAnnihilator (CommGroupScheme.prod X₁.S S₂) (productPointSet X₁.S S₂ P) := by
      rw [mem_pointAnnihilator]
      rintro b ⟨x, hx, rfl⟩
      rw [rationalCharacterEval_comp_baseChange, baseChange_prodSnd_productPoint]
      exact hψ x hx
    have h' := LinearMap.congr_fun hν ⟨_, hmem⟩
    rw [characterRestriction_apply, LinearMap.smul_apply, smul_eq_mul] at h'
    refine ⟨(e.symm mu') ⟨_, hmem⟩, ?_⟩
    rw [← h']
    change latticePairing (baseChanged F K S₂) ψ (ν ≫ _) =
      latticePairing (baseChanged F K (CommGroupScheme.prod X₁.S S₂)) (_ ≫ ψ) ν
    rw [latticePairing_apply, latticePairing_apply, Category.assoc]
  · -- the multiple `k (σ mu' ≫ ρ)`
    have h1 := cocharacterLattice.galoisRepresentation_postcompose F K
      (CommGroupScheme.prodFst X₁.S S₂) σ ν
    have h2 := cocharacterLattice.galoisRepresentation_postcompose F K
      (CommGroupScheme.prodSnd X₁.S S₂) σ ν
    have hpσ := cocharacterLattice.galoisRepresentation_postcompose F K p σ ν
    calc k • (LocalDuality.torusAction F K V σ mu' ≫ ρ) =
        LocalDuality.torusAction F K V σ (latticeMap p ν) ≫ ρ := by
          rw [hpν, map_zsmul, Preadditive.zsmul_comp]
      _ = LocalDuality.torusAction F K (CommGroupScheme.prod X₁.S S₂) σ ν ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ ρ := by
          rw [latticeMap_apply, ← Category.assoc]
          exact congrArg (· ≫ ρ) hpσ
      _ = LocalDuality.torusAction F K X₁.S σ (ν ≫ (CommGroupScheme.baseChange
              (algebraBaseMap F K)).map (CommGroupScheme.prodFst X₁.S S₂)) +
            LocalDuality.torusAction F K S₂ σ (ν ≫ (CommGroupScheme.baseChange
              (algebraBaseMap F K)).map (CommGroupScheme.prodSnd X₁.S S₂)) ≫ φ := by
          rw [hρ, Preadditive.comp_add, ← Category.assoc]
          change _ = cocharacterLattice.galoisRepresentation F K X₁.S σ _ +
            cocharacterLattice.galoisRepresentation F K S₂ σ _ ≫ φ
          rw [h1, h2]
      _ = _ := by
          rw [hν₀, map_neg]
          abel

/-- **A common torsion object.** Let `X₁`, `X₂` be valid objects of `𝒯`, `φ : S₂_K → S₁_K` a
homomorphism over `K` and `P` a Galois-stable set of pairs of `K`-points `(x₁, x₂)` with
`x₁ · φ(x₂) = 1`. Let `φ̄ : S̄₂_K → S̄₁_K` satisfy `q₂_K ≫ φ̄ = φ ≫ q₁_K`, and let `ṡ₁`, `ṡ₂` be
dual elements with `ṡ₂ = ṡ₁ ∘ φ̄_*` satisfying the triviality hypothesis `hgal` of
`productLift_galoisDifference_eq_one`. Then there are a torus `V`, a homomorphism
`p : S₁ × S₂ → V` with `p(x₁) · p(x₂) = 1` on `P`, an integer `N > 0`, morphisms
`(inl ≫ p, f̄₁, g₁) : X₁ → [V[N] → V]` and `(inr ≫ p, f̄₂, g₂) : X₂ → [V[N] → V]` of `𝒯`, a
homomorphism `ρ : V_K → S₁_K` with `p_K ≫ ρ = (s₁, s₂) ↦ s₁ · φ(s₂)`, and `ṡ'` in `[V̂]⁺` for
`[V[N] → V]` with `ṡ_i = ṡ' ∘ (f̄_i)_*` and `ṡ'(N λ) = ṡ₁(λ ≫ ρ ≫ q₁_K)`. -/
theorem exists_commonTorsionObject [CharZero F] {X₁ X₂ : TorusObject F} (hX₁ : X₁.IsValid K)
    (hX₂ : X₂.IsValid K) (φ : baseChanged F K X₂.S ⟶ baseChanged F K X₁.S)
    (P : Set (affinePoints X₁.S.toGrp (CommAlgCat.of F K) ×
      affinePoints X₂.S.toGrp (CommAlgCat.of F K)))
    (hP : ∀ (σ : K ≃ₐ[F] K), ∀ x ∈ P, (σ • x.1, σ • x.2) ∈ P)
    (hPφ : ∀ x ∈ P, (basePointsEquiv F K X₁.S).symm x.1 *
      rationalPoints.map (CommGroupScheme.groupHom φ) ((basePointsEquiv F K X₂.S).symm x.2) = 1)
    (φb : baseChanged F K X₂.Sbar ⟶ baseChanged F K X₁.Sbar)
    (hφb : (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₂.q ≫ φb =
      φ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q)
    (s₁ : TorusDualPlus (K := K) X₁) (s₂ : TorusDualPlus (K := K) X₂)
    (hs₂ : ∀ ν : Ylat F K X₂.Sbar, s₂ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₂.q ν)) =
      s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q (ν ≫ φb))))
    (hgal : ∀ (σ : K ≃ₐ[F] K) (ν₂ : Ylat F K X₂.S) (k : ℤ) (x : Ylat F K X₁.S), k ≠ 0 →
      (∀ ψ : characterLattice (baseChanged F K X₂.S),
        (∀ y ∈ P, rationalCharacterEval ((rationalCharacters.equivCharacterLattice
            ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj X₂.S)).symm ψ)
            ((basePointsEquiv F K X₂.S).symm y.2) = 1) →
          k ∣ latticePairing (baseChanged F K X₂.S) ψ ν₂) →
      k • x = LocalDuality.torusAction F K X₂.S σ ν₂ ≫ φ -
        LocalDuality.torusAction F K X₁.S σ (ν₂ ≫ φ) →
      s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q (latticeMap X₁.q x))) = 1) :
    ∃ (V : CommGroupScheme (Spec (CommRingCat.of F))) (p : CommGroupScheme.prod X₁.S X₂.S ⟶ V)
      (N : ℕ) (fbar₁ : X₁.Sbar ⟶ V) (g₁ : X₁.Z ⟶ (torusTorsionObject V N).Z)
      (fbar₂ : X₂.Sbar ⟶ V) (g₂ : X₂.Z ⟶ (torusTorsionObject V N).Z)
      (ρ : baseChanged F K V ⟶ baseChanged F K X₁.S)
      (s' : TorusDualPlus (K := K) (torusTorsionObject V N)),
      IsTorus V.toGrp ∧ 0 < N ∧
      X₁.z ≫ CommGroupScheme.groupHom (CommGroupScheme.prodInl X₁.S X₂.S ≫ p) =
        g₁ ≫ (torusTorsionObject V N).z ∧
      X₁.q ≫ fbar₁ = (CommGroupScheme.prodInl X₁.S X₂.S ≫ p) ≫ (torusTorsionObject V N).q ∧
      X₂.z ≫ CommGroupScheme.groupHom (CommGroupScheme.prodInr X₁.S X₂.S ≫ p) =
        g₂ ≫ (torusTorsionObject V N).z ∧
      X₂.q ≫ fbar₂ = (CommGroupScheme.prodInr X₁.S X₂.S ≫ p) ≫ (torusTorsionObject V N).q ∧
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ ρ =
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map
            (CommGroupScheme.prodFst X₁.S X₂.S) +
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map
            (CommGroupScheme.prodSnd X₁.S X₂.S) ≫ φ ∧
      (∀ x ∈ P, affinePointsTarget X₁.S.toGrp
            (CommGroupScheme.groupHom (CommGroupScheme.prodInl X₁.S X₂.S ≫ p))
            (CommAlgCat.of F K) x.1 *
          affinePointsTarget X₂.S.toGrp
            (CommGroupScheme.groupHom (CommGroupScheme.prodInr X₁.S X₂.S ≫ p))
            (CommAlgCat.of F K) x.2 = 1) ∧
      (∀ ν : Ylat F K X₁.Sbar, s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q ν)) =
        s' (Multiplicative.ofAdd
          (YbarPlus.mk (K := K) (torusTorsionObject V N).q (latticeMap fbar₁ ν)))) ∧
      (∀ ν : Ylat F K X₂.Sbar, s₂ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₂.q ν)) =
        s' (Multiplicative.ofAdd
          (YbarPlus.mk (K := K) (torusTorsionObject V N).q (latticeMap fbar₂ ν)))) ∧
      ∀ lam : Ylat F K V, s' (Multiplicative.ofAdd (YbarPlus.mk (K := K) (torusTorsionObject V N).q
          (latticeMap (torusTorsionObject V N).q lam))) =
        s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q
          (lam ≫ ρ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q))) := by
  obtain ⟨V, p, e, hV, -, hp, hA⟩ :=
    exists_productQuotient X₁.S X₂.S hX₁.isTorus hX₂.isTorus P hP
  obtain ⟨n₁, hn₁, hpow₁⟩ := hX₁.exponent
  obtain ⟨n₂, hn₂, hpow₂⟩ := hX₂.exponent
  have hN : 0 < n₁ * n₂ := Nat.mul_pos hn₁ hn₂
  have hN₁ : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ X₁.Z.X), x ^ (n₁ * n₂) = 1 :=
    fun U x => by rw [pow_mul, hpow₁ U x, one_pow]
  have hN₂ : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ X₂.Z.X), x ^ (n₁ * n₂) = 1 :=
    fun U x => by rw [mul_comm, pow_mul, hpow₂ U x, one_pow]
  obtain ⟨fbar₁, g₁, hz₁, hq₁⟩ := exists_torusTorsionObject_hom (K := K) X₁ hX₁ V hV
    (CommGroupScheme.prodInl X₁.S X₂.S ≫ p) (n₁ * n₂) hN₁
  obtain ⟨fbar₂, g₂, hz₂, hq₂⟩ := exists_torusTorsionObject_hom (K := K) X₂ hX₂ V hV
    (CommGroupScheme.prodInr X₁.S X₂.S ≫ p) (n₁ * n₂) hN₂
  obtain ⟨ρ, hρ⟩ := exists_baseChange_lift_of_pointQuotient (CommGroupScheme.prod X₁.S X₂.S)
    (IsTorus.tensor hX₁.isTorus hX₂.isTorus) (productPointSet X₁.S X₂.S P) hV p e hp hX₁.isTorus
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.prodFst X₁.S X₂.S) +
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (CommGroupScheme.prodSnd X₁.S X₂.S) ≫ φ)
    (by
      rintro b ⟨x, hx, rfl⟩
      rw [productLift_productPoint]
      exact hPφ x hx)
  have hρ₁ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map
      (CommGroupScheme.prodInl X₁.S X₂.S ≫ p) ≫ ρ = 𝟙 _ := by
    rw [Functor.map_comp, Category.assoc, hρ, baseChange_prodInl_comp_productLift]
  have hρ₂ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map
      (CommGroupScheme.prodInr X₁.S X₂.S ≫ p) ≫ ρ = φ := by
    rw [Functor.map_comp, Category.assoc, hρ, baseChange_prodInr_comp_productLift]
  obtain ⟨s', h₁, h₂, h₃⟩ := exists_torsionDualElement hX₁ hX₂ (n₁ * n₂) hN
    (CommGroupScheme.prodInl X₁.S X₂.S ≫ p) fbar₁ hq₁ (CommGroupScheme.prodInr X₁.S X₂.S ≫ p)
    fbar₂ hq₂ ρ hρ₁ φb (by rw [reassoc_of% hρ₂, hφb]) s₁ s₂ hs₂
    (productLift_galoisDifference_eq_one hX₁ hX₂.isTorus φ P p e hp ρ hρ s₁ hgal)
  exact ⟨V, p, n₁ * n₂, fbar₁, g₁, fbar₂, g₂, ρ, s', hV, hN, hz₁, hq₁, hz₂, hq₂, hρ, hA, h₁, h₂,
    h₃⟩

end Langlands.Endoscopy.Rigid
