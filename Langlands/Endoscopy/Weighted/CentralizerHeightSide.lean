import Langlands.Endoscopy.Weighted.LeviTorusHeight
import Langlands.GroupScheme.IntegralModel.TorusCentralizerModel

/-! # Height data on the connected centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily

universe u v w w'

attribute [local instance] twistedHeightTopology

section Rationality

variable {F : Type u} [Field F] {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- **Rationality of kernels.** A point of `ℝ ⊗ X_*(A)` killed by the real extensions of a set
`S` of characters of a split torus `A` is a real combination of cocharacters killed by `S`. -/
theorem mem_span_of_charFunctional_eq_zero (hA : IsSplitTorus A.toGrp)
    (S : Set (characterLattice A)) {t : ℝ ⊗[ℤ] cocharacterLattice A}
    (ht : ∀ ψ ∈ S, charFunctional A ψ t = 0) :
    t ∈ Submodule.span ℝ ((fun ν : cocharacterLattice A => (1 : ℝ) ⊗ₜ[ℤ] ν) ''
      {ν | ∀ ψ ∈ S, latticePairing A ψ ν = 0}) := by
  classical
  obtain ⟨hfree, hfin⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite hA
  have hfg : (Submodule.span ℤ S).FG := IsNoetherian.noetherian _
  obtain ⟨s, hsS, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  let Φ : cocharacterLattice A →ₗ[ℤ] (s → ℤ) := LinearMap.pi fun ψ => latticePairing A ψ.val
  have hker : ∀ ν ∈ LinearMap.ker Φ, ∀ ψ ∈ S, latticePairing A ψ ν = 0 := by
    intro ν hν ψ hψ
    have hle : Submodule.span ℤ S ≤ LinearMap.ker ((latticePairing A).flip ν) := by
      rw [hspan, Submodule.span_le]
      intro ψ' hψ'
      have h1 := congrFun (LinearMap.mem_ker.mp hν) ⟨ψ', hψ'⟩
      simpa [Φ] using h1
    exact hle (Submodule.subset_span hψ)
  have key : ∀ (u : ℝ ⊗[ℤ] cocharacterLattice A) (ψ : s),
      TensorProduct.piScalarRight ℤ ℝ ℝ s (AlgebraTensorModule.lTensor ℝ ℝ Φ u) ψ =
        charFunctional A ψ.val u := by
    intro u ψ
    induction u using TensorProduct.inductionOn with
    | tmul r ν =>
      simp [Φ, charFunctional_tmul, mul_comm]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  have hΦt : AlgebraTensorModule.lTensor ℝ ℝ Φ t = 0 := by
    apply (TensorProduct.piScalarRight ℤ ℝ ℝ s).injective
    rw [map_zero]
    funext ψ
    rw [key, Pi.zero_apply]
    exact ht ψ.val (hsS ψ.property)
  have hmem : t ∈ LinearMap.range
      (AlgebraTensorModule.lTensor ℝ ℝ (LinearMap.ker Φ).subtype) := by
    rw [← Module.Flat.ker_lTensor_eq]
    exact hΦt
  obtain ⟨t₀, rfl⟩ := hmem
  clear hΦt ht
  induction t₀ using TensorProduct.inductionOn with
  | tmul r ν =>
    have he : AlgebraTensorModule.lTensor ℝ ℝ (LinearMap.ker Φ).subtype (r ⊗ₜ ν) =
        r • ((1 : ℝ) ⊗ₜ[ℤ] (ν : cocharacterLattice A)) := by
      rw [AlgebraTensorModule.lTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν.val, hker ν.val ν.property, rfl⟩)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- A real-linear functional on `ℝ ⊗ X_*(A)` that vanishes at every cocharacter killed by a
set `S` of characters vanishes at every real point killed by `S`. -/
theorem eq_zero_of_charFunctional_eq_zero_of_kernel (hA : IsSplitTorus A.toGrp)
    (S : Set (characterLattice A)) (ℓ : ℝ ⊗[ℤ] cocharacterLattice A →ₗ[ℝ] ℝ)
    (hℓ : ∀ ν : cocharacterLattice A, (∀ ψ ∈ S, latticePairing A ψ ν = 0) →
      ℓ ((1 : ℝ) ⊗ₜ ν) = 0)
    {t : ℝ ⊗[ℤ] cocharacterLattice A} (ht : ∀ ψ ∈ S, charFunctional A ψ t = 0) : ℓ t = 0 := by
  have hle : Submodule.span ℝ ((fun ν : cocharacterLattice A => (1 : ℝ) ⊗ₜ[ℤ] ν) ''
      {ν | ∀ ψ ∈ S, latticePairing A ψ ν = 0}) ≤ LinearMap.ker ℓ := by
    rw [Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    exact hℓ ν hν
  exact hle (mem_span_of_charFunctional_eq_zero hA S ht)

end Rationality

section Projection

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The local height is natural: the height of `f(y)` evaluated at `χ` is the height of `y`
evaluated at the restriction `χ ∘ f`. -/
theorem localHeight_map {H G : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ G)
    (y : rationalPoints H) (χ : rationalCharacters G) :
    (localHeight G (rationalPoints.map f y)).toAdd χ =
      (localHeight H y).toAdd (characterRestrict f χ) := by
  apply Real.exp_injective
  rw [exp_localHeight, exp_localHeight, rationalCharacterEval_characterRestrict]

variable {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀' : CommGroupScheme (Spec (CommRingCat.of F))} {i' : A₀'.toGrp ⟶ G} {R' : Finset E}
  {Rr' : RootRealization i' R'} {M : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G}
  {δ : G ⟶ G} {θ : rationalPoints M ≃* rationalPoints M}
  {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom D.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ D} {R : Finset E}
  {Rr : RootRealization i₀ R} {MD : GroupScheme (Spec (CommRingCat.of F))} {mD : MD ⟶ D}
  {δD : D ⟶ D}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- **Projection of Levi heights.** Let `V'` be a Levi torus of `M ⊆ G` and `V` a Levi torus of
`MD ⊆ D` for the identity automorphism, with `rM : MD → M` and `g : A' → A` compatible with the
tori and with the two realizations, and suppose the cocharacters of `A` killed by the restricted
`θ`-fixed characters of `M` are orthogonal to the space `b` of `A'`. Then for every additive
function `h` on the characters of `MD`, the projection for `V'` of `h ∘ rM` is the orthogonal
projection onto `b` of the projection of `h` for `V`. -/
theorem LeviTorus.project_eq_starProjection (V' : LeviTorus Rr' m δ θ)
    (V : LeviTorus Rr mD δD (MulEquiv.refl _)) (rM : MD ⟶ M) (g : V'.torus ⟶ V.torus)
    (hg : CommGroupScheme.groupHom g ≫ V.fM ≫ rM = V'.fM)
    (hκ : ∀ ν : cocharacterLattice V'.torus,
      Rr'.vector (ν ≫ V'.f) = Rr.vector (ν ≫ g ≫ V.f))
    (horth : ∀ ν : cocharacterLattice V.torus,
      (∀ χ : fixedCharacters M θ,
        latticePairing V.torus (restrictCharacter (V.fM ≫ rM) χ.val) ν = 0) →
      ∀ ν' : cocharacterLattice V'.torus, ⟪Rr.vector (ν ≫ V.f), Rr'.vector (ν' ≫ V'.f)⟫ = 0)
    (h : rationalCharacters MD →+ ℝ) :
    (V'.project (h.comp (characterRestrict rM)) : E) =
      (Rr'.subtorusSpace V'.f).starProjection (V.project h : E) := by
  classical
  have hba : Rr'.subtorusSpace V'.f ≤ Rr.subtorusSpace V.f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ν, rfl⟩
    change Rr'.vector (ν ≫ V'.f) ∈ Rr.subtorusSpace V.f
    rw [hκ ν, ← Category.assoc]
    exact Rr.vector_mem_subtorusSpace V.f (ν ≫ g)
  let χR : fixedCharacters M θ → fixedCharacters MD (MulEquiv.refl _) :=
    fun χ => ⟨characterRestrict rM χ.val, fun _ => rfl⟩
  have hD : ∀ (χ : fixedCharacters M θ) (u : ℝ ⊗[ℤ] cocharacterLattice V'.torus),
      V.pair (χR χ) (Submodule.inclusion hba (V'.realEquiv u)) = V'.pair χ (V'.realEquiv u) := by
    intro χ u
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r ν' =>
      have hr : r ⊗ₜ[ℤ] ν' = r • ((1 : ℝ) ⊗ₜ[ℤ] ν') := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hr, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [V'.realEquiv_one_tmul]
      have hv : Submodule.inclusion hba
          (⟨Rr'.vector (ν' ≫ V'.f), Rr'.vector_mem_subtorusSpace V'.f ν'⟩ :
            Rr'.subtorusSpace V'.f) =
          ⟨Rr.vector ((ν' ≫ g) ≫ V.f), Rr.vector_mem_subtorusSpace V.f (ν' ≫ g)⟩ :=
        Subtype.ext (by simp [hκ])
      rw [hv, V.realizesPairing, V'.realizesPairing, ← hg, latticePairing_apply,
        latticePairing_apply]
      rfl
  set x' := V'.project (h.comp (characterRestrict rM)) with hx'
  set zA : Rr.subtorusSpace V.f := V.project h - Submodule.inclusion hba x' with hzA
  have hz : ∀ χ : fixedCharacters M θ, V.pair (χR χ) zA = 0 := by
    intro χ
    have h1 := hD χ (V'.realEquiv.symm x')
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [hzA, map_sub, h1, V.pair_project, V'.pair_project, sub_eq_zero]
    rfl
  have horthz : ∀ ν' : cocharacterLattice V'.torus,
      ⟪Rr'.vector (ν' ≫ V'.f), (zA : E)⟫ = 0 := by
    intro ν'
    let S : Set (characterLattice V.torus) :=
      Set.range fun χ : fixedCharacters M θ => restrictCharacter (V.fM ≫ rM) χ.val
    let ℓ : ℝ ⊗[ℤ] cocharacterLattice V.torus →ₗ[ℝ] ℝ :=
      innerₛₗ ℝ (Rr'.vector (ν' ≫ V'.f)) ∘ₗ V.realMap
    have hℓ := eq_zero_of_charFunctional_eq_zero_of_kernel V.split S ℓ
      (fun ν hν => by
        change ⟪Rr'.vector (ν' ≫ V'.f), V.realMap ((1 : ℝ) ⊗ₜ ν)⟫ = 0
        rw [V.realMap_one_tmul, real_inner_comm]
        exact horth ν (fun χ => hν _ ⟨χ, rfl⟩) ν')
      (t := V.realEquiv.symm zA) (by
        rintro _ ⟨χ, rfl⟩
        have h2 := hz χ
        rw [LeviTorus.pair_apply] at h2
        exact h2)
    have h3 : V.realMap (V.realEquiv.symm zA) = (zA : E) := by
      have h4 : (V.realEquiv (V.realEquiv.symm zA) : E) = V.realMap (V.realEquiv.symm zA) := rfl
      rw [← h4, LinearEquiv.apply_symm_apply]
    change ⟪Rr'.vector (ν' ≫ V'.f), V.realMap (V.realEquiv.symm zA)⟫ = 0 at hℓ
    rw [h3] at hℓ
    exact hℓ
  have hzE : (zA : E) = (V.project h : E) - (x' : E) := by
    rw [hzA, Submodule.coe_sub]
    rfl
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero x'.property fun w hw => ?_
  have hle : Rr'.subtorusSpace V'.f ≤ (ℝ ∙ (zA : E))ᗮ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ν', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact horthz ν'
  have h5 := hle hw
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h5
  rw [← hzE]
  exact h5

/-- The Levi heights of `MD` and `M` correspond under `CentralizerHeightData.project`: the
projection for `V'` of the height of `rM(r)` is the orthogonal projection onto `b` of the
projection for `V` of the height of `r`. -/
theorem LeviTorus.project_localHeight_eq_starProjection (V' : LeviTorus Rr' m δ θ)
    (V : LeviTorus Rr mD δD (MulEquiv.refl _)) (rM : MD ⟶ M) (g : V'.torus ⟶ V.torus)
    (hg : CommGroupScheme.groupHom g ≫ V.fM ≫ rM = V'.fM)
    (hκ : ∀ ν : cocharacterLattice V'.torus,
      Rr'.vector (ν ≫ V'.f) = Rr.vector (ν ≫ g ≫ V.f))
    (horth : ∀ ν : cocharacterLattice V.torus,
      (∀ χ : fixedCharacters M θ,
        latticePairing V.torus (restrictCharacter (V.fM ≫ rM) χ.val) ν = 0) →
      ∀ ν' : cocharacterLattice V'.torus, ⟪Rr.vector (ν ≫ V.f), Rr'.vector (ν' ≫ V'.f)⟫ = 0)
    (r : rationalPoints MD) :
    (V'.project (localHeight M (rationalPoints.map rM r)).toAdd : E) =
      (Rr'.subtorusSpace V'.f).starProjection (V.project (localHeight MD r).toAdd : E) := by
  have he : (localHeight M (rationalPoints.map rM r)).toAdd =
      (localHeight MD r).toAdd.comp (characterRestrict rM) :=
    AddMonoidHom.ext fun χ => localHeight_map rM r χ
  rw [he]
  exact V'.project_eq_starProjection V rM g hg hκ horth _

end Projection

/-- For the twisted space of the identity automorphism, the adjoint action of the origin `1` is
the identity. -/
theorem ofAut_refl_ad_one_eq {H : Type*} [Group H] (x : H) :
    (TwistedSpace.ofAut (MulEquiv.refl H)).ad 1 x = x := by
  change ((TwistedSpace.ofAut (MulEquiv.refl H)).chart 1).symm
    (((TwistedSpace.ofAut (MulEquiv.refl H)).rightChart 1) x) = x
  rw [Equiv.symm_apply_eq]
  change (1 : H) * x = x * 1
  rw [one_mul, mul_one]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {A₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}

/-- **Height data on the connected centralizer.** On `D = G_η` with the model `K_η` of good
position, the Levi subgroup `R` of a `CentralizerLevi` with a reductive model from
`TorusCentralizerModelStatement`, the identity automorphism, and the torus `A_R` of a Levi
torus, there are height data whose pairing, projection and unipotent subgroups are those of the
Levi torus. -/
theorem exists_centralizerHeightData (hI : GroupScheme.LeviCocharacterIwasawaStatement.{u})
    (hII : GroupScheme.TorusCentralizerModelStatement.{u}) (L : CentralizerLevi C)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (hK : UD.K = C.model.integralPoints) (ho : UD.origin = 1)
    (Rr : RootRealization i₀ R) (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)) :
    ∃ D : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
        (Rr.subtorusSpace V.f),
      D.ambient = C.model ∧ D.embedM = rationalPoints.map (L.l ≫ L.p) ∧
      D.θ = MulEquiv.refl _ ∧ Rr.RealizesPairing V.f V.fM D.pair ∧
      Rr.RealizesUnipotent V.f D.N ∧ D.project = V.project ∧
      D.N = Rr.chamberUnipotent V.f := by
  have hcent : (torusCentralizer (V.fM ≫ L.l ≫ L.p)).IsRepresentedBy (L.l ≫ L.p) := by
    rw [V.inLevi]
    exact V.centralizer
  obtain ⟨ℛ, hℛ, hhom, hlev⟩ := hII C.model C.reductive C.t C.maximal.1 C.torusModel
    C.torusReductive ⟨C.torusIntegral⟩ (L.l ≫ L.p) L.tR L.torus V.split V.fM hcent
  have htwist : ∀ x, rationalPoints.map (L.l ≫ L.p) (MulEquiv.refl _ x) =
      (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))).ad UD.origin
        (rationalPoints.map (L.l ≫ L.p) x) := by
    intro x
    rw [ho, ofAut_refl_ad_one_eq]
    rfl
  exact ⟨V.heightData hI UD C.model ℛ C.reductive hℛ hhom hK hlev htwist,
    rfl, rfl, rfl, V.realizesPairing, Rr.realizesUnipotent_chamberUnipotent V.f, rfl, rfl⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom] in
/-- Rational points are functorial: mapping along `f` and then `g` is mapping along `f ≫ g`. -/
theorem rationalPoints_map_map {K₁ K₂ K₃ : GroupScheme (Spec (CommRingCat.of F))}
    (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃) (x : rationalPoints K₁) :
    rationalPoints.map g (rationalPoints.map f x) = rationalPoints.map (f ≫ g) x := by
  simp only [rationalPoints.map_apply, Category.assoc, Grp.comp_hom_hom]

/-- **Levels.** The inclusion `D(F) → G(F)` maps the integral points of the model in good
position into `K`. -/
theorem CentralizerModel.map_incl_mem (C : CentralizerModel P) {k : rationalPoints P.D}
    (hk : k ∈ C.model.integralPoints) : rationalPoints.map P.incl k ∈ U.K := by
  rw [← C.level] at hk
  exact hk

/-- **Embeddings.** For a Levi subgroup `R` of `D`, the two ways from `R(F)` to `G(F)`, through
`D(F)` and through `M(F)`, agree. -/
theorem CentralizerLevi.map_incl_map (L : CentralizerLevi C) (r : rationalPoints L.R) :
    rationalPoints.map P.incl (rationalPoints.map (L.l ≫ L.p) r) =
      rationalPoints.map m (rationalPoints.map L.rM r) := by
  rw [rationalPoints_map_map, rationalPoints_map_map, Category.assoc, L.inLevi]

end Langlands.Endoscopy.Weighted
