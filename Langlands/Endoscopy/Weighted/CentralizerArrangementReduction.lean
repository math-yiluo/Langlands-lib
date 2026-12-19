import Langlands.Endoscopy.Weighted.CentralizerArrangementInputs
import Langlands.Endoscopy.Weighted.FormRootRealization
import Langlands.Geometry.Building.FiniteRealTorusSpace
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.LinearAlgebra.IsometricGluing

/-!
# The root arrangements of the centralizer descent from their inputs

`CentralizerArrangementStatement` follows from the five propositions of
`Langlands.Endoscopy.Weighted.CentralizerArrangementInputs`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.RealTorusSpace GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

section Forms

variable {k : Type u} [Field k] {A : CommGroupScheme (Spec (CommRingCat.of k))}

/-- **Polarization on cocharacters.** Two symmetric real bilinear forms on `ℝ ⊗ X_*(A)` with the
same values `β(ν, ν)` at the cocharacters `ν` are equal. -/
theorem bilinForm_eq_of_tmul {β₁ β₂ : V A →ₗ[ℝ] V A →ₗ[ℝ] ℝ}
    (h₁ : ∀ x y, β₁ x y = β₁ y x) (h₂ : ∀ x y, β₂ x y = β₂ y x)
    (h : ∀ ν : cocharacterLattice A,
      β₁ ((1 : ℝ) ⊗ₜ[ℤ] ν) ((1 : ℝ) ⊗ₜ[ℤ] ν) = β₂ ((1 : ℝ) ⊗ₜ[ℤ] ν) ((1 : ℝ) ⊗ₜ[ℤ] ν)) :
    β₁ = β₂ := by
  have hpair : ∀ ν κ : cocharacterLattice A,
      β₁ ((1 : ℝ) ⊗ₜ[ℤ] ν) ((1 : ℝ) ⊗ₜ[ℤ] κ) = β₂ ((1 : ℝ) ⊗ₜ[ℤ] ν) ((1 : ℝ) ⊗ₜ[ℤ] κ) := by
    intro ν κ
    have e := h (ν + κ)
    simp only [tmul_add, map_add, LinearMap.add_apply] at e
    linarith [h ν, h κ, h₁ ((1 : ℝ) ⊗ₜ[ℤ] κ) ((1 : ℝ) ⊗ₜ[ℤ] ν),
      h₂ ((1 : ℝ) ⊗ₜ[ℤ] κ) ((1 : ℝ) ⊗ₜ[ℤ] ν)]
  exact realCocharacter_linearMap_ext fun ν => realCocharacter_linearMap_ext fun κ => hpair ν κ

/-- Composition with a homomorphism of commutative group schemes, reassociated. -/
theorem groupHom_comp_assoc {X Y Z : CommGroupScheme (Spec (CommRingCat.of k))}
    {W : GroupScheme (Spec (CommRingCat.of k))} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z.toGrp ⟶ W) :
    CommGroupScheme.groupHom (a ≫ b) ≫ c =
      CommGroupScheme.groupHom a ≫ CommGroupScheme.groupHom b ≫ c := by
  rw [← Category.assoc]
  rfl

/-- **Normalizer invariance of a form given by a conjugation-invariant function.** Let
`i : A → G` be a split torus, `j : G → G'` a homomorphism and `Q` a function on the cocharacters
of `G'` invariant under conjugation by `G'(k)`. A symmetric bilinear form on `ℝ ⊗ X_*(A)` with
`β(ν, ν) = Q(j ∘ i ∘ ν)` is invariant under the action of the rational points of the normalizer
of `A` in `G`. -/
theorem bilinForm_normalizerAction {G G' : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {i : A.toGrp ⟶ G} [Mono i.hom.hom.left] (j : G ⟶ G')
    (Q : ((Gm (Spec (CommRingCat.of k))).toGrp ⟶ G') → ℝ)
    (hQ : ∀ (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G'.X)
      (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G'), Q (c ≫ (G'.innerIso g).hom) = Q c)
    {β : V A →ₗ[ℝ] V A →ₗ[ℝ] ℝ} (hβ : ∀ x y, β x y = β y x)
    (hβQ : ∀ ν : cocharacterLattice A,
      β ((1 : ℝ) ⊗ₜ[ℤ] ν) ((1 : ℝ) ⊗ₜ[ℤ] ν) = Q (CommGroupScheme.groupHom ν ≫ i ≫ j))
    (n : normalizerPoints i) (x y : V A) :
    β (normalizerAction i n x) (normalizerAction i n y) = β x y := by
  have h : β.compl₁₂ (normalizerAction i n).toLinearMap (normalizerAction i n).toLinearMap = β := by
    refine bilinForm_eq_of_tmul (fun x y => by
      simp only [LinearMap.compl₁₂_apply]
      exact hβ _ _) hβ fun ν => ?_
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, normalizerAction_tmul]
    rw [hβQ, hβQ]
    have hn := isNormalizingPoint_normalizingAut i n
    calc Q (CommGroupScheme.groupHom (ν ≫ (normalizingAut i n).hom) ≫ i ≫ j)
        = Q ((CommGroupScheme.groupHom ν ≫ i ≫ j) ≫
            (G'.innerIso ((n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) ≫
              j.hom.hom)).hom) := by
          congr 1
          rw [groupHom_comp_assoc, ← reassoc_of% hn, innerIso_hom_comp]
          simp only [Category.assoc]
      _ = Q (CommGroupScheme.groupHom ν ≫ i ≫ j) := hQ _ _
  have := LinearMap.congr_fun (LinearMap.congr_fun h x) y
  simpa only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe] using this

end Forms

/-- **The root arrangements of §4.3 from their inputs** (Waldspurger 2009, §4.3, pp. 142–143).
An invariant form on the cocharacters of `G`, the relative root data of `G̃` and of the
connected centralizer `D` with the tori `A_M̃` and `A_R`, the transfer of central directions
from `G` to `D` and the orthogonality of the extended form give a `CentralizerArrangement`. -/
theorem centralizerArrangement_of_inputs
    (hQ : TwistedCocharacterFormStatement.{u, v})
    (hG : TwistedRootDatumStatement.{u, v})
    (hD : CentralizerRootDatumStatement.{u, v, w})
    (hZ : CentralizerCentralDirectionStatement.{u, v, w})
    (hO : CentralizerOrthogonalityStatement.{u, v, w}) :
    CentralizerArrangementStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ _ X B U m T H _ _ i j P C L
  classical
  obtain ⟨Q, hQconj, hQδ, hQform⟩ := hQ T
  obtain ⟨A₀', i', hA', hi', hfin', ⟨D'⟩, L', h₀', hL'⟩ := hG T
  obtain ⟨A₀, i₀, hA, hi₀, hmono, hfin, ⟨D⟩, L₀, g, h₀, hcompat, hL₀⟩ := hD T P C L L'
  obtain ⟨β', hβ's, hβ'p, hβ'Q⟩ := hQform A₀' i' hA' hi'
  obtain ⟨β, hβs, hβp, hβQ⟩ := hQform A₀ (i₀ ≫ P.incl) hA hmono
  have:= hi'
  have:= hi₀
  have: FiniteDimensional ℝ (V A₀') := IsSplitTorus.finite_realCocharacterSpace hA'
  have: FiniteDimensional ℝ (V A₀) := IsSplitTorus.finite_realCocharacterSpace hA
  -- the two routes from the torus `A_R` to `G` agree
  have hD₀ : L₀.fM ≫ L.rM ≫ m = CommGroupScheme.groupHom L₀.f ≫ i₀ ≫ P.incl := by
    rw [← L.inLevi]
    simpa only [Category.assoc] using congrArg (· ≫ P.incl) L₀.inLevi
  have hroute : ∀ {Y : CommGroupScheme (Spec (CommRingCat.of F))} (κ : Y ⟶ L₀.torus),
      CommGroupScheme.groupHom κ ≫ L₀.fM ≫ L.rM ≫ m =
        CommGroupScheme.groupHom (κ ≫ L₀.f) ≫ i₀ ≫ P.incl := by
    intro Y κ
    rw [hD₀, groupHom_comp_assoc]
  have hG' : CommGroupScheme.groupHom L'.f ≫ i' =
      CommGroupScheme.groupHom (g ≫ L₀.f) ≫ i₀ ≫ P.incl := by
    rw [← L'.inLevi, ← hcompat]
    simp only [Category.assoc]
    exact hroute g
  -- the forms agree on the real cocharacters of `A_M̃`
  set φ := cocharacterMapReal (g ≫ L₀.f) with hφdef
  set φ' := cocharacterMapReal L'.f with hφ'def
  have hφ : ∀ s t, β (φ s) (φ t) = β' (φ' s) (φ' t) := by
    have h := bilinForm_eq_of_tmul (β₁ := β.compl₁₂ φ φ) (β₂ := β'.compl₁₂ φ' φ')
      (fun x y => by simp only [LinearMap.compl₁₂_apply]; exact hβs.eq _ _)
      (fun x y => by simp only [LinearMap.compl₁₂_apply]; exact hβ's.eq _ _) fun ν => by
        simp only [LinearMap.compl₁₂_apply, hφdef, hφ'def, cocharacterMapReal_tmul]
        rw [hβQ, hβ'Q, groupHom_comp_assoc ν L'.f, hG', groupHom_comp_assoc]
    intro s t
    simpa only [LinearMap.compl₁₂_apply] using LinearMap.congr_fun (LinearMap.congr_fun h s) t
  obtain ⟨N, emb, emb', hemb, hemb', hinner, hinner', hglued⟩ :=
    Langlands.LinearAlgebra.exists_isometric_gluing.{w'} β hβs hβp β' hβ's hβ'p φ φ' hφ
  have hglue_apply : ∀ s, emb (φ s) = emb' (φ' s) := fun s => LinearMap.congr_fun hglued s
  -- normalizer invariance on both sides
  have hinv' : ∀ (n : normalizerPoints i') (x y : V A₀'),
      ⟪emb' (normalizerAction i' n x), emb' (normalizerAction i' n y)⟫ = ⟪emb' x, emb' y⟫ := by
    intro n x y
    rw [hinner', hinner']
    exact bilinForm_normalizerAction (𝟙 G) Q hQconj hβ's.eq
      (fun ν => by rw [Category.comp_id]; exact hβ'Q ν) n x y
  have hinv : ∀ (n : normalizerPoints i₀) (x y : V A₀),
      ⟪emb (normalizerAction i₀ n x), emb (normalizerAction i₀ n y)⟫ = ⟪emb x, emb y⟫ := by
    intro n x y
    rw [hinner, hinner]
    exact bilinForm_normalizerAction P.incl Q hQconj hβs.eq hβQ n x y
  obtain ⟨R', Rr', hv', hR', hrefl', hlevi', hcent'⟩ :=
    exists_rootRealization hemb' hA' hfin' D' hinv'
  obtain ⟨R, Rr, hv, hR, hrefl, hlevi, hcent⟩ :=
    exists_rootRealization hemb hA hfin D hinv
  -- the kernel of the `θ`-fixed characters of `M` in `𝔞_R` is orthogonal to `𝔞_M̃`
  have horth : ∀ ν : cocharacterLattice L₀.torus,
      (∀ χ : fixedCharacters M T.leviAction,
        latticePairing L₀.torus (restrictCharacter (L₀.fM ≫ L.rM) χ.val) ν = 0) →
      ∀ ν' : cocharacterLattice L'.torus,
        ⟪Rr.vector (ν ≫ L₀.f), Rr'.vector (ν' ≫ L'.f)⟫ = 0 := by
    intro ν hν ν'
    have hO' := hO T P C L Q hQconj hQδ hQform L' L₀ g hcompat ν hν ν'
    have hsum : ((1 : ℝ) ⊗ₜ[ℤ] ((ν + ν' ≫ g) ≫ L₀.f) : V A₀) =
        (1 : ℝ) ⊗ₜ[ℤ] (ν ≫ L₀.f) + (1 : ℝ) ⊗ₜ[ℤ] ((ν' ≫ g) ≫ L₀.f) := by
      change cocharacterMapReal L₀.f ((1 : ℝ) ⊗ₜ[ℤ] (ν + ν' ≫ g)) = _
      rw [tmul_add, map_add]
      rfl
    have key : β ((1 : ℝ) ⊗ₜ[ℤ] (ν ≫ L₀.f) + (1 : ℝ) ⊗ₜ[ℤ] ((ν' ≫ g) ≫ L₀.f))
        ((1 : ℝ) ⊗ₜ[ℤ] (ν ≫ L₀.f) + (1 : ℝ) ⊗ₜ[ℤ] ((ν' ≫ g) ≫ L₀.f)) =
        β ((1 : ℝ) ⊗ₜ[ℤ] (ν ≫ L₀.f)) ((1 : ℝ) ⊗ₜ[ℤ] (ν ≫ L₀.f)) +
          β ((1 : ℝ) ⊗ₜ[ℤ] ((ν' ≫ g) ≫ L₀.f)) ((1 : ℝ) ⊗ₜ[ℤ] ((ν' ≫ g) ≫ L₀.f)) := by
      rw [← hsum, hβQ, hβQ, hβQ, ← hroute, ← hroute, ← hroute]
      exact hO'
    simp only [map_add, LinearMap.add_apply] at key
    have hxy : β ((1 : ℝ) ⊗ₜ[ℤ] (ν ≫ L₀.f)) ((1 : ℝ) ⊗ₜ[ℤ] ((ν' ≫ g) ≫ L₀.f)) = 0 := by
      linarith [hβs.eq ((1 : ℝ) ⊗ₜ[ℤ] (ν ≫ L₀.f)) ((1 : ℝ) ⊗ₜ[ℤ] ((ν' ≫ g) ≫ L₀.f))]
    have hy : emb' ((1 : ℝ) ⊗ₜ[ℤ] (ν' ≫ L'.f)) = emb ((1 : ℝ) ⊗ₜ[ℤ] ((ν' ≫ g) ≫ L₀.f)) := by
      rw [Category.assoc]
      exact (hglue_apply ((1 : ℝ) ⊗ₜ[ℤ] ν')).symm
    rw [hv, hv', hy, hinner]
    exact hxy
  refine ⟨{
    E := EuclideanSpace ℝ (ULift.{w'} (Fin N))
    A₀' := A₀'
    i' := i'
    R' := R'
    Rr' := Rr'
    V' := L'.toLeviTorus Rr'
    A₀ := A₀
    i₀ := i₀
    R := R
    Rr := Rr
    V := L₀.toLeviTorus Rr
    g := g
    compat := hcompat
    vector_eq := ?_
    orthogonal := ?_
    rootSet' := hR'
    leviSpace' := ?_
    rootSet := hR
    leviSpace := ?_
    central := ?_
    reflections' := hrefl'
    reflections := hrefl }⟩
  · intro ν
    change Rr'.vector (ν ≫ L'.f) = Rr.vector (ν ≫ g ≫ L₀.f)
    rw [hv', hv]
    exact (hglue_apply ((1 : ℝ) ⊗ₜ[ℤ] ν)).symm
  · exact horth
  · refine ⟨emb' h₀', ?_⟩
    change Rr'.subtorusSpace L'.f = _
    rw [RootRealization.subtorusSpace_eq_map Rr' hv' L'.f, hlevi' h₀']
    exact congrArg (Submodule.map emb') hL'
  · refine ⟨emb h₀, ?_⟩
    change Rr.subtorusSpace L₀.f = _
    rw [RootRealization.subtorusSpace_eq_map Rr hv L₀.f, hlevi h₀]
    exact congrArg (Submodule.map emb) hL₀
  · rw [hcent', hcent]
    rintro _ ⟨x, hx, rfl⟩
    have hflat : x ∈ L'.space := by
      rw [hL']
      rw [SetLike.mem_coe, mem_relativeCentralDirections] at hx
      exact (mem_rootAnnihilator _ _).2 fun α hα => hx α hα.1
    obtain ⟨s, rfl⟩ := LinearMap.mem_range.1 hflat
    exact ⟨φ s, hZ T P i' i₀ L'.f (g ≫ L₀.f) L'.split hA' hA hG' s hx, hglue_apply s⟩

end Langlands.Endoscopy.Weighted
