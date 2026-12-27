import Langlands.Endoscopy.Weighted.CentralizerArrangementProof
import Langlands.Endoscopy.Weighted.TwistOriginalMetric

/-! # One ambient metric for all centralizer arrangements -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.RealTorusSpace GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w' z
attribute [local instance] twistedHeightTopology
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

namespace TwistedLeviModel
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  (T : TwistedLeviModel B U m)

/-- A conjugation and twist invariant form, its restriction to the torus
of a minimal twisted Levi, and a reference realization for the original
weight. All these data are chosen before the semisimple point. -/
structure AmbientMetric where
  Q : ((Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) → ℝ
  conj : ∀ (g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G), Q (c ≫ (G.innerIso g).hom) = Q c
  twist : ∀ c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G, Q (c ≫ T.δ.hom) = Q c
  form : ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (s : S.toGrp ⟶ G),
    IsSplitTorus S.toGrp → Mono s.hom.hom.left →
    ∃ β : LinearMap.BilinForm ℝ (V S), β.IsSymm ∧ (∀ x, x ≠ 0 → 0 < β x x) ∧
      ∀ ν : cocharacterLattice S,
        β ((1 : ℝ) ⊗ₜ[ℤ] ν) ((1 : ℝ) ⊗ₜ[ℤ] ν) = Q (CommGroupScheme.groupHom ν ≫ s)
  A : CommGroupScheme (Spec (CommRingCat.of F))
  i : A.toGrp ⟶ G
  split : IsSplitTorus A.toGrp
  mono : Mono i.hom.hom.left
  finite : (relativeRoots i).Finite
  reflections : haveI := mono; RelativeRootReflectionData i
  levi : LeviTorusData i m T.δ.hom T.leviAction
  direction : V A
  flat : levi.space = rootFlat i direction
  β : LinearMap.BilinForm ℝ (V A)
  symm : β.IsSymm
  pos : ∀ x, x ≠ 0 → 0 < β x x
  diag : ∀ ν : cocharacterLattice A,
    β ((1 : ℝ) ⊗ₜ[ℤ] ν) ((1 : ℝ) ⊗ₜ[ℤ] ν) = Q (CommGroupScheme.groupHom ν ≫ i)
  E : Type w'
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  R : Finset E
  realization : RootRealization i R
  gram : ∀ ν ν' : cocharacterLattice A,
    ⟪realization.vector ν, realization.vector ν'⟫ = β (1 ⊗ₜ ν) (1 ⊗ₜ ν')
  roots : IsRootSet R
  space : IsLeviSpace R (realization.subtorusSpace levi.f)

attribute [instance] AmbientMetric.normed AmbientMetric.inner AmbientMetric.finiteDimensional

/-- Construct the original metric from the twisted cocharacter form and
root datum, without requiring any matching class. -/
theorem exists_ambientMetric : Nonempty (AmbientMetric.{u,v,w'} T) := by
  obtain ⟨Q, hc, ht, hf⟩ := twistedCocharacterFormStatement T
  obtain ⟨A, i, hA, hi, hfin, ⟨D⟩, L, y, hL⟩ := twistedRootDatum T
  obtain ⟨β, hs, hp, hd⟩ := hf A i hA hi
  have := hi
  have : FiniteDimensional ℝ (V A) := IsSplitTorus.finite_realCocharacterSpace hA
  obtain ⟨N, e, _, he, _, hinner, _, _⟩ := Langlands.LinearAlgebra.exists_isometric_gluing.{w'}
    β hs hp β hs hp LinearMap.id LinearMap.id (fun _ _ => rfl)
  have hinv : ∀ (n : normalizerPoints i) (x y : V A),
      ⟪e (normalizerAction i n x), e (normalizerAction i n y)⟫ = ⟪e x, e y⟫ := by
    intro n x y
    rw [hinner, hinner]
    exact bilinForm_normalizerAction (𝟙 G) Q hc hs.eq
      (fun ν => by rw [Category.comp_id]; exact hd ν) n x y
  obtain ⟨R, Rr, hv, hr, _, hl, _⟩ := exists_rootRealization he hA hfin D hinv
  refine ⟨⟨Q, hc, ht, hf, A, i, hA, hi, hfin, D, L, y, hL, β, hs, hp, hd,
    EuclideanSpace ℝ (ULift.{w'} (Fin N)), R, Rr, ?_, hr, e y, ?_⟩⟩
  · intro ν ν'
    rw [hv, hv, hinner]
  · rw [RootRealization.subtorusSpace_eq_map Rr hv L.f, hl y]
    exact congrArg (Submodule.map e) hL

namespace AmbientMetric
variable {T} (K : AmbientMetric.{u,v,w'} T)
  {H : Type w} [Group H] [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H}
  (P : CentralizerPoint T i j) (C : CentralizerModel P) (L : CentralizerLevi C)

/-- The twisted weight in the fixed reference realization. -/
def weight := T.originalWeight (K.levi.toLeviTorus K.realization)

/-- Refine the construction of `centralizerArrangement_of_inputs` by
retaining the original torus and bilinear form in the gluing. The root
spaces may change, but the ambient weight is the one fixed by `K`. -/
theorem exists_arrangement : ∃ A : CentralizerArrangement.{u,v,w,z} L,
    T.originalWeight A.V' = K.weight := by
  classical
  rcases K with @⟨Q, hQconj, hQδ, hQform, A₀', i', hA', hi', hfin', D', L', h₀', hL',
    β', hβ's, hβ'p, hβ'Q, E₀, _, _, _, R₀, Rr₀, hgram, _, _⟩
  obtain ⟨A₀, i₀, hA, hi₀, hmono, hfin, ⟨D⟩, L₀, g, h₀, hcompat, hL₀⟩ :=
    centralizerRootDatum T P C L L'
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
    Langlands.LinearAlgebra.exists_isometric_gluing.{z} β hβs hβp β' hβ's hβ'p φ φ' hφ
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
    have hO' := centralizerOrthogonality T P C L Q hQconj hQδ hQform L' L₀ g hcompat ν hν ν'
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
  have weight_eq : T.originalWeight (L'.toLeviTorus Rr') = T.originalWeight (L'.toLeviTorus Rr₀) := by
    funext x
    refine originalWeight_isometry Rr₀ Rr' T L' ?_ x
    intro ν ν'
    rw [hgram, hv', hv', hinner']
  refine ⟨{
    E := EuclideanSpace ℝ (ULift.{z} (Fin N))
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
    reflections := hrefl }, weight_eq⟩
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
    exact ⟨φ s, centralizerCentralDirection T P i' i₀ L'.f (g ≫ L₀.f) L'.split hA' hA hG' s hx, hglue_apply s⟩

end AmbientMetric
end TwistedLeviModel
end Langlands.Endoscopy.Weighted
