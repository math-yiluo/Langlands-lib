import Langlands.AlgebraicGeometry.FiniteEtale.OpenImmersionExtension
import Langlands.AlgebraicGeometry.Morphisms.FiniteCoproduct
import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleQuasiFinite
import Langlands.Shimura.Coefficients.EtaleTorsorPullback
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Extending finite geometric torsors over a dense open subscheme of a normal scheme

A surjective finite étale cover with an action of a finite group `G` is a finite geometric torsor
when its kernel comparison is an isomorphism. Over a connected locally Noetherian base, a
nonempty finite étale cover with such an action is a finite geometric torsor if the action is
free and transitive on one geometric fibre. For an open immersion `b : X ⟶ S` into an
irreducible locally Noetherian scheme with integrally closed domain stalks, a finite geometric
`G`-torsor on `X` on whose geometric fibre the kernel of `π₁(X) → π₁(S)` acts trivially extends
to a finite geometric `G`-torsor on `S`. See `TorsorExtension.md`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Shimura.Coefficients

noncomputable section

namespace Langlands.AlgebraicGeometry.FiniteEtale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section CoverEtale

variable (S : Scheme.{u})

/-- Finite étale covers as objects of the small étale category. -/
def coverToEtale : Cover S ⥤ S.Etale where
  obj Y := Scheme.Etale.mk Y.obj.hom
  map f := MorphismProperty.Over.homMk f.hom.left (Over.w f.hom)

@[simp] theorem coverToEtale_obj_left (Y : Cover S) :
    ((coverToEtale S).obj Y).left = Y.obj.left := rfl

@[simp] theorem coverToEtale_obj_hom (Y : Cover S) :
    ((coverToEtale S).obj Y).hom = Y.obj.hom := rfl

@[simp] theorem coverToEtale_map_left {Y Z : Cover S} (f : Y ⟶ Z) :
    ((coverToEtale S).map f).left = f.hom.left := rfl

end CoverEtale

/-- A morphism from a nonempty one-point scheme factors through exactly one summand of a
scheme coproduct. -/
theorem existsUnique_sigmaFactor {I : Type u} (Xs : I → Scheme.{u})
    {Z : Scheme.{u}} [Subsingleton Z] [Nonempty Z] (f : Z ⟶ ∐ Xs) :
    ∃! i : I, ∃ a : Z ⟶ Xs i, a ≫ Sigma.ι Xs i = f := by
  classical
  let z : Z := Classical.ofNonempty
  obtain ⟨⟨i, x⟩, hx⟩ := (AlgebraicGeometry.sigmaMk Xs).surjective (f z)
  have hx' : Sigma.ι Xs i x = f z := by
    simpa only [AlgebraicGeometry.sigmaMk_mk] using hx
  have hrange : Set.range f ⊆ Set.range (Sigma.ι Xs i) := by
    rintro _ ⟨w, rfl⟩
    exact ⟨x, hx'.trans (congrArg f (Subsingleton.elim z w))⟩
  refine ⟨i, ⟨IsOpenImmersion.lift (Sigma.ι Xs i) f hrange,
    IsOpenImmersion.lift_fac _ _ _⟩, ?_⟩
  rintro j ⟨a, ha⟩
  have hj : Sigma.ι Xs j (a z) = f z := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun q : Z ⟶ ∐ Xs => q z) ha
  exact congrArg Sigma.fst ((AlgebraicGeometry.sigmaι_eq_iff Xs j i _ _).mp (hj.trans hx'.symm))

section KernelComparison

variable {S : Scheme.{u}} {G : Type u} [Group G] (Q : Action (Cover S) G)

/-- The graph `y ↦ (y, g • y)` of the deck transformation of `g`. -/
def actionGraph (g : G) : Q.V.obj.left ⟶ pullback Q.V.obj.hom Q.V.obj.hom :=
  pullback.lift (𝟙 _) (Q.ρ g).asHom.hom.left (by rw [Category.id_comp, Over.w])

@[reassoc (attr := simp)]
theorem actionGraph_fst (g : G) :
    actionGraph Q g ≫ pullback.fst Q.V.obj.hom Q.V.obj.hom = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem actionGraph_snd (g : G) :
    actionGraph Q g ≫ pullback.snd Q.V.obj.hom Q.V.obj.hom = (Q.ρ g).asHom.hom.left :=
  pullback.lift_snd _ _ _

/-- The kernel comparison `∐_{g ∈ G} Y ⟶ Y ×_S Y`, equal to the graph of `g` on the summand
of `g`. -/
def kernelComparison : ∐ (fun _ : G => Q.V.obj.left) ⟶ pullback Q.V.obj.hom Q.V.obj.hom :=
  Sigma.desc (actionGraph Q)

@[reassoc (attr := simp)]
theorem ι_kernelComparison (g : G) :
    Sigma.ι (fun _ : G => Q.V.obj.left) g ≫ kernelComparison Q = actionGraph Q g :=
  Sigma.ι_comp_desc _ _

/-- Invertibility of the kernel comparison gives a unique deck transformation between any two
field-valued points in the same fibre. -/
theorem existsUnique_deck_of_isIso [IsIso (kernelComparison Q)]
    {Ω : Type u} [Field Ω] (a a' : Spec (.of Ω) ⟶ Q.V.obj.left)
    (h : a ≫ Q.V.obj.hom = a' ≫ Q.V.obj.hom) :
    ∃! g : G, a ≫ (Q.ρ g).asHom.hom.left = a' := by
  let c := pullback.lift a a' h
  let d := c ≫ inv (kernelComparison Q)
  obtain ⟨g, ⟨a₀, ha₀⟩, hg⟩ := existsUnique_sigmaFactor (fun _ : G => Q.V.obj.left) d
  have hc : a₀ ≫ actionGraph Q g = c := by
    rw [← ι_kernelComparison, ← Category.assoc, ha₀]
    simp only [d, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have ha : a₀ = a := by
    have he := congrArg (fun q => q ≫ pullback.fst Q.V.obj.hom Q.V.obj.hom) hc
    simpa only [Category.assoc, actionGraph_fst, Category.comp_id, c, pullback.lift_fst]
      using he
  have hga : a ≫ (Q.ρ g).asHom.hom.left = a' := by
    have he := congrArg (fun q => q ≫ pullback.snd Q.V.obj.hom Q.V.obj.hom) hc
    simpa only [ha, Category.assoc, actionGraph_snd, c, pullback.lift_snd] using he
  refine ⟨g, hga, fun g' hg' => hg g' ⟨a, ?_⟩⟩
  apply (cancel_mono (kernelComparison Q)).mp
  rw [Category.assoc, ι_kernelComparison]
  have hc' : a ≫ actionGraph Q g' = c := by
    apply pullback.hom_ext
    · simp only [Category.assoc, actionGraph_fst, Category.comp_id, c, pullback.lift_fst]
    · simpa only [Category.assoc, actionGraph_snd, c, pullback.lift_snd] using hg'
  rw [hc']
  simp only [d, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable [Finite G]

instance : IsProper (Sigma.desc fun _ : G => Q.V.obj.hom) :=
  FiniteCoproduct.isProper_sigmaDesc _ _ (fun _ => inferInstance)

instance : Etale (Sigma.desc fun _ : G => Q.V.obj.hom) :=
  IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun _ => inferInstance)

instance : IsFinite (Sigma.desc fun _ : G => Q.V.obj.hom) := by
  have := locallyQuasiFinite_of_etale (Sigma.desc fun _ : G => Q.V.obj.hom)
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- Over a connected locally Noetherian base, the kernel comparison is invertible as soon as `G`
acts freely and transitively on the geometric fibre at one geometric point. -/
theorem isIso_kernelComparison_of_fiber [ConnectedSpace S] [IsLocallyNoetherian S]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (hs : ∀ Y : Cover S, Finite (Fiber s Y))
    (hfree : ∀ a a' : Fiber s Q.V, ∃! g : G, a ≫ (Q.ρ g).asHom.hom = a') :
    IsIso (kernelComparison Q) := by
  let K₁ : Cover S := cover (Sigma.desc fun _ : G => Q.V.obj.hom)
  let K₂ : Cover S := cover (pullback.fst Q.V.obj.hom Q.V.obj.hom ≫ Q.V.obj.hom)
  let κ : K₁ ⟶ K₂ := ObjectProperty.homMk (Over.homMk (kernelComparison Q) (by
    apply Sigma.hom_ext
    intro g
    change Sigma.ι (fun _ : G => Q.V.obj.left) g ≫ kernelComparison Q ≫
        pullback.fst Q.V.obj.hom Q.V.obj.hom ≫ Q.V.obj.hom =
      Sigma.ι (fun _ : G => Q.V.obj.left) g ≫ Sigma.desc fun _ : G => Q.V.obj.hom
    rw [ι_kernelComparison_assoc, actionGraph_fst_assoc, Sigma.ι_comp_desc]))
  obtain ⟨hG, hF⟩ := geometricGaloisFiberFunctor s hs
  have hbij : Function.Bijective (fun x : Fiber s K₁ => x ≫ κ.hom) := by
    constructor
    · intro x₁ x₂ hx
      have hx' : x₁.left ≫ kernelComparison Q = x₂.left ≫ kernelComparison Q :=
        congrArg CommaMorphism.left hx
      obtain ⟨g₁, ⟨a₁, ha₁⟩, -⟩ :=
        existsUnique_sigmaFactor (Z := Spec (.of Ω)) (fun _ : G => Q.V.obj.left) x₁.left
      obtain ⟨g₂, ⟨a₂, ha₂⟩, -⟩ :=
        existsUnique_sigmaFactor (Z := Spec (.of Ω)) (fun _ : G => Q.V.obj.left) x₂.left
      rw [← ha₁, ← ha₂, Category.assoc, Category.assoc, ι_kernelComparison,
        ι_kernelComparison] at hx'
      have h₁ : a₁ = a₂ := by
        simpa using congrArg (fun q => q ≫ pullback.fst Q.V.obj.hom Q.V.obj.hom) hx'
      subst h₁
      have h₂ : a₁ ≫ (Q.ρ g₁).asHom.hom.left = a₁ ≫ (Q.ρ g₂).asHom.hom.left := by
        simpa using congrArg (fun q => q ≫ pullback.snd Q.V.obj.hom Q.V.obj.hom) hx'
      have hs₁ : a₁ ≫ Q.V.obj.hom = s := by
        have := Over.w x₁
        rw [← ha₁, Category.assoc] at this
        change a₁ ≫ Sigma.ι (fun _ : G => Q.V.obj.left) g₁ ≫
          (Sigma.desc fun _ : G => Q.V.obj.hom) = s at this
        rwa [Sigma.ι_comp_desc] at this
      let y : Fiber s Q.V := Over.homMk a₁ hs₁
      obtain ⟨g, -, hg⟩ := hfree y (y ≫ (Q.ρ g₁).asHom.hom)
      have e₁ := hg g₁ rfl
      have e₂ := hg g₂ (by
        apply Over.OverMorphism.ext
        exact h₂.symm)
      subst e₁
      subst e₂
      apply Over.OverMorphism.ext
      rw [← ha₁, ← ha₂]
    · intro z
      let a : Fiber s Q.V := Over.homMk (z.left ≫ pullback.fst Q.V.obj.hom Q.V.obj.hom)
        (by rw [Category.assoc]; exact Over.w z)
      let a' : Fiber s Q.V := Over.homMk (z.left ≫ pullback.snd Q.V.obj.hom Q.V.obj.hom)
        (by rw [Category.assoc, ← pullback.condition]; exact Over.w z)
      obtain ⟨g, hg, -⟩ := hfree a a'
      refine ⟨Over.homMk ((z.left ≫ pullback.fst Q.V.obj.hom Q.V.obj.hom) ≫
          Sigma.ι (fun _ : G => Q.V.obj.left) g) (by
          change ((z.left ≫ pullback.fst Q.V.obj.hom Q.V.obj.hom) ≫
            Sigma.ι (fun _ : G => Q.V.obj.left) g) ≫ (Sigma.desc fun _ : G => Q.V.obj.hom) = s
          rw [Category.assoc, Category.assoc, Sigma.ι_comp_desc]
          exact Over.w z), ?_⟩
      apply Over.OverMorphism.ext
      change ((z.left ≫ pullback.fst _ _) ≫ Sigma.ι (fun _ : G => Q.V.obj.left) g) ≫
        kernelComparison Q = z.left
      rw [Category.assoc, ι_kernelComparison]
      apply pullback.hom_ext
      · simp
      · have hg' := congrArg CommaMorphism.left hg
        simp only [a, a', Over.comp_left, Over.homMk_left] at hg'
        simpa using hg'
  have : IsIso ((fiberFunctor s hs).map κ) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso κ := isIso_of_reflects_iso κ (fiberFunctor s hs)
  exact inferInstanceAs (IsIso ((coverToScheme S).map κ))

/-- **Torsor criterion.** Over a connected locally Noetherian base, a nonempty finite étale
cover with an action of a finite group `G` that is free and transitive on the geometric fibre at
one geometric point is a finite geometric torsor. -/
theorem isFiniteGeometricTorsor_of_fiber [ConnectedSpace S] [IsLocallyNoetherian S]
    [Nonempty Q.V.obj.left]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (hs : ∀ Y : Cover S, Finite (Fiber s Y))
    (hfree : ∀ a a' : Fiber s Q.V, ∃! g : G, a ≫ (Q.ρ g).asHom.hom = a') :
    IsFiniteGeometricTorsor S (((coverToEtale S).mapAction G).obj Q) := by
  have := isIso_kernelComparison_of_fiber Q s hs hfree
  refine ⟨inferInstance, Q.V.property.1,
    EtaleNormalLocallyIrreducible.surjective_of_isFinite_of_etale Q.V.obj.hom, ?_⟩
  intro Ω' _ _ a a' h
  exact existsUnique_deck_of_isIso Q a a' h

end KernelComparison

section TorsorCover

variable {S X : Scheme.{u}} {G : Type u} [Group G]

/-- The finite étale cover underlying a finite geometric torsor. -/
def torsorCover (P : Action X.Etale G) (hP : IsFiniteGeometricTorsor X P) : Cover X :=
  haveI := hP.2.1; cover P.V.hom

variable (P : Action X.Etale G) (hP : IsFiniteGeometricTorsor X P)

@[simp] theorem torsorCover_obj_left : (torsorCover P hP).obj.left = P.V.left := rfl

@[simp] theorem torsorCover_obj_hom : (torsorCover P hP).obj.hom = P.V.hom := rfl

/-- The deck transformation of `g` on the underlying cover of a finite geometric torsor. -/
def torsorCoverAction (g : G) : torsorCover P hP ⟶ torsorCover P hP :=
  ObjectProperty.homMk (Over.homMk (P.ρ g).asHom.left (MorphismProperty.Over.w _))

@[simp] theorem torsorCoverAction_hom_left (g : G) :
    (torsorCoverAction P hP g).hom.left = (P.ρ g).asHom.left := rfl

theorem torsorCoverAction_one : torsorCoverAction P hP 1 = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  simp [torsorCoverAction]
  rfl

theorem torsorCoverAction_mul (g h : G) :
    torsorCoverAction P hP (g * h) = torsorCoverAction P hP h ≫ torsorCoverAction P hP g := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  simp [torsorCoverAction]
  rfl

/-- **Fixed points in a torsor fibre.** If an element of the fundamental group fixes one point of
a geometric fibre of a finite geometric torsor, it fixes every point of that fibre: any other
point is the image of the fixed one under a deck transformation, and deck transformations commute
with the monodromy action. -/
theorem torsorCover_smul_eq_of_smul_eq {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ X) (ht : ∀ Y : Cover X, Finite (Fiber t Y))
    (τ : FundamentalGroup t ht) (y₁ : Fiber t (torsorCover P hP)) (h₁ : τ • y₁ = y₁)
    (y : Fiber t (torsorCover P hP)) : τ • y = y := by
  have hw : y₁.left ≫ P.V.hom = y.left ≫ P.V.hom :=
    (show y₁.left ≫ P.V.hom = t from Over.w y₁).trans
      (show y.left ≫ P.V.hom = t from Over.w y).symm
  obtain ⟨g, hg, -⟩ := hP.2.2.2 Ω y₁.left y.left hw
  have hy : y = y₁ ≫ (torsorCoverAction P hP g).hom := Over.OverMorphism.ext hg.symm
  rw [hy, smul_naturality, h₁]

/-- **Fixed points in a pulled-back torsor fibre.** Let `b : X' ⟶ X`, let `P` be a finite
geometric torsor on `X` and `t'` a geometric point of `X'`. If the image of `τ ∈ π₁(X', t')` in
`π₁(X, t' ≫ b)` fixes one point of the fibre of `P` over `t' ≫ b`, then `τ` fixes every point of
the fibre over `t'` of the pullback of `P` along `b`. -/
theorem torsorCover_pullback_smul_eq_of_smul_eq {X' : Scheme.{u}} (b : X' ⟶ X)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (t' : Spec (.of Ω) ⟶ X') (ht' : ∀ Y : Cover X', Finite (Fiber t' Y))
    (hs : ∀ Y : Cover X, Finite (Fiber (t' ≫ b) Y))
    (τ : FundamentalGroup t' ht') (y₁ : Fiber (t' ≫ b) (torsorCover P hP))
    (h₁ : fundamentalGroupMap b t' (t' ≫ b) rfl ht' hs τ • y₁ = y₁)
    (y : Fiber t' (torsorCover ((etaleTorsorPullbackFunctor b G).obj P)
      (IsFiniteGeometricTorsor.pullback b P hP))) : τ • y = y := by
  refine torsorCover_smul_eq_of_smul_eq ((etaleTorsorPullbackFunctor b G).obj P)
    (IsFiniteGeometricTorsor.pullback b P hP) t' ht' τ
    (show Fiber t' (torsorCover _ (IsFiniteGeometricTorsor.pullback b P hP)) from
      pullbackFiberEquiv b t' (t' ≫ b) rfl (torsorCover P hP) y₁) ?_ y
  exact (pullbackFiberEquiv_smul b t' (t' ≫ b) rfl ht' hs τ (torsorCover P hP) y₁).symm.trans
    (congrArg _ h₁)

variable {b : X ⟶ S}

/-- The `G`-action on a finite étale cover `𝒴` of `S` transported from a finite geometric torsor
`P` on `X` along an isomorphism `e` of the pullback of `𝒴` with the cover underlying `P`, when
pullback along `b` is fully faithful. -/
def torsorExtensionAction (𝒴 : Cover S) (e : (pullbackFunctor b).obj 𝒴 ≅ torsorCover P hP)
    [(pullbackFunctor b).Full] [(pullbackFunctor b).Faithful] : Action (Cover S) G where
  V := 𝒴
  ρ :=
    { toFun g := End.of ((pullbackFunctor b).preimage
        (e.hom ≫ torsorCoverAction P hP g ≫ e.inv))
      map_one' := by
        apply End.ext
        apply (pullbackFunctor b).map_injective
        simp [torsorCoverAction_one]
      map_mul' g h := by
        apply End.ext
        apply (pullbackFunctor b).map_injective
        simp [torsorCoverAction_mul] }

@[simp] theorem torsorExtensionAction_V (𝒴 : Cover S)
    (e : (pullbackFunctor b).obj 𝒴 ≅ torsorCover P hP)
    [(pullbackFunctor b).Full] [(pullbackFunctor b).Faithful] :
    (torsorExtensionAction P hP 𝒴 e).V = 𝒴 := rfl

theorem pullbackFunctor_map_torsorExtensionAction (𝒴 : Cover S)
    (e : (pullbackFunctor b).obj 𝒴 ≅ torsorCover P hP)
    [(pullbackFunctor b).Full] [(pullbackFunctor b).Faithful] (g : G) :
    (pullbackFunctor b).map ((torsorExtensionAction P hP 𝒴 e).ρ g).asHom =
      e.hom ≫ torsorCoverAction P hP g ≫ e.inv :=
  Functor.map_preimage _ _

end TorsorCover

/-- Pulling back the étale action of a cover action along `b` gives the pullbacks of the cover
morphisms. -/
theorem etaleTorsorPullbackFunctor_mapAction_ρ_left {S X : Scheme.{u}} (b : X ⟶ S)
    {G : Type u} [Group G] (Q : Action (Cover S) G) (g : G) :
    (((etaleTorsorPullbackFunctor b G).obj
      (((coverToEtale S).mapAction G).obj Q)).ρ g).asHom.left =
      ((pullbackFunctor b).map (Q.ρ g).asHom).hom.left := by
  apply pullback.hom_ext
  · rw [etaleTorsorPullbackFunctor_ρ_fst]
    exact (pullbackFunctor_map_hom_left_fst b (Q.ρ g).asHom).symm
  · rw [etaleTorsorPullbackFunctor_ρ_snd]
    exact (pullbackFunctor_map_hom_left_snd b (Q.ρ g).asHom).symm

section Extension

variable {S X : Scheme.{u}} [IrreducibleSpace S] [IsLocallyNoetherian S]
  (hS : ∀ s : S, IsDomain (S.presheaf.stalk s) ∧ IsIntegrallyClosed (S.presheaf.stalk s))
  (b : X ⟶ S) [IsOpenImmersion b]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ X)
  (ht : ∀ Y : Cover X, Finite (Fiber t Y)) (hs : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y))
  {G : Type u} [Group G]

include hS in
/-- **Extension of finite geometric torsors.** Let `b : X ⟶ S` be an open immersion into an
irreducible locally Noetherian scheme whose stalks are integrally closed domains, and `t` a
geometric point of `X`. A finite geometric `G`-torsor on `X` on whose geometric fibre at `t` the
kernel of `π₁(X, t) → π₁(S, t ≫ b)` acts trivially is the pullback along `b` of a finite
geometric `G`-torsor on `S`. -/
theorem exists_isFiniteGeometricTorsor_extension (P : Action X.Etale G)
    (hP : IsFiniteGeometricTorsor X P)
    (hker : ∀ τ : FundamentalGroup t ht, fundamentalGroupMap b t (t ≫ b) rfl ht hs τ = 1 →
      ∀ y : Fiber t (torsorCover P hP), τ • y = y) :
    ∃ T : Action S.Etale G, IsFiniteGeometricTorsor S T ∧
      Nonempty ((etaleTorsorPullbackFunctor b G).obj T ≅ P) := by
  obtain ⟨𝒴, ⟨e⟩⟩ := exists_pullback_iso_of_ker_smul_eq hS b t ht hs (torsorCover P hP) hker
  have := pullbackFunctor_full hS b t ht hs
  have := pullbackFunctor_faithful b t hs
  have : Finite G := hP.1
  let Q := torsorExtensionAction P hP 𝒴 e
  have hQ (g : G) : (pullbackFunctor b).map (Q.ρ g).asHom =
      e.hom ≫ torsorCoverAction P hP g ≫ e.inv :=
    pullbackFunctor_map_torsorExtensionAction P hP 𝒴 e g
  have hie : e.inv.hom ≫ e.hom.hom = 𝟙 _ := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, e.inv_hom_id]
    rfl
  let φ : Fiber (t ≫ b) 𝒴 ≃ Fiber t (torsorCover P hP) :=
    (pullbackFiberEquiv b t (t ≫ b) rfl 𝒴).trans ((pointFunctor t).mapIso e).toEquiv
  have hφ (g : G) (a : Fiber (t ≫ b) 𝒴) :
      φ (a ≫ (Q.ρ g).asHom.hom) = φ a ≫ (torsorCoverAction P hP g).hom := by
    change pullbackFiberEquiv b t (t ≫ b) rfl 𝒴 (a ≫ (Q.ρ g).asHom.hom) ≫ e.hom.hom =
      (pullbackFiberEquiv b t (t ≫ b) rfl 𝒴 a ≫ e.hom.hom) ≫ (torsorCoverAction P hP g).hom
    rw [pullbackFiberEquiv_comp_hom, hQ]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    rw [hie, Category.comp_id]
  have hfree : ∀ a a' : Fiber (t ≫ b) Q.V, ∃! g : G, a ≫ (Q.ρ g).asHom.hom = a' := by
    intro a a'
    have hw : (φ a).left ≫ P.V.hom = (φ a').left ≫ P.V.hom :=
      (show (φ a).left ≫ P.V.hom = t from Over.w (φ a)).trans
        (show (φ a').left ≫ P.V.hom = t from Over.w (φ a')).symm
    obtain ⟨g, hg, huniq⟩ := hP.2.2.2 Ω (φ a).left (φ a').left hw
    have key (g : G) :
        a ≫ (Q.ρ g).asHom.hom = a' ↔ (φ a).left ≫ (P.ρ g).asHom.left = (φ a').left := by
      rw [← φ.apply_eq_iff_eq, hφ]
      constructor
      · intro h
        exact congrArg CommaMorphism.left h
      · intro h
        exact Over.OverMorphism.ext h
    exact ⟨g, (key g).mpr hg, fun g' hg' => huniq g' ((key g').mp hg')⟩
  have : Nonempty Q.V.obj.left := by
    obtain ⟨y, -⟩ := hP.2.2.1 (t (Classical.arbitrary _))
    exact ⟨pullback.fst 𝒴.obj.hom b
      (e.inv.hom.left (show (torsorCover P hP).obj.left from y))⟩
  have hT := isFiniteGeometricTorsor_of_fiber Q (t ≫ b) hs hfree
  refine ⟨((coverToEtale S).mapAction G).obj Q, hT, ⟨Action.mkIso
    (MorphismProperty.Over.isoMk ((coverToScheme X).mapIso e) (Over.w e.hom.hom)) ?_⟩⟩
  intro g
  apply MorphismProperty.Over.Hom.ext
  have h1 : ((pullbackFunctor b).map (Q.ρ g).asHom ≫ e.hom).hom.left =
      (e.hom ≫ torsorCoverAction P hP g).hom.left := by
    rw [hQ]
    simp
  exact (congrArg (· ≫ e.hom.hom.left)
    (etaleTorsorPullbackFunctor_mapAction_ρ_left b Q g)).trans h1

end Extension

end Langlands.AlgebraicGeometry.FiniteEtale
