import Langlands.AlgebraicGeometry.FiniteEtale.TorsorExtension
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap

/-! # Finite geometric torsors over coproducts of schemes

For a family of finite geometric `G`-torsors `T c` on schemes `S c`, the sum of the structure
maps `∐ T c ⟶ ∐ S c` with the summed deck transformations is a finite geometric `G`-torsor on
`∐ S c`. If a scheme `X` is a finite coproduct of open pieces `X c ⟶ X`, a morphism
`j : X ⟶ ∐ S c` restricts on each piece to `b c : X c ⟶ S c`, and the restriction of a
`G`-torsor `P` on `X` to each piece is identified with the pullback of `T c` along `b c`, then
these identifications glue to a morphism of `G`-torsors from `P` to the pullback of the summed
torsor along `j`. See `TorsorCoproduct.md`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Shimura.Coefficients

noncomputable section

namespace Langlands.AlgebraicGeometry.FiniteEtale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section SigmaMap

variable {ι : Type u} {X Y : ι → Scheme.{u}} (f : ∀ c, X c ⟶ Y c)

instance sigmaMap_isFinite [∀ c, IsFinite (f c)] : IsFinite (Limits.Sigma.map f) :=
  IsZariskiLocalAtTarget.sigmaMap @IsFinite f (fun _ => inferInstance)

instance sigmaMap_etale [∀ c, Etale (f c)] : Etale (Limits.Sigma.map f) :=
  IsZariskiLocalAtTarget.sigmaMap @Etale f (fun _ => inferInstance)

instance sigmaMap_surjective [∀ c, Surjective (f c)] : Surjective (Limits.Sigma.map f) :=
  IsZariskiLocalAtTarget.sigmaMap @Surjective f (fun _ => inferInstance)

end SigmaMap

section SigmaTorsor

variable {ι : Type u} {S : ι → Scheme.{u}} {G : Type u} [Group G]
  (T : ∀ c, Action (S c).Etale G)

/-- The sum of the structure maps of a family of étale schemes with group action. -/
abbrev sigmaTorsorHom : ∐ (fun c => (T c).V.left) ⟶ ∐ S :=
  Limits.Sigma.map fun c => (T c).V.hom

instance : Etale (sigmaTorsorHom T) :=
  IsZariskiLocalAtTarget.sigmaMap @Etale _ (fun c => (T c).V.prop)

/-- The sum of the deck transformations of `g`. -/
def sigmaTorsorDeck (g : G) : ∐ (fun c => (T c).V.left) ⟶ ∐ (fun c => (T c).V.left) :=
  Limits.Sigma.map fun c => ((T c).ρ g).asHom.left

@[reassoc (attr := simp)]
theorem ι_sigmaTorsorDeck (g : G) (c : ι) :
    Sigma.ι (fun c => (T c).V.left) c ≫ sigmaTorsorDeck T g =
      ((T c).ρ g).asHom.left ≫ Sigma.ι (fun c => (T c).V.left) c := by
  simp [sigmaTorsorDeck]

@[reassoc (attr := simp)]
theorem sigmaTorsorDeck_hom (g : G) :
    sigmaTorsorDeck T g ≫ sigmaTorsorHom T = sigmaTorsorHom T := by
  apply Sigma.hom_ext
  intro c
  simp [sigmaTorsorDeck]

theorem sigmaTorsorDeck_one : sigmaTorsorDeck T 1 = 𝟙 _ := by
  apply Sigma.hom_ext
  intro c
  simp [sigmaTorsorDeck]
  exact Category.id_comp _

theorem sigmaTorsorDeck_mul (g h : G) :
    sigmaTorsorDeck T (g * h) = sigmaTorsorDeck T h ≫ sigmaTorsorDeck T g := by
  apply Sigma.hom_ext
  intro c
  simp [sigmaTorsorDeck]
  exact Category.assoc _ _ _

/-- The sum of a family of étale schemes with `G`-action, as an étale scheme with `G`-action over
the coproduct of the bases. -/
def sigmaTorsor : Action (∐ S).Etale G where
  V := Scheme.Etale.mk (sigmaTorsorHom T)
  ρ :=
    { toFun g := End.of (MorphismProperty.Over.homMk (sigmaTorsorDeck T g)
        (sigmaTorsorDeck_hom T g))
      map_one' := by
        apply End.ext
        apply MorphismProperty.Over.Hom.ext
        exact sigmaTorsorDeck_one T
      map_mul' g h := by
        apply End.ext
        apply MorphismProperty.Over.Hom.ext
        exact sigmaTorsorDeck_mul T g h }

@[simp] theorem sigmaTorsor_V_left : (sigmaTorsor T).V.left = ∐ (fun c => (T c).V.left) := rfl

@[simp] theorem sigmaTorsor_V_hom : (sigmaTorsor T).V.hom = sigmaTorsorHom T := rfl

@[simp] theorem sigmaTorsor_ρ_left (g : G) :
    ((sigmaTorsor T).ρ g).asHom.left = sigmaTorsorDeck T g := rfl

/-- **Sums of torsors.** The sum of a family of finite geometric `G`-torsors is a finite
geometric `G`-torsor over the coproduct of the bases. -/
theorem sigmaTorsor_isFiniteGeometricTorsor [Finite G]
    (hT : ∀ c, IsFiniteGeometricTorsor (S c) (T c)) :
    IsFiniteGeometricTorsor (∐ S) (sigmaTorsor T) := by
  have hfin (c : ι) : IsFinite (T c).V.hom := (hT c).2.1
  have hsurj (c : ι) : Surjective (T c).V.hom := ⟨(hT c).2.2.1⟩
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · exact IsZariskiLocalAtTarget.sigmaMap @IsFinite _ hfin
  · exact (IsZariskiLocalAtTarget.sigmaMap @Surjective _ hsurj).surj
  · intro Ω _ _ a b hab
    have hab' : a ≫ sigmaTorsorHom T = b ≫ sigmaTorsorHom T := hab
    obtain ⟨c, ⟨a₀, ha₀⟩, -⟩ :=
      existsUnique_sigmaFactor (Z := Spec (.of Ω)) (fun c => (T c).V.left) a
    obtain ⟨c', ⟨b₀, hb₀⟩, -⟩ :=
      existsUnique_sigmaFactor (Z := Spec (.of Ω)) (fun c => (T c).V.left) b
    obtain ⟨d, -, hd⟩ := existsUnique_sigmaFactor (Z := Spec (.of Ω)) S (a ≫ sigmaTorsorHom T)
    have hcd : c = d := hd c ⟨a₀ ≫ (T c).V.hom, by
      rw [← ha₀, Category.assoc, Category.assoc]
      simp [sigmaTorsorHom]⟩
    have hc'd : c' = d := hd c' ⟨b₀ ≫ (T c').V.hom, by
      rw [hab', ← hb₀, Category.assoc, Category.assoc]
      simp [sigmaTorsorHom]⟩
    subst d
    subst c'
    have h₀ : a₀ ≫ (T c).V.hom = b₀ ≫ (T c).V.hom := by
      apply (cancel_mono (Sigma.ι S c)).mp
      have h₁ : a ≫ sigmaTorsorHom T = a₀ ≫ (T c).V.hom ≫ Sigma.ι S c := by
        rw [← ha₀, Category.assoc]
        simp [sigmaTorsorHom]
      have h₂ : b ≫ sigmaTorsorHom T = b₀ ≫ (T c).V.hom ≫ Sigma.ι S c := by
        rw [← hb₀, Category.assoc]
        simp [sigmaTorsorHom]
      rw [Category.assoc, Category.assoc, ← h₁, ← h₂, hab']
    obtain ⟨g, hg, hu⟩ := (hT c).2.2.2 Ω a₀ b₀ h₀
    refine ⟨g, ?_, fun g' hg' => hu g' ?_⟩
    · show a ≫ sigmaTorsorDeck T g = b
      rw [← ha₀, ← hb₀, Category.assoc, ι_sigmaTorsorDeck, ← Category.assoc, hg]
    · apply (cancel_mono (Sigma.ι (fun c => (T c).V.left) c)).mp
      rw [Category.assoc, ← ι_sigmaTorsorDeck, ← Category.assoc, ha₀, hb₀]
      exact hg'

end SigmaTorsor

section Comparison

variable {X : Scheme.{u}} {ι : Type u} [Finite ι] {Xc : ι → Scheme.{u}} {ιX : ∀ c, Xc c ⟶ X}
  (hX : IsColimit (Cofan.mk X ιX))

include hX in
/-- Over a finite coproduct decomposition of `X`, every scheme over `X` is the coproduct of its
restrictions to the pieces. -/
theorem nonempty_isColimit_pullbackCofan {Y : Scheme.{u}} (f : Y ⟶ X) :
    Nonempty (IsColimit (Cofan.mk Y fun c => pullback.fst f (ιX c))) := by
  refine ((FinitaryExtensive.isVanKampen_finiteCoproducts hX)
    (Cofan.mk Y fun c => pullback.fst f (ιX c))
    (Discrete.natTrans fun c => pullback.snd f (ιX c.as)) f ?_
    (NatTrans.Equifibered.of_discrete _)).mpr ?_
  · ext c
    simp [pullback.condition]
  · intro c
    exact IsPullback.of_hasPullback f (ιX c.as)

variable {S : ι → Scheme.{u}} {G : Type u} [Group G] (T : ∀ c, Action (S c).Etale G)
  (b : ∀ c, Xc c ⟶ S c) (j : X ⟶ ∐ S) (hj : ∀ c, ιX c ≫ j = b c ≫ Sigma.ι S c)
  (P : Action X.Etale G)
  (e : ∀ c, (etaleTorsorPullbackFunctor (b c) G).obj (T c) ≅
    (etaleTorsorPullbackFunctor (ιX c) G).obj P)

/-- The comparison on the restriction of `P` to the piece `c`: the inverse of the given
identification, followed by the inclusion of the pullback of `T c` into the pullback of the
summed torsor. -/
def sigmaComparisonPiece (c : ι) :
    pullback P.V.hom (ιX c) ⟶ pullback (sigmaTorsorHom T) j :=
  (e c).inv.hom.left ≫ pullback.map (T c).V.hom (b c) (sigmaTorsorHom T) j
    (Sigma.ι (fun c => (T c).V.left) c) (ιX c) (Sigma.ι S c) (by simp [sigmaTorsorHom])
    (hj c).symm

omit [Finite ι] in
@[reassoc (attr := simp)]
theorem sigmaComparisonPiece_fst (c : ι) :
    sigmaComparisonPiece T b j hj P e c ≫ pullback.fst (sigmaTorsorHom T) j =
      (e c).inv.hom.left ≫ pullback.fst (T c).V.hom (b c) ≫
        Sigma.ι (fun c => (T c).V.left) c := by
  simp [sigmaComparisonPiece]

omit [Finite ι] in
@[reassoc (attr := simp)]
theorem sigmaComparisonPiece_snd (c : ι) :
    sigmaComparisonPiece T b j hj P e c ≫ pullback.snd (sigmaTorsorHom T) j =
      pullback.snd P.V.hom (ιX c) ≫ ιX c := by
  have hw := MorphismProperty.Over.w (e c).inv.hom
  simp only [etaleTorsorPullbackFunctor_obj_hom] at hw
  simp only [sigmaComparisonPiece, Category.assoc, pullback.lift_snd, pullback.map]
  rw [← Category.assoc, hw]

/-- The glued comparison on underlying schemes. -/
def sigmaComparisonLeft : P.V.left ⟶ pullback (sigmaTorsorHom T) j :=
  Cofan.IsColimit.desc (nonempty_isColimit_pullbackCofan hX P.V.hom).some
    (sigmaComparisonPiece T b j hj P e)

@[reassoc (attr := simp)]
theorem fst_sigmaComparisonLeft (c : ι) :
    pullback.fst P.V.hom (ιX c) ≫ sigmaComparisonLeft hX T b j hj P e =
      sigmaComparisonPiece T b j hj P e c :=
  Cofan.IsColimit.fac (nonempty_isColimit_pullbackCofan hX P.V.hom).some _ c

include hX in
theorem pullbackCofan_hom_ext {Y Z : Scheme.{u}} (f : Y ⟶ X) {u v : Y ⟶ Z}
    (h : ∀ c, pullback.fst f (ιX c) ≫ u = pullback.fst f (ιX c) ≫ v) : u = v :=
  Cofan.IsColimit.hom_ext (nonempty_isColimit_pullbackCofan hX f).some _ _ h

theorem sigmaComparisonLeft_snd :
    sigmaComparisonLeft hX T b j hj P e ≫ pullback.snd (sigmaTorsorHom T) j = P.V.hom := by
  apply pullbackCofan_hom_ext hX P.V.hom
  intro c
  rw [fst_sigmaComparisonLeft_assoc, sigmaComparisonPiece_snd, pullback.condition]

theorem sigmaComparisonLeft_comm (g : G) :
    (P.ρ g).asHom.left ≫ sigmaComparisonLeft hX T b j hj P e =
      sigmaComparisonLeft hX T b j hj P e ≫
        (((etaleTorsorPullbackFunctor j G).obj (sigmaTorsor T)).ρ g).asHom.left := by
  apply pullbackCofan_hom_ext hX P.V.hom
  intro c
  have hP := etaleTorsorPullbackFunctor_ρ_fst (ιX c) P g
  have he : (((etaleTorsorPullbackFunctor (ιX c) G).obj P).ρ g).asHom.left ≫
      (e c).inv.hom.left =
      (e c).inv.hom.left ≫ (((etaleTorsorPullbackFunctor (b c) G).obj (T c)).ρ g).asHom.left :=
    congrArg (fun q => q.left) ((e c).inv.comm g)
  have he' {Z : Scheme.{u}} (h : pullback (T c).V.hom (b c) ⟶ Z) :
      (((etaleTorsorPullbackFunctor (ιX c) G).obj P).ρ g).asHom.left ≫
        (e c).inv.hom.left ≫ h =
      (e c).inv.hom.left ≫
        (((etaleTorsorPullbackFunctor (b c) G).obj (T c)).ρ g).asHom.left ≫ h := by
    rw [← Category.assoc, he, Category.assoc]
  have hT1 : (((etaleTorsorPullbackFunctor j G).obj (sigmaTorsor T)).ρ g).asHom.left ≫
      pullback.fst (sigmaTorsorHom T) j = pullback.fst (sigmaTorsorHom T) j ≫ sigmaTorsorDeck T g :=
    etaleTorsorPullbackFunctor_ρ_fst j (sigmaTorsor T) g
  have hT2 : (((etaleTorsorPullbackFunctor j G).obj (sigmaTorsor T)).ρ g).asHom.left ≫
      pullback.snd (sigmaTorsorHom T) j = pullback.snd (sigmaTorsorHom T) j :=
    etaleTorsorPullbackFunctor_ρ_snd j (sigmaTorsor T) g
  rw [← Category.assoc, ← hP, Category.assoc, fst_sigmaComparisonLeft,
    fst_sigmaComparisonLeft_assoc]
  apply pullback.hom_ext
  · simp only [Category.assoc, hT1, sigmaComparisonPiece_fst, sigmaComparisonPiece_fst_assoc,
      ι_sigmaTorsorDeck, he', etaleTorsorPullbackFunctor_ρ_fst_assoc]
  · simp only [Category.assoc, hT2, sigmaComparisonPiece_snd,
      etaleTorsorPullbackFunctor_ρ_snd_assoc]

/-- **Gluing torsor comparisons over a coproduct decomposition.** The morphism of étale schemes
with `G`-action from `P` to the pullback along `j` of the summed torsor, equal on the piece `c`
to the inverse of the given identification `e c`. -/
def sigmaComparison : P ⟶ (etaleTorsorPullbackFunctor j G).obj (sigmaTorsor T) where
  hom := MorphismProperty.Over.homMk (sigmaComparisonLeft hX T b j hj P e)
    (sigmaComparisonLeft_snd hX T b j hj P e)
  comm g := by
    apply MorphismProperty.Over.Hom.ext
    exact sigmaComparisonLeft_comm hX T b j hj P e g

end Comparison

end Langlands.AlgebraicGeometry.FiniteEtale
