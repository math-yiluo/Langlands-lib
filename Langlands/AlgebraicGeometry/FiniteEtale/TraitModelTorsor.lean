import Langlands.AlgebraicGeometry.TraitModelGeometry
import Langlands.AlgebraicGeometry.FiniteEtale.TorsorExtension
import Langlands.AlgebraicGeometry.Morphisms.FiniteCoproduct

/-! # Torsors over smooth models over a discrete valuation ring

Let `O` be a discrete valuation ring with fraction field `K` and `f : 𝒳 ⟶ Spec O` a smooth
morphism whose generic fibre is a connected scheme `X` (a pullback square with `j : X ⟶ 𝒳`).
Then `𝒳` is locally Noetherian and irreducible with integrally closed domain stalks, and `j` is
an open immersion; hence a finite geometric torsor on `X` on whose geometric fibre the kernel of
`π₁(X) → π₁(𝒳)` acts trivially extends to `𝒳`. Models of the pieces of a finite coproduct
decomposition glue to a model of the whole scheme. See `TraitModelTorsor.md`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Shimura.Coefficients

noncomputable section

namespace Langlands.AlgebraicGeometry.FiniteEtale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Trait

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]
  {X 𝒳 : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of K)}
  (f : 𝒳 ⟶ Spec (CommRingCat.of O)) [Smooth f] {j : X ⟶ 𝒳}

omit [IsFractionRing O K] [Smooth f] in
/-- The generic fibre of a model over a discrete valuation ring is an open subscheme. -/
theorem isOpenImmersion_of_isPullback_trait
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K))))
    [IsFractionRing O K] : IsOpenImmersion j :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip
    (isOpenImmersion_spec_fractionRing_of_dvr O K)

omit [Field K] [Algebra O K] [IsFractionRing O K] in
include f in
/-- A smooth scheme over a discrete valuation ring is locally Noetherian. -/
theorem isLocallyNoetherian_of_smooth_trait : IsLocallyNoetherian 𝒳 :=
  LocallyOfFiniteType.isLocallyNoetherian f

omit [Field K] [Algebra O K] [IsFractionRing O K] in
include f in
/-- A smooth scheme over a discrete valuation ring has integrally closed domain stalks. -/
theorem hasNormalStalks_of_smooth_trait : HasNormalStalks 𝒳 :=
  smoothNormalDomainStalks (CommRingCat.of O) f inferInstance

/-- A smooth model over a discrete valuation ring with connected generic fibre is
irreducible. -/
theorem irreducibleSpace_of_smooth_trait [ConnectedSpace X]
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K)))) :
    IrreducibleSpace 𝒳 := by
  have := isLocallyNoetherian_of_smooth_trait f
  exact TraitModel.irreducibleSpace_of_isPullback
    (fun x => (hasNormalStalks_of_smooth_trait f x).1) h

/-- **Extension of torsors to a smooth model over a discrete valuation ring.** Let
`f : 𝒳 ⟶ Spec O` be smooth over a discrete valuation ring `O` with fraction field `K`, with
connected generic fibre `j : X ⟶ 𝒳`, and let `t` be a geometric point of `X`. A finite geometric
`G`-torsor on `X` on whose geometric fibre at `t` the kernel of `π₁(X, t) → π₁(𝒳, t ≫ j)` acts
trivially is the pullback along `j` of a finite geometric `G`-torsor on `𝒳`. -/
theorem exists_torsor_extension_of_smooth_trait [ConnectedSpace X]
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K))))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ X)
    (ht : ∀ Y : Cover X, Finite (Fiber t Y)) (hs : ∀ Y : Cover 𝒳, Finite (Fiber (t ≫ j) Y))
    {G : Type u} [Group G] (P : Action X.Etale G) (hP : IsFiniteGeometricTorsor X P)
    (hker : ∀ τ : FundamentalGroup t ht, fundamentalGroupMap j t (t ≫ j) rfl ht hs τ = 1 →
      ∀ y : Fiber t (torsorCover P hP), τ • y = y) :
    ∃ T : Action 𝒳.Etale G, IsFiniteGeometricTorsor 𝒳 T ∧
      Nonempty ((etaleTorsorPullbackFunctor j G).obj T ≅ P) := by
  have := isLocallyNoetherian_of_smooth_trait f
  have := irreducibleSpace_of_smooth_trait f h
  have := isOpenImmersion_of_isPullback_trait f h
  exact exists_isFiniteGeometricTorsor_extension (hasNormalStalks_of_smooth_trait f) j t ht hs
    P hP hker

end Trait

section Coproduct

variable {ι : Type u} {X B S : Scheme.{u}} {Xc : ι → Scheme.{u}} {ιX : ∀ c, Xc c ⟶ X}
  (hX : IsColimit (Cofan.mk X ιX)) {𝒳 : ι → Scheme.{u}} (j : ∀ c, Xc c ⟶ 𝒳 c)

/-- The morphism from a coproduct decomposition of `X` into the coproduct of models of the
pieces. -/
def coproductModelMap : X ⟶ ∐ 𝒳 :=
  Cofan.IsColimit.desc hX fun c => j c ≫ Sigma.ι 𝒳 c

@[reassoc (attr := simp)]
theorem ι_coproductModelMap (c : ι) :
    ιX c ≫ coproductModelMap hX j = j c ≫ Sigma.ι 𝒳 c :=
  Cofan.IsColimit.fac hX _ c

/-- **Gluing models over a finite coproduct decomposition.** If each piece `X_c` of a finite
coproduct decomposition of `X` over `B` is the pullback of `f_c : 𝒳_c ⟶ S` along `η : B ⟶ S`,
then `X` is the pullback of the induced morphism `∐ 𝒳_c ⟶ S` along `η`. -/
theorem isPullback_coproductModelMap [Finite ι] (p : X ⟶ B) (η : B ⟶ S)
    (f : ∀ c, 𝒳 c ⟶ S) (h : ∀ c, IsPullback (j c) (ιX c ≫ p) (f c) η) :
    IsPullback (coproductModelMap hX j) p (Sigma.desc f) η := by
  have hau := FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct 𝒳)
  have key := hau.isPullback_of_isColimit_right f (Sigma.desc f) η j (fun c => ιX c ≫ p) h hX
    (fun c => Sigma.ι_comp_desc f c)
  have hp : Cofan.IsColimit.desc hX (fun c => ιX c ≫ p) = p :=
    Cofan.IsColimit.hom_ext hX _ _ fun c => Cofan.IsColimit.fac hX _ c
  rw [hp] at key
  exact key

end Coproduct

end Langlands.AlgebraicGeometry.FiniteEtale
