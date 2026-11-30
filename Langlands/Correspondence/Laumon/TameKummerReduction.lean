import Langlands.Correspondence.Laumon.TameCoverSurjectivity
import Langlands.Correspondence.Laumon.SplitCovers
import Langlands.Correspondence.Laumon.KummerQuotients
import Langlands.Correspondence.Laumon.TameCoverFibres

/-!
# Reduction of geometric tame Kummer cofinality to split covers

Let `κ` be an algebraically closed field. `GeometricTameKummerCofinalityStatement` asks that the
Kummer covers `u ^ n = x` of `𝔾_m` be connected and tame at both ends, and that every connected
finite étale cover `E` of `𝔾_m` tame at both ends be a Kummer cover. This module derives it
from two statements about covers split at the ends (`IsSplitCoverAt`):

* `hpow`: a cover tame at both ends becomes split at both ends after pullback along a power map
  `y ↦ y ^ N` of `𝔾_m` with `N` prime to the characteristic (`gmPowPullback`);
* `htriv`: a connected cover split at both ends is trivial.

Given `E`, a connected component `P` of the pullback of `E` along `y ↦ y ^ N` is still split at
both ends (`isSplitCoverAt_of_mono`), hence trivial. Its inverse is a section of the pullback, that
is, a morphism `𝔾_m → E` over `y ↦ y ^ N`, which is a morphism from the Kummer cover `u ^ N = x`
to `E` (`gmKummerCoverHomOfLift`). As `E` is connected, it is a Kummer cover
(`exists_dvd_iso_gmKummerCover_of_hom`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The pullback of a finite étale cover `E` of `𝔾_m` along the power map `y ↦ y ^ N`. -/
abbrev gmPowPullback (N : ℕ) (E : (gmOpen k : Scheme.{u}).FiniteEtale) :
    (gmOpen k : Scheme.{u}).FiniteEtale :=
  (Scheme.FiniteEtale.pullback (gmPowMap k N)).obj E

variable {k}

/-- Global functions extend along a monomorphism of finite étale covers of `𝔾_m`: a monomorphism
is an open and closed immersion, and the covers are affine. -/
theorem surjective_appTop_of_mono {P Q : (gmOpen k : Scheme.{u}).FiniteEtale} (i : P ⟶ Q)
    [Mono i] : Function.Surjective i.hom.left.appTop := by
  have : IsOpenImmersion i.hom.left := IsOpenImmersion.of_flat_of_mono _
  have : IsClosedImmersion i.hom.left :=
    .of_isPreimmersion _ i.hom.left.isClosedMap.isClosed_range
  have : IsFinite Q.obj.hom := Q.property
  have : IsAffine Q.obj.left := isAffine_of_isAffineHom (Y := (gmOpen k : Scheme.{u})) Q.obj.hom
  exact (IsClosedImmersion.isAffine_surjective_of_isAffine i.hom.left).2

/-- Being split at an end passes to subobjects. -/
theorem isSplitCoverAt_of_mono {e : FourierEnd} {P Q : (gmOpen k : Scheme.{u}).FiniteEtale}
    (i : P ⟶ Q) [Mono i] (hQ : IsSplitCoverAt k e Q) : IsSplitCoverAt k e P := by
  intro x b
  obtain ⟨b', rfl⟩ := surjective_appTop_of_mono i b
  obtain ⟨c, hc⟩ := hQ ((Scheme.FiniteEtale.fiber (gmEndPoint k e)).map i x) b'
  refine ⟨c, hc.trans ?_⟩
  exact congrArg (fun φ ↦ φ.hom b') (pointRingHom_comp x.left i.hom.left)

section SplitPullback

variable {Y : Scheme.{u}}

/-- Precomposition with `Spec φ` composes the ring map with `φ`. -/
theorem pointRingHom_specMap_comp' {K Ω : Type u} [Field K] [Field Ω]
    (φ : CommRingCat.of K ⟶ CommRingCat.of Ω) (s : Spec (.of K) ⟶ Y) :
    Scheme.pointRingHom (Spec.map φ ≫ s) = Scheme.pointRingHom s ≫ φ := by
  apply Spec.map_injective
  rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc]

/-- Two points of an affine scheme with the same ring map are equal. -/
theorem affinePoint_ext [IsAffine Y] {Ω : Type u} [Field Ω] {s s' : Spec (.of Ω) ⟶ Y}
    (h : Scheme.pointRingHom s = Scheme.pointRingHom s') : s = s' := by
  have h' := congrArg Spec.map h
  rw [Spec.map_preimage, Spec.map_preimage] at h'
  exact (cancel_mono Y.toSpecΓ).1 h'

/-- The point of an affine scheme `X` with ring map `ψ : Γ(X) → K`. -/
theorem pointRingHom_specMap_isoSpec_inv {X : Scheme.{u}} [IsAffine X] {K : Type u} [Field K]
    (ψ : Γ(X, ⊤) ⟶ CommRingCat.of K) :
    Scheme.pointRingHom (Spec.map ψ ≫ X.isoSpec.inv) = ψ := by
  change Spec.preimage ((Spec.map ψ ≫ X.isoSpec.inv) ≫ X.toSpecΓ) = ψ
  rw [Category.assoc, Scheme.isoSpec_inv_toSpecΓ, Category.comp_id, Spec.preimage_map]

/-- **Splitting of a Kummer pullback.** If the values of `Γ(E)` at every point of the fibre of
`E` at `gmEndPoint k e ≫ gmPowMap k N` lie in the end field, then the pullback of `E` along
`y ↦ y ^ N` is split at `e`. A point `x` of the fibre of the pullback is a pair of a point `y` of
`E` over `gmEndPoint k e ≫ gmPowMap k N` and of the end point. The point `y` is defined over the
end field by hypothesis, and so is the end point. So `x` is defined over the end field. -/
theorem isSplitCoverAt_gmPowPullback {e : FourierEnd} {N : ℕ}
    {E : (gmOpen k : Scheme.{u}).FiniteEtale}
    (h : ∀ y : (Scheme.FiniteEtale.fiber (gmEndPoint k e ≫ gmPowMap k N)).obj E,
      ∀ b : Γ(E.obj.left, ⊤), (Scheme.pointRingHom y.left).hom b ∈
        (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k))).range) :
    IsSplitCoverAt k e (gmPowPullback k N E) := by
  intro x b
  let ι := algebraMap (endField k) (AlgebraicClosure (endGenericClosure k))
  let y := (Scheme.FiniteEtale.pullbackFiberIso (gmPowMap k N) (gmEndPoint k e)).hom.app E x
  have hy : y.left = x.left ≫ pullback.fst E.obj.hom (gmPowMap k N) := rfl
  let φ := (Scheme.pointRingHom y.left).hom
  let e₀ : endField k ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b hab ↦ ι.injective (congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
  let ψ₀ : Γ(E.obj.left, ⊤) →+* endField k := e₀.symm.toRingHom.comp (φ.codRestrict ι.range (h y))
  have hψ₀ : CommRingCat.ofHom ψ₀ ≫ CommRingCat.ofHom ι = Scheme.pointRingHom y.left := by
    ext c
    change ι (e₀.symm (φ.codRestrict ι.range (h y) c)) = φ c
    exact congrArg Subtype.val (e₀.apply_symm_apply (φ.codRestrict ι.range (h y) c))
  -- the point `y` is defined over the end field
  let y₀ : Spec (.of (endField k)) ⟶ E.obj.left :=
    Spec.map (CommRingCat.ofHom ψ₀) ≫ E.obj.left.isoSpec.inv
  have hy₀ : Spec.map (CommRingCat.ofHom ι) ≫ y₀ = y.left := by
    apply affinePoint_ext
    rw [pointRingHom_specMap_comp', pointRingHom_specMap_isoSpec_inv, hψ₀]
    rfl
  have hgm : Spec.map (CommRingCat.ofHom ι) ≫ puncturedEndToGm k e = gmEndPoint k e := by
    change _ = (Spec.map (CommRingCat.ofHom ι) ≫ 𝟙 _) ≫ _
    rw [Category.comp_id]
  have hcancel : ∀ {f g : Γ(gmOpen k, ⊤) ⟶ CommRingCat.of (endField k)},
      f ≫ CommRingCat.ofHom ι = g ≫ CommRingCat.ofHom ι → f = g := fun H ↦
    CommRingCat.hom_ext (RingHom.ext fun a ↦ ι.injective (congrArg (fun F ↦ F.hom a) H))
  have h₁ : Spec.map (CommRingCat.ofHom ι) ≫ y₀ ≫ E.obj.hom = gmEndPoint k e ≫ gmPowMap k N :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E.obj.hom) hy₀).trans
      (Scheme.FiniteEtale.fiber_left_comp _ y))
  have h₂ : Spec.map (CommRingCat.ofHom ι) ≫ puncturedEndToGm k e ≫ gmPowMap k N =
      gmEndPoint k e ≫ gmPowMap k N :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ gmPowMap k N) hgm)
  have hsq : y₀ ≫ E.obj.hom = puncturedEndToGm k e ≫ gmPowMap k N :=
    affinePoint_ext (Y := (gmOpen k : Scheme.{u})) (hcancel
      (((pointRingHom_specMap_comp' _ _).symm.trans (congrArg Scheme.pointRingHom h₁)).trans
        ((pointRingHom_specMap_comp' _ _).symm.trans (congrArg Scheme.pointRingHom h₂)).symm))
  -- hence `x` is defined over the end field
  let x₀ : Spec (.of (endField k)) ⟶ pullback E.obj.hom (gmPowMap k N) :=
    pullback.lift y₀ (puncturedEndToGm k e) hsq
  have hx₀ : Spec.map (CommRingCat.ofHom ι) ≫ x₀ = x.left := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans hy₀)
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (hgm.trans (Scheme.FiniteEtale.fiber_left_comp _ x).symm))
  exact ⟨(Scheme.pointRingHom x₀).hom b, congrArg (fun F ↦ F.hom b)
    ((pointRingHom_specMap_comp' _ _).symm.trans (congrArg Scheme.pointRingHom hx₀))⟩

end SplitPullback

variable (k)

/-- A morphism `σ : 𝔾_m → E` over the power map `y ↦ y ^ N` is a morphism of finite étale covers
from the Kummer cover `u ^ N = x` to `E`, through `gmKummerIso`. -/
def gmKummerCoverHomOfLift {N : ℕ} [NeZero N] (hN : ¬ ringChar k ∣ N)
    {E : (gmOpen k : Scheme.{u}).FiniteEtale} (σ : (gmOpen k : Scheme.{u}) ⟶ E.obj.left)
    (hσ : σ ≫ E.obj.hom = gmPowMap k N) : gmKummerCover k N hN ⟶ E :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk ((gmKummerIso k N).inv ≫ σ)
    ((Category.assoc _ _ _).trans ((congrArg ((gmKummerIso k N).inv ≫ ·) hσ).trans
      (kummerToGm_gmPowMap k N))))

variable {k}

/-- A connected finite étale cover of `𝔾_m` whose pullback along `y ↦ y ^ N` has a connected
component isomorphic to `𝔾_m` receives a morphism from the Kummer cover `u ^ N = x`. -/
theorem nonempty_hom_gmKummerCover_of_isIso {N : ℕ} [NeZero N] (hN : ¬ ringChar k ∣ N)
    {E : (gmOpen k : Scheme.{u}).FiniteEtale} {P : (gmOpen k : Scheme.{u}).FiniteEtale}
    (i : P ⟶ gmPowPullback k N E) [IsIso P.obj.hom] :
    Nonempty (gmKummerCover k N hN ⟶ E) := by
  refine ⟨gmKummerCoverHomOfLift k hN
    (inv P.obj.hom ≫ i.hom.left ≫ pullback.fst E.obj.hom (gmPowMap k N)) ?_⟩
  have hi : i.hom.left ≫ pullback.snd E.obj.hom (gmPowMap k N) = P.obj.hom :=
    Scheme.FiniteEtale.hom_left_comp i
  calc inv P.obj.hom ≫ (i.hom.left ≫ pullback.fst E.obj.hom (gmPowMap k N)) ≫ E.obj.hom
      = inv P.obj.hom ≫ i.hom.left ≫ pullback.fst E.obj.hom (gmPowMap k N) ≫ E.obj.hom :=
        congrArg (inv P.obj.hom ≫ ·) (Category.assoc _ _ _)
    _ = inv P.obj.hom ≫ i.hom.left ≫ pullback.snd E.obj.hom (gmPowMap k N) ≫ gmPowMap k N :=
        congrArg (fun g ↦ inv P.obj.hom ≫ i.hom.left ≫ g) pullback.condition
    _ = inv P.obj.hom ≫ (i.hom.left ≫ pullback.snd E.obj.hom (gmPowMap k N)) ≫ gmPowMap k N :=
        congrArg (inv P.obj.hom ≫ ·) (Category.assoc _ _ _).symm
    _ = inv P.obj.hom ≫ P.obj.hom ≫ gmPowMap k N :=
        congrArg (fun g ↦ inv P.obj.hom ≫ g ≫ gmPowMap k N) hi
    _ = gmPowMap k N := IsIso.inv_hom_id_assoc _ _

/-- **Reduction of geometric tame Kummer cofinality to split covers.** Suppose that every
finite étale cover of `𝔾_m` tame at `0` and `∞` becomes split at `0` and `∞` after pullback along
a power map `y ↦ y ^ N` with `N` prime to the characteristic (`hpow`), and that every connected
cover split at `0` and `∞` is trivial (`htriv`). Then `GeometricTameKummerCofinalityStatement`
holds. -/
theorem geometricTameKummerCofinality_of_split
    (hpow : ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] (E : (gmOpen κ : Scheme.{u}).FiniteEtale),
      IsTameCoverAt κ .zero E → IsTameCoverAt κ .infinity E →
      ∃ (N : ℕ) (_ : NeZero N) (_ : ¬ ringChar κ ∣ N),
        IsSplitCoverAt κ .zero (gmPowPullback κ N E) ∧
          IsSplitCoverAt κ .infinity (gmPowPullback κ N E))
    (htriv : ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] (P : (gmOpen κ : Scheme.{u}).FiniteEtale),
      PreGaloisCategory.IsConnected P → IsSplitCoverAt κ .zero P →
        IsSplitCoverAt κ .infinity P → IsIso P.obj.hom) :
    GeometricTameKummerCofinalityStatement.{u} := by
  intro κ _ _
  refine ⟨fun n _ hn ↦ ⟨isConnected_gmKummerCover κ n hn,
    isTameCoverAt_gmKummerCover κ .zero n hn, isTameCoverAt_gmKummerCover κ .infinity n hn⟩, ?_⟩
  intro E hE h0 hinf
  obtain ⟨N, hN0, hN, hs0, hsinf⟩ := hpow κ E h0 hinf
  -- a point of the pullback, over the point `x = 1`
  have : Nonempty ((Scheme.FiniteEtale.fiber (gmOnePoint κ ≫ gmPowMap κ N)).obj E) :=
    nonempty_fiber_of_isConnected _ E
  obtain ⟨y⟩ := this
  let y' : (Scheme.FiniteEtale.fiber (gmOnePoint κ)).obj (gmPowPullback κ N E) :=
    (Scheme.FiniteEtale.pullbackFiberIso (gmPowMap κ N) (gmOnePoint κ)).inv.app E y
  obtain ⟨P, i, -, -, hP, hi⟩ :=
    fiber_in_connected_component (Scheme.FiniteEtale.fiber (gmOnePoint κ)) _ y'
  have : IsIso P.obj.hom :=
    htriv κ P hP (isSplitCoverAt_of_mono i hs0) (isSplitCoverAt_of_mono i hsinf)
  obtain ⟨f⟩ := nonempty_hom_gmKummerCover_of_isIso hN i
  obtain ⟨d, hd0, hd, -, he⟩ := exists_dvd_iso_gmKummerCover_of_hom κ N hN E hE f
  exact ⟨d, hd0, hd, he⟩

end Langlands.Henniart.Laumon
