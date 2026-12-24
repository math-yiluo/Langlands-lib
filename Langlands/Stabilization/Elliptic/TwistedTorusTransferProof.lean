import Langlands.Stabilization.Elliptic.TwistedTorusTransfer
import Langlands.Stabilization.Elliptic.SimplyConnectedClassRationalProof
import Langlands.Stabilization.Elliptic.TwistedTorusTransferAlgebra
import Langlands.Stabilization.Elliptic.TwistedTorusRegularPoint
import Langlands.Stabilization.Elliptic.TwistedTorusDerived
import Langlands.Stabilization.Elliptic.RegularTransferUnique
import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.Rational.SplitTorusFactorization

/-! # Proof of the twisted torus transfer

Kottwitz (1982), Lemma 2.1 and Corollary 2.2, on rational points, for quasi-split groups with
simply connected derived group: the proof of `TwistedTorusTransferStatement`. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open _root_.CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TwistedTorusTransferProof

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F

/-- The image `i_a(f(t))` over the algebraic closure of a rational point `t` of `T`. -/
abbrev torusImage {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (t : rationalPoints T.toGrp) :
    rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) :=
  rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)
    (rationalPoints.map (CommGroupScheme.groupHom f.hom)
      (baseChangeSectionHom (algebraBaseMap F K) T.toGrp t))

/-- The base-point equivalence between points of the base change over the algebraic closure
and points of `G` with values in the algebraic closure. -/
abbrev bcEquiv (G : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) ≃*
      G.affinePoints (CommAlgCat.of F K) :=
  baseChangeBasePointsEquiv (algebraBaseMap F K) G

/-- A Galois automorphism `σ` acts on the image of every rational point of `T` by conjugation
by a point `g` comparing `f` with its Galois conjugate `σ(f)`. -/
theorem affinePointMap_torusImage {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (σ : K ≃ₐ[F] K) (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : a.IsConjugationComparison K a g (f.symm ≪≫ GaloisConj.iso σ f))
    (t : rationalPoints T.toGrp) :
    G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) (bcEquiv G (torusImage a f t)) =
      bcEquiv G g * bcEquiv G (torusImage a f t) * (bcEquiv G g)⁻¹ := by
  have h : descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) G (torusImage a f t) = g * torusImage a f t * g⁻¹ :=
    descentBasePoint_eq_conj (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) a.inclusion f g hg t
  have h1 := baseChangeBasePointsEquiv_descentBasePoint σ (torusImage a f t)
  rw [h, map_mul, map_mul, map_inv] at h1
  exact h1.symm

/-- The base-point equivalence is natural for homomorphisms of group schemes. -/
theorem bcEquiv_comp {G H : GroupScheme (Spec (CommRingCat.of F))} (φ : G ⟶ H)
    (x : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)) :
    bcEquiv H (x ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map φ).hom.hom) =
      G.affinePointsTarget φ (CommAlgCat.of F K) (bcEquiv G x) :=
  baseChangeBasePointsEquiv_comp (algebraBaseMap F K) φ x

/-- If the all-test centralizer of a point `W` over the algebraic closure lies in the base
change of `j`, then every point of `G` over the algebraic closure commuting with `W` lies in
the image of `j`. -/
theorem mem_range_of_commute {G : GroupScheme (Spec (CommRingCat.of F))}
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {j : A.toGrp ⟶ G}
    (W : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hW : ∀ {Z : Over (Spec (CommRingCat.of K))}
      (c : Z ⟶ ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X),
      c * (toUnit Z ≫ W) = (toUnit Z ≫ W) * c →
        ∃ s : Z ⟶ ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj A).X,
          s ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map j).hom.hom = c)
    (x : G.affinePoints (CommAlgCat.of F K)) (hx : x * bcEquiv G W = bcEquiv G W * x) :
    x ∈ (GroupScheme.affinePointsTarget A.toGrp j (CommAlgCat.of F K)).range := by
  have htu : ∀ c : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G),
      toUnit _ ≫ c = c := fun c => by
    rw [toUnit_unique (toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K))))) (𝟙 _), Category.id_comp]
  obtain ⟨s, hs⟩ := hW ((bcEquiv G).symm x) (by
    rw [htu]
    apply (bcEquiv G).injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hx)
  refine ⟨bcEquiv A.toGrp s, ?_⟩
  rw [← bcEquiv_comp, hs, MulEquiv.apply_symm_apply]

/-- Points of a group over the algebraic closure extended from sections over `F` are fixed by
the Galois action. -/
theorem affinePointMap_extendSection [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    (σ : K ≃ₐ[F] K) (x : SectionPoints F H) :
    H.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) (extendSection F H K x) =
      extendSection F H K x := by
  rw [affinePointMap_apply]
  change _ ≫ (toUnit _ ≫ x) = toUnit _ ≫ x
  rw [← Category.assoc]
  exact congrArg (· ≫ x) (toUnit_unique _ _)

/-- A point over the algebraic closure fixed by every Galois automorphism is extended from a
section over `F`. -/
theorem exists_extendSection_of_fixed [NumberField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} (P : H.affinePoints (CommAlgCat.of F K))
    (hP : ∀ σ : K ≃ₐ[F] K, H.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) P = P) :
    ∃ x : SectionPoints F H, extendSection F H K x = P := by
  have : IsGalois F K := ⟨⟩
  have hfix : ∀ σ : K ≃ₐ[F] K, TorusDensity.specGal σ ≫ P.left = P.left := by
    intro σ
    have h2 := congrArg CommaMorphism.left (hP σ)
    rw [affinePointMap_apply] at h2
    exact h2
  obtain ⟨v, hv⟩ :=
    SimplyConnectedClassRationalProof.exists_rationalPoint_of_fixed H.X P.left (Over.w P) hfix
  refine ⟨v, ?_⟩
  apply Over.OverMorphism.ext
  change (toUnit _ ≫ v).left = P.left
  rw [Over.comp_left, ← hv]
  congr 1

open TwistedTorusAlgebra TwistedTorusDerived in
/-- Kottwitz (1982), Lemma 2.1, on points over the algebraic closure: under the hypotheses of
`TwistedTorusTransferStatement`, one point `h` of `G` over the algebraic closure conjugates the
image of every rational point of `T` to a point extended from a section over `F`. -/
theorem exists_conj_extendSection [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hqs : IsQuasiSplit G) (hsc : ∀ a : Choice F G, IsSimplyConnected a.derived)
    (a : Choice F G) (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (hf : ∀ σ : K ≃ₐ[F] K,
      ∃ g, a.IsConjugationComparison K a g (f.symm ≪≫ GaloisConj.iso σ f)) :
    ∃ h : G.affinePoints (CommAlgCat.of F K), ∀ t : rationalPoints T.toGrp,
      ∃ γ₀ : SectionPoints F G,
        extendSection F G K γ₀ = h * bcEquiv G (torusImage a f t) * h⁻¹ := by
  have hG : IsConnectedReductive G := hqs.isConnectedReductive
  have hd : IsDerivedSubgroup a.derivedInclusion := a.isCover.isDerivedSubgroup
  obtain ⟨Z, z, m, hm, hzc, hzcl, hsurj, hker⟩ := exists_centralTorus_decomposition K hG hd
  obtain ⟨C, c, hcmax, hcrange⟩ := exists_derived_maximalTorus hG hd a.isMaximal
  obtain ⟨t₀, ht₀⟩ := exists_rationalPoint_pow_stronglyRegular hG a.isMaximal T hT f m hm
  choose g hg using hf
  -- The Galois action on images of rational points is conjugation by `g σ`.
  have hgal : ∀ (σ : K ≃ₐ[F] K) (t : rationalPoints T.toGrp),
      G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) (bcEquiv G (torusImage a f t)) =
        bcEquiv G (g σ) * bcEquiv G (torusImage a f t) * (bcEquiv G (g σ))⁻¹ :=
    fun σ t => affinePointMap_torusImage a f σ (g σ) (hg σ) t
  -- The central torus and the derived group in `G(K)`.
  have hi : ∀ (σ : K ≃ₐ[F] K) (ζ : Z.affinePoints (CommAlgCat.of F K)),
      G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K))
          (Z.affinePointsTarget z (CommAlgCat.of F K) ζ) =
        Z.affinePointsTarget z (CommAlgCat.of F K)
          (Z.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) ζ) := fun σ ζ =>
    DFunLike.congr_fun (Z.affinePointsTarget_naturality z (CommAlgCat.ofHom (σ : K →ₐ[F] K))) ζ
  have hdn : ∀ (σ : K ≃ₐ[F] K) (e : a.derived.affinePoints (CommAlgCat.of F K)),
      G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K))
          (a.derived.affinePointsTarget a.derivedInclusion (CommAlgCat.of F K) e) =
        a.derived.affinePointsTarget a.derivedInclusion (CommAlgCat.of F K)
          (a.derived.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) e) := fun σ e =>
    DFunLike.congr_fun (a.derived.affinePointsTarget_naturality a.derivedInclusion
      (CommAlgCat.ofHom (σ : K →ₐ[F] K))) e
  have hcent : ∀ (ζ : Z.affinePoints (CommAlgCat.of F K)) (x : G.affinePoints (CommAlgCat.of F K)),
      Z.affinePointsTarget z (CommAlgCat.of F K) ζ * x =
        x * Z.affinePointsTarget z (CommAlgCat.of F K) ζ :=
    fun ζ x => (commute_of_mem_center (hzc _ ζ) x).eq
  have : Mono z.hom.hom.left := hzcl.mono
  have : Mono z.hom.hom := Over.mono_of_mono_left _
  have hcomm : ∀ ζ ζ' : Z.affinePoints (CommAlgCat.of F K), ζ * ζ' = ζ' * ζ := fun ζ ζ' => by
    apply (cancel_mono z.hom.hom).1
    change Z.affinePointsTarget z (CommAlgCat.of F K) (ζ * ζ') =
      Z.affinePointsTarget z (CommAlgCat.of F K) (ζ' * ζ)
    rw [map_mul, map_mul, hcent]
  have : Mono a.derivedInclusion.hom.hom.left := hd.1.mono
  have : Mono a.derivedInclusion.hom.hom := Over.mono_of_mono_left _
  have hdinj : Function.Injective
      (a.derived.affinePointsTarget a.derivedInclusion (CommAlgCat.of F K)) :=
    fun x y h => (cancel_mono a.derivedInclusion.hom.hom).1 h
  -- Decompose the image of `t₀` and apply the algebra of the decomposition.
  obtain ⟨ζ, e, hze⟩ := hsurj (bcEquiv G (torusImage a f t₀))
  have hstable : ∀ σ : K ≃ₐ[F] K,
      Z.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) ζ ^ m = ζ ^ m ∧
        ∃ e', a.derived.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) (e ^ m) =
          e' * e ^ m * e'⁻¹ := fun σ =>
    stable_pow (fun σ : K ≃ₐ[F] K => G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)))
      (fun σ : K ≃ₐ[F] K => Z.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)))
      (fun σ : K ≃ₐ[F] K => a.derived.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)))
      (Z.affinePointsTarget z (CommAlgCat.of F K))
      (a.derived.affinePointsTarget a.derivedInclusion (CommAlgCat.of F K))
      hi hdn hcent hcomm hsurj hdinj m hker ζ e σ (bcEquiv G (g σ))
      (by rw [← hze]; exact hgal σ t₀)
  -- The point `e ^ m` of the derived group over the algebraic closure.
  obtain ⟨yD, hyD⟩ : ∃ yD : rationalPoints
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.derived),
      bcEquiv a.derived yD = e ^ m :=
    ⟨(bcEquiv a.derived).symm (e ^ m), MulEquiv.apply_symm_apply _ _⟩
  obtain ⟨Pz, hPz, hPzc⟩ : ∃ Pz : rationalPoints
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G),
      bcEquiv G Pz = Z.affinePointsTarget z (CommAlgCat.of F K) (ζ ^ m) ∧
      ∀ {Z' : Over (Spec (CommRingCat.of K))}
        (x : Z' ⟶ ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.derived).X),
        Commute (toUnit Z' ≫ Pz)
          (x ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map a.derivedInclusion).hom.hom) := by
    refine ⟨(bcEquiv Z).symm (ζ ^ m) ≫
      ((GroupScheme.baseChange (algebraBaseMap F K)).map z).hom.hom, ?_, ?_⟩
    · rw [bcEquiv_comp, MulEquiv.apply_symm_apply]
    · intro Z' x
      rw [← Category.assoc]
      exact (hzc.baseChange (algebraBaseMap F K)).commute_values _ Z' _ x
  have hWdec : torusImage a f t₀ ^ m = Pz *
      (yD ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map a.derivedInclusion).hom.hom) := by
    apply (bcEquiv G).injective
    rw [map_pow, map_mul, bcEquiv_comp, hPz, hyD, hze]
    exact mul_pow_of_central _ _ hcent ζ e m
  -- The all-test centralizer of `yD` lies in the derived maximal torus.
  have hcentD : ∀ {Z' : Over (Spec (CommRingCat.of K))}
      (x : Z' ⟶ ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.derived).X),
      x * (toUnit Z' ≫ yD) = (toUnit Z' ≫ yD) * x →
        ∃ s : Z' ⟶ ((GroupScheme.baseChange (algebraBaseMap F K)).obj C.toGrp).X,
          s ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map c).hom.hom = x := by
    intro Z' x hx
    obtain ⟨s, hs⟩ := ht₀ (x ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map a.derivedInclusion).hom.hom) (by
      change _ * (toUnit Z' ≫ torusImage a f t₀ ^ m) = (toUnit Z' ≫ torusImage a f t₀ ^ m) * _
      rw [hWdec, MonObj.comp_mul, ← Category.assoc (toUnit Z') yD, ← mul_assoc,
        ← (hPzc x).eq, mul_assoc, mul_assoc, ← MonObj.mul_comp, ← MonObj.mul_comp, hx])
    exact exists_factor_baseChange_of_range_eq_inf (algebraBaseMap F K) hd.1 hcrange x s hs
  -- Steinberg's theorem in the simply connected derived group.
  obtain ⟨γD, h', hh'⟩ := simplyConnectedClassRational (hsc a)
    (isQuasiSplit_derived hqs hd) C.toGrp c hcmax.1 hcmax.2.1 yD hcentD (by
      intro σ
      obtain ⟨-, e', he'⟩ := hstable σ
      have h1 : IsConj (a.derived.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) (e ^ m))
          (e ^ m) := by
        rw [he']
        exact (isConj_iff.mpr ⟨e', rfl⟩).symm
      rw [← hyD] at h1
      exact h1)
  have hH : bcEquiv a.derived h' * e ^ m * (bcEquiv a.derived h')⁻¹ =
      extendSection F a.derived K γD := by
    have h1 := congrArg (bcEquiv a.derived) hh'
    rw [map_mul, map_mul, map_inv, hyD] at h1
    exact h1.trans (baseChangeBasePointsEquiv_baseChangeSectionHom γD)
  -- The conjugate of the regular point by `h` is Galois-fixed.
  set hel := a.derived.affinePointsTarget a.derivedInclusion (CommAlgCat.of F K)
    (bcEquiv a.derived h') with hhel
  have hWconj : hel * bcEquiv G (torusImage a f t₀) ^ m * hel⁻¹ =
      Z.affinePointsTarget z (CommAlgCat.of F K) (ζ ^ m) *
        a.derived.affinePointsTarget a.derivedInclusion (CommAlgCat.of F K)
          (extendSection F a.derived K γD) := by
    rw [hze, mul_pow_of_central _ _ hcent, ← hH, map_mul, map_mul, map_inv, ← hhel,
      ← mul_assoc hel, ← hcent (ζ ^ m) hel]
    simp only [mul_assoc]
  have hfixW : ∀ σ : K ≃ₐ[F] K, G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K))
      (hel * bcEquiv G (torusImage a f t₀) ^ m * hel⁻¹) =
        hel * bcEquiv G (torusImage a f t₀) ^ m * hel⁻¹ := by
    intro σ
    rw [hWconj, map_mul, hi, hdn, affinePointMap_extendSection,
      map_pow (Z.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K))), (hstable σ).1]
  -- Kottwitz's Lemma 2.1: the conjugates of all the images are Galois-fixed.
  have hfixall : ∀ (σ : K ≃ₐ[F] K) (t : rationalPoints T.toGrp),
      G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K))
          (hel * bcEquiv G (torusImage a f t) * hel⁻¹) =
        hel * bcEquiv G (torusImage a f t) * hel⁻¹ := by
    intro σ t
    refine fixed_of_regular
      (fun σ : K ≃ₐ[F] K => G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)))
      (GroupScheme.affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F K)).range ?_
      (bcEquiv G (torusImage a f t₀) ^ m) ?_ σ (bcEquiv G (g σ)) hel ?_ (hfixW σ)
      (bcEquiv G (torusImage a f t)) ?_ (hgal σ t)
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm p q]
    · intro x hx
      exact mem_range_of_commute _ ht₀ x (by rw [map_pow]; exact hx)
    · change G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K))
          (bcEquiv G (torusImage a f t₀) ^ m) = _
      rw [map_pow, hgal σ t₀, conj_pow]
    · exact ⟨bcEquiv a.torus.toGrp (rationalPoints.map (CommGroupScheme.groupHom f.hom)
        (baseChangeSectionHom (algebraBaseMap F K) T.toGrp t)), (bcEquiv_comp a.inclusion _).symm⟩
  exact ⟨hel, fun t => exists_extendSection_of_fixed _ (fun σ => hfixall σ t)⟩

end TwistedTorusTransferProof

open TwistedTorusTransferProof in
/-- Kottwitz (1982), Corollary 2.2, on rational points: the proof of
`TwistedTorusTransferStatement`. -/
theorem twistedTorusTransfer : TwistedTorusTransferStatement := by
  intro F _ _ G hqs hsc a T hT f hf
  obtain ⟨hel, hfix⟩ := exists_conj_extendSection hqs hsc a T hT f hf
  refine ⟨(bcEquiv G).symm hel, fun t => ?_⟩
  obtain ⟨γ₀, hγ₀⟩ := hfix t
  refine ⟨γ₀, (bcEquiv G).injective ?_⟩
  rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  exact hγ₀.symm.trans (baseChangeBasePointsEquiv_baseChangeSectionHom γ₀).symm

end Langlands.Stabilization.Elliptic
