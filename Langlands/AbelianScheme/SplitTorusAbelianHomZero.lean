import Langlands.AbelianScheme.Basic
import Langlands.GroupScheme.Torus.Lattice
import Langlands.GroupScheme.Torus.RationalDensity
import Langlands.GroupScheme.Torus.Integral
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Homomorphisms from split tori to abelian varieties are trivial

Over an infinite field `k`, every homomorphism from a split torus `𝔾_m^I` to an abelian variety
is zero (`splitTorusAbelianHomZero`). This is the group-theoretic form of the fact that every
rational map from `ℙ¹` to an abelian variety is constant (Milne, *Abelian Varieties*, 1986,
Corollary 3.8). The proof here uses only the properness of the target: the valuative criterion
over `k⟦X⟧` shows that a homomorphism `𝔾_m ⟶ B` kills every rational point
(`SplitTorusAbelianHomZero.gm_comp_eq_one`), rational points of `𝔾_m` are dense, and a split
torus is the sum of its coordinate cocharacters composed with its coordinate characters. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PowerSeries
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

/-- Over an infinite field `k`, every homomorphism from a split torus to an abelian variety is
zero. -/
def SplitTorusAbelianHomZeroStatement : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (I : Type u) [Finite I]
    (B : AbelianScheme (Spec (CommRingCat.of k)))
    (f : GroupScheme.splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I ⟶
      B.toCommGroupScheme),
    f = 0

namespace SplitTorusAbelianHomZero

open GroupScheme

/-- The affine point model of `𝔾_m` is natural for every `S`-morphism `Spec A' ⟶ Spec A`
induced by a ring homomorphism. -/
theorem gm_affinePointsEquiv_homMk {S : Scheme.{u}} {A A' : CommRingCat.{u}} (φ : A ⟶ A')
    (f : Spec A ⟶ S) (f' : Spec A' ⟶ S) (h : Spec.map φ ≫ f = f')
    (x : Over.mk f ⟶ (Gm S).X) :
    Gm.affinePointsEquiv f' ((Over.homMk (Spec.map φ) h : Over.mk f' ⟶ Over.mk f) ≫ x) =
      Units.map φ.hom.toMonoidHom (Gm.affinePointsEquiv f x) := by
  subst h
  exact Gm.affinePointsEquiv_naturality φ f x

variable {k : Type u} [Field k]

/-- Two points of a separated scheme with values in a valuation ring agree once they agree on
the spectrum of its fraction field. -/
theorem point_ext_of_fractionRing {S : Scheme.{u}} (B : AbelianScheme S)
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (fR : Spec (CommRingCat.of R) ⟶ S) (a b : Over.mk fR ⟶ B.X)
    (h : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ a.left =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ b.left) :
    a = b := by
  have hu : ValuativeCriterion.Uniqueness B.X.hom := IsSeparated.valuativeCriterion _
  let sq : ValuativeCommSq B.X.hom :=
    { R := R, K := K
      i₁ := Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ a.left
      i₂ := fR
      commSq := ⟨by rw [Category.assoc, Over.w a]; rfl⟩ }
  have := hu sq
  have e := Subsingleton.elim (α := sq.commSq.LiftStruct) ⟨a.left, rfl, Over.w a⟩
    ⟨b.left, h.symm, Over.w b⟩
  exact Over.OverMorphism.ext (congrArg CommSq.LiftStruct.l e)

/-- **Rigidity along `𝔾_m`.** A homomorphism from `𝔾_m` to an abelian variety over a field
kills every rational point. The point `X` of `𝔾_m` over `Frac k⟦X⟧` maps to a point of the
abelian variety that extends to `k⟦X⟧` by properness. Rescaling `X ↦ c X` and the uniqueness
of the extension show that the extension translated by the image of `c` is its rescaling;
reducing modulo `X` gives that the image of `c` is the unit. -/
theorem gm_comp_eq_one (B : AbelianScheme (Spec (CommRingCat.of k)))
    (g : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ B.toGrp)
    (c : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ (Gm (Spec (CommRingCat.of k))).X) :
    c ≫ g.hom.hom = 1 := by
  classical
  let S := Spec (CommRingCat.of k)
  let R := k⟦X⟧
  let K := FractionRing R
  let aR : CommRingCat.of k ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap k R)
  let j : CommRingCat.of R ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap R K)
  let fR : Spec (CommRingCat.of R) ⟶ S := Spec.map aR
  let fK : Spec (CommRingCat.of K) ⟶ S := Spec.map j ≫ fR
  let UR : Over S := Over.mk fR
  let UK : Over S := Over.mk fK
  let U1 : Over S := Over.mk (𝟙 S)
  let jO : UK ⟶ UR := Over.homMk (Spec.map j) rfl
  let tR : UR ⟶ U1 := Over.homMk fR (Category.comp_id _)
  let tK : UK ⟶ U1 := Over.homMk (Spec.map (aR ≫ j)) (by
    change Spec.map (aR ≫ j) ≫ 𝟙 S = Spec.map j ≫ Spec.map aR
    rw [Category.comp_id, Spec.map_comp])
  let c₀ : kˣ := Gm.affinePointsEquiv (𝟙 S) c
  let σe : R ≃+* R := RingEquiv.ofRingHom (rescale (c₀ : k)) (rescale ((c₀⁻¹ : kˣ) : k))
    (by rw [← rescale_mul, Units.inv_mul, rescale_one])
    (by rw [← rescale_mul, Units.mul_inv, rescale_one])
  let σ : CommRingCat.of R ⟶ CommRingCat.of R := CommRingCat.ofHom σe.toRingHom
  let σK' : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv σe
  let σK : CommRingCat.of K ⟶ CommRingCat.of K := CommRingCat.ofHom σK'.toRingHom
  have hσj : σ ≫ j = j ≫ σK := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap σe a).symm
  have haσ : aR ≫ σ = aR := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change rescale (c₀ : k) (C a) = C a
    ext n
    rw [coeff_rescale, coeff_C]
    split_ifs with h
    · rw [h, pow_zero, one_mul]
    · rw [mul_zero]
  have hσfR : Spec.map σ ≫ fR = fR := by
    change Spec.map σ ≫ Spec.map aR = Spec.map aR
    rw [← Spec.map_comp, haσ]
  let σO : UR ⟶ UR := Over.homMk (Spec.map σ) hσfR
  let σKO : UK ⟶ UK := Over.homMk (Spec.map σK) (by
    change Spec.map σK ≫ Spec.map j ≫ fR = Spec.map j ≫ fR
    rw [← Category.assoc, ← Spec.map_comp, ← hσj, Spec.map_comp, Category.assoc, hσfR])
  have hjσ : jO ≫ σO = σKO ≫ jO := by
    apply Over.OverMorphism.ext
    change Spec.map j ≫ Spec.map σ = Spec.map σK ≫ Spec.map j
    rw [← Spec.map_comp, ← Spec.map_comp, hσj]
  let cc : CommRingCat.of R ⟶ CommRingCat.of k := CommRingCat.ofHom (constantCoeff (R := k))
  have hacc : aR ≫ cc = 𝟙 _ := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change constantCoeff (C a) = a
    exact constantCoeff_C a
  have hσcc : σ ≫ cc = cc := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change constantCoeff (rescale (c₀ : k) a) = constantCoeff a
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_rescale, pow_zero, one_mul]
  let rO : U1 ⟶ UR := Over.homMk (Spec.map cc) (by
    change Spec.map cc ≫ Spec.map aR = 𝟙 S
    rw [← Spec.map_comp, hacc, Spec.map_id])
  have hrσ : rO ≫ σO = rO := by
    apply Over.OverMorphism.ext
    change Spec.map cc ≫ Spec.map σ = Spec.map cc
    rw [← Spec.map_comp, hσcc]
  have hrt : rO ≫ tR = 𝟙 U1 := by
    apply Over.OverMorphism.ext
    change Spec.map cc ≫ Spec.map aR = 𝟙 S
    rw [← Spec.map_comp, hacc, Spec.map_id]
  have hjt : jO ≫ tR = tK := by
    apply Over.OverMorphism.ext
    change Spec.map j ≫ Spec.map aR = Spec.map (aR ≫ j)
    rw [Spec.map_comp]
  -- the generic point `X` of `𝔾_m` over `Frac k⟦X⟧`
  have hX : algebraMap R K X ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R K)]
    exact X_ne_zero
  let xK : UK ⟶ (Gm S).X := (Gm.affinePointsEquiv fK).symm (Units.mk0 (algebraMap R K X) hX)
  have hx : σKO ≫ xK = (tK ≫ c) * xK := by
    apply (Gm.affinePointsEquiv fK).injective
    rw [map_mul, gm_affinePointsEquiv_homMk σK fK fK _ xK,
      gm_affinePointsEquiv_homMk (aR ≫ j) (𝟙 S) fK _ c, MulEquiv.apply_symm_apply]
    apply Units.ext
    change σK' (algebraMap R K X) = algebraMap R K (algebraMap k R (c₀ : k)) * algebraMap R K X
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, ← map_mul]
    congr 1
    change rescale (c₀ : k) X = _
    rw [rescale_X]
    rfl
  -- its image extends over `k⟦X⟧` by the valuative criterion of properness
  let P : UK ⟶ B.X := xK ≫ g.hom.hom
  have hex : ValuativeCriterion.Existence B.X.hom := by
    have h : UniversallyClosed B.X.hom := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let sq : ValuativeCommSq B.X.hom :=
    { R := R, K := K, i₁ := P.left, i₂ := fR, commSq := ⟨Over.w P⟩ }
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (hex sq).exists_lift
  let Pt : UR ⟶ B.X := Over.homMk l hl₂
  have hPt : jO ≫ Pt = P := Over.OverMorphism.ext hl₁
  -- the rescaled extension is the extension translated by the image of `c`
  have key : σO ≫ Pt = (tR ≫ c ≫ g.hom.hom) * Pt := by
    apply point_ext_of_fractionRing B (K := K) fR
    have h : jO ≫ σO ≫ Pt = jO ≫ ((tR ≫ c ≫ g.hom.hom) * Pt) := by
      rw [← Category.assoc, hjσ, Category.assoc, hPt, MonObj.comp_mul, ← Category.assoc jO tR,
        hjt, hPt, ← Category.assoc, hx, MonObj.mul_comp, Category.assoc]
    exact congrArg CommaMorphism.left h
  -- reduce modulo `X`
  have key2 := congrArg (fun z => rO ≫ z) key
  simp only at key2
  rw [← Category.assoc, hrσ, MonObj.comp_mul, ← Category.assoc rO tR, hrt,
    Category.id_comp] at key2
  exact mul_eq_right.mp key2.symm

open Langlands.AlgebraicGeometry.PointTopology in
/-- Over an infinite field, every homomorphism from `𝔾_m` to an abelian variety is zero: it
kills every rational point by `gm_comp_eq_one`, and rational points of `𝔾_m` are dense. -/
theorem gm_hom_eq_zero [Infinite k] (B : AbelianScheme (Spec (CommRingCat.of k)))
    (g : Gm (Spec (CommRingCat.of k)) ⟶ B.toCommGroupScheme) : g = 0 := by
  let G := Gm (Spec (CommRingCat.of k))
  have hT : IsSplitTorus G.toGrp := isSplitTorus_gm
  have : IsIntegral G.X.left := hT.isIntegral
  have hdense : HasDenseRationalPoints k G.X :=
    TorusDensity.dense_rationalPoints_of_isSplitTorus_baseChange (K := k) _
      (hT.baseChange _)
  have h : (CommGroupScheme.groupHom g).hom.hom =
      (CommGroupScheme.groupHom (0 : G ⟶ B.toCommGroupScheme)).hom.hom :=
    hom_ext_of_denseRationalPoints hdense fun p => by
      rw [gm_comp_eq_one B _ p]
      change 1 = p ≫ (1 : G.toGrp ⟶ B.toGrp).hom.hom
      simp
  exact Additive.toMul.injective (Grp.hom_ext _ _ h)

end SplitTorusAbelianHomZero

open SplitTorusAbelianHomZero GroupScheme in
/-- Over an infinite field, every homomorphism from a split torus to an abelian variety is
zero: decompose the identity of the torus through its coordinate characters and cocharacters
and apply `gm_hom_eq_zero` to each cocharacter followed by the homomorphism. -/
theorem splitTorusAbelianHomZero : SplitTorusAbelianHomZeroStatement.{u} := by
  intro k _ _ I _ B f
  classical
  have : Fintype I := Fintype.ofFinite I
  rw [← Category.id_comp f, ← splitTorus.sum_proj_comp_single, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Category.assoc, gm_hom_eq_zero B (splitTorus.single _ I i ≫ f), Limits.comp_zero]

end Langlands.AbelianScheme
