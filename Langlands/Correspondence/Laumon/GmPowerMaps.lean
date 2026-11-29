import Langlands.Correspondence.Laumon.GmUnitMaps
import WeilConjectures.AlgebraicGeometry.AffineSpace.PolynomialMap

/-!
# Power maps and extension of constants on the punctured line

For a field `k` this module constructs the endomorphisms `x ↦ x ^ m`, `m : ℤ`, of
`𝔾_m = gmOpen k` (`gmZPow`), and for a field extension `k'` of `k` the map
`𝔾_m,k' → 𝔾_m,k` of extension of constants (`gmConstantMap`). The power map of exponent `n ≥ 1`
invertible in `k` is finite étale, the power map of exponent `-1` is an involution, and the
extension of constants is finite étale when `k'` is finite and separable over `k`. These are the
maps `[N]` and `𝔾_m,K' → 𝔾_m,K` of Katz (1986), (1.1.1), p. 71, and (1.3.2), p. 75.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

section Restrict

/-- A morphism between open subschemes lying under a morphism `f` of the ambient schemes, the
source being the preimage of the target, is the restriction of `f` up to the identification of
the source with the preimage. -/
theorem eq_isoOfEq_hom_comp_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    (U : X.Opens) (hU : U = f ⁻¹ᵁ V) (g : (U : Scheme.{u}) ⟶ V) (hg : g ≫ V.ι = U.ι ≫ f) :
    g = (X.isoOfEq hU).hom ≫ f ∣_ V := by
  rw [← cancel_mono V.ι, hg, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    Scheme.isoOfEq_hom_ι]

end Restrict

variable (k : Type u) [Field k]

/-- The coordinate of `𝔾_m`, as a unit of its ring of functions. -/
def gmUnit : Γ(gmOpen k, ⊤)ˣ := (gmCoordinate_isUnit k).unit

@[simp]
theorem gmUnit_val : (gmUnit k : Γ(gmOpen k, ⊤)) = gmCoordinate k := rfl

/-- The power map `x ↦ x ^ m` of `𝔾_m`, for an integer `m`. -/
def gmZPow (m : ℤ) : (gmOpen k : Scheme.{u}) ⟶ gmOpen k :=
  gmUnitHom k (gmStructure k) ((gmUnit k ^ m : Γ(gmOpen k, ⊤)ˣ) : Γ(gmOpen k, ⊤))
    (Units.isUnit _)

@[reassoc (attr := simp)]
theorem gmZPow_comp_gmStructure (m : ℤ) : gmZPow k m ≫ gmStructure k = gmStructure k :=
  gmUnitHom_comp_gmStructure _ _ _

@[simp]
theorem gmZPow_appTop_gmCoordinate (m : ℤ) :
    (gmZPow k m).appTop (gmCoordinate k) = ((gmUnit k ^ m : Γ(gmOpen k, ⊤)ˣ) : Γ(gmOpen k, ⊤)) :=
  gmUnitHom_appTop_gmCoordinate _ _ _

/-- The power map pulls the coordinate unit back to its power. -/
theorem units_map_gmZPow_appTop (m : ℤ) :
    Units.map (gmZPow k m).appTop.hom.toMonoidHom (gmUnit k) = gmUnit k ^ m :=
  Units.ext (gmZPow_appTop_gmCoordinate k m)

/-- The power maps compose by multiplying the exponents. -/
theorem gmZPow_comp_gmZPow (m m' : ℤ) : gmZPow k m ≫ gmZPow k m' = gmZPow k (m * m') := by
  refine gm_hom_ext ?_ ?_
  · rw [Category.assoc, gmZPow_comp_gmStructure, gmZPow_comp_gmStructure,
      gmZPow_comp_gmStructure]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmZPow_appTop_gmCoordinate,
      gmZPow_appTop_gmCoordinate]
    have h := congrArg (fun a : Γ(gmOpen k, ⊤)ˣ => (a : Γ(gmOpen k, ⊤)))
      (map_zpow (Units.map (gmZPow k m).appTop.hom.toMonoidHom) (gmUnit k) m')
    rw [units_map_gmZPow_appTop, ← zpow_mul] at h
    exact h

/-- The power map of exponent `1` is the identity. -/
theorem gmZPow_one : gmZPow k 1 = 𝟙 _ := by
  refine gm_hom_ext ?_ ?_
  · rw [gmZPow_comp_gmStructure, Category.id_comp]
  · rw [gmZPow_appTop_gmCoordinate, zpow_one]
    rfl

/-- The inversion `x ↦ x⁻¹` of `𝔾_m` is an isomorphism. -/
instance gmZPow_neg_one_isIso : IsIso (gmZPow k (-1)) :=
  ⟨gmZPow k (-1), by rw [gmZPow_comp_gmZPow]; exact gmZPow_one k,
    by rw [gmZPow_comp_gmZPow]; exact gmZPow_one k⟩

section Finite

/-- The identification of `k[X]` with the functions on the affine line sends `X` to the
coordinate. -/
private theorem isoSpecPolynomial_hom_appTop_X :
    (affineLine.isoSpecPolynomial k).hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X) =
      lineCoordinate k := by
  rw [← lineCoordinate_pullback_isoSpecPolynomial_inv, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
  rfl

/-- The polynomial map `x ↦ x ^ n` of the affine line pulls the coordinate back to its `n`-th
power. -/
theorem polynomialMap_X_pow_appTop_lineCoordinate (n : ℕ) :
    (affineLine.polynomialMap (X ^ n : k[X])).appTop (lineCoordinate k) = lineCoordinate k ^ n := by
  rw [affineLine.polynomialMap, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, CommRingCat.comp_apply, lineCoordinate,
    AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  have h : (CommRingCat.ofHom (MvPolynomial.aeval (R := k)
      fun _ : PUnit.{u + 1} ↦ (X ^ n : k[X])).toRingHom).hom (MvPolynomial.X PUnit.unit) =
        (X : k[X]) ^ n := by
    simp
  rw [h, map_pow, map_pow, isoSpecPolynomial_hom_appTop_X]

/-- The preimage of `𝔾_m` under the `n`-th power map of the affine line is `𝔾_m`, for `n ≥ 1`. -/
theorem gmOpen_eq_polynomialMap_preimage {n : ℕ} (hn : 0 < n) :
    gmOpen k = affineLine.polynomialMap (X ^ n : k[X]) ⁻¹ᵁ gmOpen k := by
  rw [gmOpen, Scheme.preimage_basicOpen_top, polynomialMap_X_pow_appTop_lineCoordinate,
    Scheme.basicOpen_pow _ _ hn]

/-- The power map of `𝔾_m` of exponent `n ≥ 0` lies under the polynomial map `x ↦ x ^ n` of the
affine line. -/
theorem gmZPow_natCast_ι (n : ℕ) :
    gmZPow k (n : ℤ) ≫ (gmOpen k).ι = (gmOpen k).ι ≫ affineLine.polynomialMap (X ^ n : k[X]) := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, Category.assoc, affineLine.polynomialMap_over]
    exact gmZPow_comp_gmStructure k n
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply]
    change (gmZPow k (n : ℤ)).appTop (gmCoordinate k) =
      (gmOpen k).ι.appTop ((affineLine.polynomialMap (X ^ n : k[X])).appTop (lineCoordinate k))
    rw [gmZPow_appTop_gmCoordinate, polynomialMap_X_pow_appTop_lineCoordinate, map_pow,
      zpow_natCast, Units.val_pow_eq_pow_val]
    rfl

/-- The power map of `𝔾_m` of exponent `n ≥ 1` is finite. -/
theorem isFinite_gmZPow_natCast {n : ℕ} (hn : 0 < n) : IsFinite (gmZPow k (n : ℤ)) := by
  have hf : IsFinite (affineLine.polynomialMap (X ^ n : k[X])) :=
    affineLine.isFinite_polynomialMap (monic_X_pow n) (by rw [natDegree_X_pow]; exact hn)
  rw [eq_isoOfEq_hom_comp_morphismRestrict _ (gmOpen k) (gmOpen k)
    (gmOpen_eq_polynomialMap_preimage k hn) _ (gmZPow_natCast_ι k n)]
  have : IsFinite (affineLine.polynomialMap (X ^ n : k[X]) ∣_ gmOpen k) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict _ _).flip hf
  infer_instance

/-- The power map of `𝔾_m` of exponent `n ≥ 1` invertible in `k` is étale. -/
theorem etale_gmZPow_natCast {n : ℕ} (hn : 0 < n) (hnk : (n : k) ≠ 0) :
    Etale (gmZPow k (n : ℤ)) := by
  rw [eq_isoOfEq_hom_comp_morphismRestrict _ (gmOpen k) (gmOpen k)
    (gmOpen_eq_polynomialMap_preimage k hn) _ (gmZPow_natCast_ι k n)]
  have : Etale (affineLine.polynomialMap (X ^ n : k[X]) ∣_ gmOpen k) := by
    refine affineLine.etale_morphismRestrict_polynomialMap (monic_X_pow n)
      (by rw [natDegree_X_pow]; exact hn) ?_
    rw [← gmOpen_eq_polynomialMap_preimage k hn]
    intro x hx
    change derivative (X ^ n : k[X]) ∉ ((affineLine.isoSpecPolynomial k).hom x).asIdeal
    intro hmem
    have hx' : (affineLine.isoSpecPolynomial k).inv ((affineLine.isoSpecPolynomial k).hom x) ∈
        (affineLine k).basicOpen (AffineSpace.coord (Spec (.of k)) PUnit.unit) := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      exact hx
    rw [affineLine.isoSpecPolynomial_inv_mem_basicOpen_iff] at hx'
    have hprime := ((affineLine.isoSpecPolynomial k).hom x).isPrime
    rw [derivative_X_pow] at hmem
    rcases hprime.mem_or_mem hmem with h | h
    · exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
        (isUnit_C.mpr (IsUnit.mk0 _ hnk)))
    · exact hx' (hprime.mem_of_pow_mem _ h)
  infer_instance

end Finite

section Constants

variable (k' : Type u) [Field k'] [Algebra k k']

/-- The extension of constants `𝔾_m,k' → 𝔾_m,k` for a field extension `k'` of `k`: the
coordinate pulls back to the coordinate. -/
def gmConstantMap : (gmOpen k' : Scheme.{u}) ⟶ gmOpen k :=
  gmUnitHom k (gmStructure k' ≫ Spec.map (CommRingCat.ofHom (algebraMap k k')))
    (gmCoordinate k') (gmCoordinate_isUnit k')

@[reassoc (attr := simp)]
theorem gmConstantMap_comp_gmStructure :
    gmConstantMap k k' ≫ gmStructure k =
      gmStructure k' ≫ Spec.map (CommRingCat.ofHom (algebraMap k k')) :=
  gmUnitHom_comp_gmStructure _ _ _

@[simp]
theorem gmConstantMap_appTop_gmCoordinate :
    (gmConstantMap k k').appTop (gmCoordinate k) = gmCoordinate k' :=
  gmUnitHom_appTop_gmCoordinate _ _ _

/-- The extension of constants of `𝔾_m` lies under the extension of constants of the affine
line. -/
theorem gmConstantMap_ι :
    gmConstantMap k k' ≫ (gmOpen k).ι = (gmOpen k').ι ≫
      AffineSpace.map PUnit.{u + 1} (Spec.map (CommRingCat.ofHom (algebraMap k k'))) := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, Category.assoc, AffineSpace.map_over]
    exact gmConstantMap_comp_gmStructure k k'
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
    exact gmConstantMap_appTop_gmCoordinate k k'

/-- The preimage of `𝔾_m,k` under the extension of constants of the affine line is `𝔾_m,k'`. -/
theorem gmOpen_eq_map_preimage :
    gmOpen k' = AffineSpace.map PUnit.{u + 1}
      (Spec.map (CommRingCat.ofHom (algebraMap k k'))) ⁻¹ᵁ gmOpen k := by
  rw [gmOpen, gmOpen, Scheme.preimage_basicOpen_top, lineCoordinate, lineCoordinate,
    AffineSpace.map_appTop_coord]

/-- The extension of constants along a finite extension is finite. -/
instance isFinite_gmConstantMap [Module.Finite k k'] : IsFinite (gmConstantMap k k') := by
  have h0 : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k k'))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have hf : IsFinite (AffineSpace.map PUnit.{u + 1}
      (Spec.map (CommRingCat.ofHom (algebraMap k k')))) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map _).flip h0
  rw [eq_isoOfEq_hom_comp_morphismRestrict _ (gmOpen k) (gmOpen k')
    (gmOpen_eq_map_preimage k k') _ (gmConstantMap_ι k k')]
  have : IsFinite (AffineSpace.map PUnit.{u + 1}
      (Spec.map (CommRingCat.ofHom (algebraMap k k'))) ∣_ gmOpen k) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict _ _).flip hf
  infer_instance

/-- The extension of constants along a finite separable extension is étale. -/
instance etale_gmConstantMap [Module.Finite k k'] [Algebra.IsSeparable k k'] :
    Etale (gmConstantMap k k') := by
  have h0 : Etale (Spec.map (CommRingCat.ofHom (algebraMap k k'))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    have : Algebra.Etale k k' :=
      ⟨Algebra.FormallyEtale.of_isSeparable k k',
        Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    exact RingHom.etale_algebraMap.mpr this
  have hf : Etale (AffineSpace.map PUnit.{u + 1}
      (Spec.map (CommRingCat.ofHom (algebraMap k k')))) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map _).flip h0
  rw [eq_isoOfEq_hom_comp_morphismRestrict _ (gmOpen k) (gmOpen k')
    (gmOpen_eq_map_preimage k k') _ (gmConstantMap_ι k k')]
  infer_instance

end Constants

end Langlands.Henniart.Laumon
