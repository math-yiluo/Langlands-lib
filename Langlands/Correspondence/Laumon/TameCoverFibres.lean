import Langlands.Correspondence.Laumon.TameCovers
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.KummerCoverPoints
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.ConstantCover

/-!
# Fibres of the Kummer and constant covers of `𝔾_m` at the ends

Let `Ω` be the separable generic closure `endGenericClosure k` of the end field and
`Ω̄ = AlgebraicClosure Ω`. The geometric point `gmEndPoint k e : Spec Ω̄ → 𝔾_m` of an end `e`
lies over `x = t ^ ε` (`ε = 1` at `0, 0'`, `ε = -1` at `∞, ∞'`), and the local monodromy
`gmLocalMonodromy k e σ` acts on the fibre of every finite étale cover by precomposition with the
spectrum of the extension of `σ` to `Ω̄` (`gmLocalMonodromy_smul_left`). This module computes the
fibres at the ends of the Kummer covers and of the constant covers. Laumon (1987), Lemme (2.2.2.1),
p. 157, compares the two-ended tame groups by restricting the geometric Kummer cover `v ^ N = u`
along the punctured henselian trait at `0`; Katz (1986), (1.1.4.1) and (1.1.5.1), pp. 72–73, gives
the constant-field exact sequence and its tame-at-`0` form. The computations below, including the
inverse coordinate at `∞` and the fibres of the constant covers, are derived from the definitions:

* a point of the fibre of a finite étale cover `P` of an affine scheme is a ring map
  `Γ(P) → Ω̄` over the ring map of the base point (`fiberRingHomEquiv`), and the local monodromy
  composes it with the extension of `σ` (`fiberRingHom_gmLocalMonodromy_smul`);
* the fibre of the Kummer cover `u ^ n = x` at the end `e` is the set of `n`-th roots of `t ^ ε`
  in `Ω̄` (`gmKummerRoot`, `gmKummerRoot_injective`, `exists_gmKummerRoot_eq`), on which the local
  monodromy acts through the extension of `σ` (`gmKummerRoot_smul`); for `n` prime to the
  characteristic these roots lie in the tame closure `endTameField k`, so the Kummer covers are
  tame at every end, over every field (`isTameCoverAt_gmKummerCover`);
* over a perfect field, the ring maps `A → Ω̄` attached to the points of the fibres of the constant
  covers `𝔾_m ×_k Spec A` (and, for a finite étale `k`-scheme `P`, the maps from `Γ(P)` attached to
  points over `gmEndPoint k e ≫ gmStructure k`) take values in the image of the constants
  `endConstants k`, so an automorphism fixing the constants acts trivially on the constant covers
  (`gmLocalMonodromy_smul_constantCover`),
  the constant covers are tame at every end (`isTameCoverAt_constantCover`) and the local
  monodromy of such an automorphism lies in the geometric fundamental group
  (`gmLocalMonodromy_mem_gmGeometricSubgroup`).

The ends `0'` and `∞'` of the dual line have the same geometric points and local monodromy as
`0` and `∞` (`gmEndPoint_dualZero`, `gmLocalMonodromy_dualInfinity`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial Limits

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The spectrum of the extension to `AlgebraicClosure (endGenericClosure k)` of an automorphism
of the separable generic closure. -/
abbrev endGaloisSpec (σ : Gal(endGenericClosure k/endField k)) :
    Spec (.of (AlgebraicClosure (endGenericClosure k))) ⟶
      Spec (.of (AlgebraicClosure (endGenericClosure k))) :=
  Spec.map (CommRingCat.ofHom (fieldGaloisLift (endField k) (endGenericClosure k) σ :
    AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (endGenericClosure k)))

/-- **The local monodromy acts by precomposition.** The local monodromy of `σ` at the end `e`
sends a point `x : Spec Ω̄ → E` of the fibre of a finite étale cover `E` of `𝔾_m` to
`Spec (σ̄) ≫ x`, where `σ̄` is the extension of `σ` to `Ω̄`. -/
theorem gmLocalMonodromy_smul_left (e : FourierEnd) (σ : Gal(endGenericClosure k/endField k))
    (E : (gmOpen k : Scheme.{u}).FiniteEtale)
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj E) :
    (gmLocalMonodromy k e σ • x).left = endGaloisSpec k σ ≫ x.left := by
  rw [PreGaloisCategory.mulAction_def, gmLocalMonodromy, MonoidHom.comp_apply,
    Scheme.FiniteEtale.pullbackPathHom_apply]
  erw [Scheme.FiniteEtale.pullbackPathIso_hom_app_left]
  erw [fieldGaloisToAut_hom_app_left]
  rw [Scheme.FiniteEtale.pullbackFiberIso_inv_app_left]
  exact (Category.assoc _ _ _).trans (congrArg (endGaloisSpec k σ ≫ ·) (pullback.lift_fst _ _ _))

/-- The extension of `σ` to the algebraic closure fixes the geometric point of the end. -/
theorem endGaloisSpec_comp_gmEndPoint (e : FourierEnd) (σ : Gal(endGenericClosure k/endField k)) :
    endGaloisSpec k σ ≫ gmEndPoint k e = gmEndPoint k e := by
  rw [gmEndPoint, ← Category.assoc, fieldGeometricPoint_eq_specAlgebraMap, Scheme.specAlgebraMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  ext a
  exact (fieldGaloisLift (endField k) (endGenericClosure k) σ).commutes a


section Points

variable {Y : Scheme.{u}}

/-- The ring map of a morphism `g : Spec R ⟶ Y` into `Spec Γ(Y)` is `g^*` followed by
`Γ(Spec R) ≅ R`. -/
theorem spec_preimage_comp_toSpecΓ {R : CommRingCat.{u}} (g : Spec R ⟶ Y) :
    Spec.preimage (g ≫ Y.toSpecΓ) = g.appTop ≫ (Scheme.ΓSpecIso R).hom := by
  apply Spec.map_injective
  rw [Spec.map_preimage, Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality]

variable {Ω : Type u} [Field Ω]

/-- The ring map `Γ(Y) → Ω` of a geometric point `s` is the pullback `s^*` of global functions. -/
theorem pointRingHom_eq (s : Spec (.of Ω) ⟶ Y) :
    Scheme.pointRingHom s = s.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom :=
  spec_preimage_comp_toSpecΓ s

/-- The ring map of a morphism from `Spec Ω` into a spectrum, precomposed with `Spec ψ`. -/
theorem spec_preimage_specMap_comp {R : CommRingCat.{u}} (ψ : Ω →+* Ω)
    (g : Spec (.of Ω) ⟶ Spec R) :
    Spec.preimage (Spec.map (CommRingCat.ofHom ψ) ≫ g) = Spec.preimage g ≫ CommRingCat.ofHom ψ := by
  apply Spec.map_injective
  rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]

/-- The ring map of a geometric point precomposed with `Spec ψ`. -/
theorem pointRingHom_specMap_comp (ψ : Ω →+* Ω) (s : Spec (.of Ω) ⟶ Y) :
    Scheme.pointRingHom (Spec.map (CommRingCat.ofHom ψ) ≫ s) =
      Scheme.pointRingHom s ≫ CommRingCat.ofHom ψ := by
  apply Spec.map_injective
  rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc]

end Points

section KummerRoot

variable {Y : Scheme.{u}} {n : ℕ} [NeZero n] {f : Γ(Y, ⊤)} (hn : IsUnit (n : Γ(Y, ⊤)))
  (hf : IsUnit f) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)

/-- The `n`-th root of `f` at a point `x` of the geometric fibre of the Kummer cover `u ^ n = f`:
the value at `x` of the tautological root `u`. -/
def kummerRoot (x : (Scheme.FiniteEtale.fiber s).obj (Scheme.kummerFiniteEtale hn hf)) : Ω :=
  (Scheme.kummerPointRingHom hn hf s x).hom (AdjoinRoot.root _)

/-- The value of the tautological root is an `n`-th root of the value of `f`. -/
theorem kummerRoot_pow (x : (Scheme.FiniteEtale.fiber s).obj (Scheme.kummerFiniteEtale hn hf)) :
    kummerRoot hn hf s x ^ n = (Scheme.pointRingHom s).hom f := by
  have hr : (AdjoinRoot.root (X ^ n - C f) : Scheme.KummerAlgebra Y n f) ^ n =
      algebraMap Γ(Y, ⊤) (Scheme.KummerAlgebra Y n f) f := by
    have := AdjoinRoot.eval₂_root (X ^ n - C f)
    simpa [sub_eq_zero] using this
  rw [kummerRoot, ← map_pow, hr]
  exact congr($(Scheme.kummerStructureMap_comp_kummerPointRingHom hn hf s x).hom f)

/-- A point of the geometric fibre of the Kummer cover is determined by its root. -/
theorem kummerRoot_injective : Function.Injective (kummerRoot hn hf s) := by
  intro x y h
  have hx := Scheme.kummerStructureMap_comp_kummerPointRingHom hn hf s x
  have hy := Scheme.kummerStructureMap_comp_kummerPointRingHom hn hf s y
  have hxy : Scheme.kummerPointRingHom hn hf s x = Scheme.kummerPointRingHom hn hf s y := by
    ext1
    refine AdjoinRoot.ringHom_ext ?_ h
    ext a
    exact congr($(hx.trans hy.symm).hom a)
  apply Scheme.FiniteEtale.fiber_ext s
  apply pullback.hom_ext
  · exact (Scheme.FiniteEtale.fiber_left_comp s x).trans
      (Scheme.FiniteEtale.fiber_left_comp s y).symm
  · exact (Spec.map_preimage _).symm.trans ((congrArg Spec.map hxy).trans (Spec.map_preimage _))

/-- Every `n`-th root of the value of `f` is the root of a point of the geometric fibre of the
Kummer cover. -/
theorem exists_kummerRoot_eq (w : Ω) (hw : w ^ n = (Scheme.pointRingHom s).hom f) :
    ∃ x, kummerRoot hn hf s x = w := by
  have hev : eval₂ (Scheme.pointRingHom s).hom w (X ^ n - C f) = 0 := by simp [hw]
  let ψ : Scheme.KummerAlgebra Y n f →+* Ω := AdjoinRoot.lift (Scheme.pointRingHom s).hom w hev
  have hψ : Scheme.kummerStructureMap n f ≫ CommRingCat.ofHom ψ = Scheme.pointRingHom s := by
    ext a
    exact AdjoinRoot.lift_of hev
  refine ⟨Scheme.FiniteEtale.fiberMk s (Scheme.kummerFiniteEtale hn hf)
    (pullback.lift s (Spec.map (CommRingCat.ofHom ψ)) ?_) (pullback.lift_fst _ _ _), ?_⟩
  · rw [← Spec.map_comp, hψ, Spec.map_preimage]
  · change (Spec.preimage (pullback.lift s (Spec.map (CommRingCat.ofHom ψ)) _ ≫
      pullback.snd _ _)).hom (AdjoinRoot.root _) = w
    rw [pullback.lift_snd, Spec.preimage_map, CommRingCat.hom_ofHom]
    exact AdjoinRoot.lift_root _

/-- Precomposing a point of the geometric fibre with `Spec ψ` applies `ψ` to its root. -/
theorem kummerRoot_of_left_eq (ψ : Ω →+* Ω)
    (x y : (Scheme.FiniteEtale.fiber s).obj (Scheme.kummerFiniteEtale hn hf))
    (h : y.left = Spec.map (CommRingCat.ofHom ψ) ≫ x.left) :
    kummerRoot hn hf s y = ψ (kummerRoot hn hf s x) := by
  have : Scheme.kummerPointRingHom hn hf s y =
      Scheme.kummerPointRingHom hn hf s x ≫ CommRingCat.ofHom ψ := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, h]
    exact Category.assoc _ _ _
  rw [kummerRoot, kummerRoot, this]
  rfl

end KummerRoot

section EndPoint

variable (k : Type u) [Field k]

/-- The coordinate of the affine line pulls back along `affineLine.isoSpecPolynomial` to the
variable `X` of `k[X]`. -/
theorem isoSpecPolynomial_inv_appTop_lineCoordinate :
    (affineLine.isoSpecPolynomial k).inv.appTop (lineCoordinate k) =
      (Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X := by
  rw [affineLine.isoSpecPolynomial_inv, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    lineCoordinate, AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  congr 1
  simp

/-- The ring map `k[X] → Ω̄` through which the geometric point of the end `e` maps to the affine
line: `X ↦ t ^ ε`, followed by `endField k → Ω̄`. -/
abbrev endPointPolynomialHom (e : FourierEnd) :
    k[X] →+* AlgebraicClosure (endGenericClosure k) :=
  (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k))).comp
    (eval₂RingHom ((endRing k).subtype.comp (endConstantHom k)) (endLineCoordinate k e))

/-- The geometric point of the end `e`, followed by `𝔾_m → 𝔸¹`, is the spectrum of
`endPointPolynomialHom k e`. -/
theorem gmEndPoint_comp_ι (e : FourierEnd) :
    gmEndPoint k e ≫ (gmOpen k).ι =
      Spec.map (CommRingCat.ofHom (endPointPolynomialHom k e)) ≫
        (affineLine.isoSpecPolynomial k).inv := by
  rw [gmEndPoint, Category.assoc, puncturedEndToGm, IsOpenImmersion.lift_fac, puncturedEndToLine,
    ← Category.assoc, fieldGeometricPoint_eq_specAlgebraMap, Scheme.specAlgebraMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- The coordinate `x` of `𝔾_m` takes the value `t ^ ε` at the geometric point of the end `e`. -/
theorem pointRingHom_gmEndPoint_gmCoordinate (e : FourierEnd) :
    (Scheme.pointRingHom (gmEndPoint k e)).hom (gmCoordinate k) =
      algebraMap (endField k) (AlgebraicClosure (endGenericClosure k)) (endLineCoordinate k e) := by
  have h1 : (gmEndPoint k e).appTop (gmCoordinate k) =
      (Spec.map (CommRingCat.ofHom (endPointPolynomialHom k e))).appTop
        ((affineLine.isoSpecPolynomial k).inv.appTop (lineCoordinate k)) := by
    exact congrArg (fun g : Spec (.of (AlgebraicClosure (endGenericClosure k))) ⟶ affineLine k =>
      g.appTop (lineCoordinate k)) (gmEndPoint_comp_ι k e)
  rw [pointRingHom_eq, CommRingCat.comp_apply, h1, isoSpecPolynomial_inv_appTop_lineCoordinate,
    ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply,
    Iso.inv_hom_id_apply]
  simp

/-- The constants `k → Ω̄` of the geometric points of the ends. -/
abbrev endPointConstantHom : k →+* AlgebraicClosure (endGenericClosure k) :=
  (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k))).comp
    ((endRing k).subtype.comp (endConstantHom k))

/-- The geometric point of the end `e`, followed by the structure morphism of `𝔾_m`, is the
spectrum of the constants `k → Ω̄`. -/
theorem gmEndPoint_comp_gmStructure (e : FourierEnd) :
    gmEndPoint k e ≫ gmStructure k = Spec.map (CommRingCat.ofHom (endPointConstantHom k)) := by
  rw [gmStructure, ← Category.assoc, gmEndPoint_comp_ι, Category.assoc,
    affineLine.isoSpecPolynomial_inv_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  simp

/-- The ring map `k → Ω̄` through which the geometric point of an end lies over `Spec k`. -/
theorem baseRingHom_gmEndPoint (e : FourierEnd) :
    Scheme.FiniteEtale.baseRingHom (gmStructure k) (gmEndPoint k e) = endPointConstantHom k := by
  rw [Scheme.FiniteEtale.baseRingHom, gmEndPoint_comp_gmStructure, Spec.preimage_map,
    CommRingCat.hom_ofHom]

end EndPoint

section DualEnds

variable (k : Type u) [Field k]

/-- The geometric point of `𝔾_m` at `0'` is the one at `0`: the punctured end traits and their
maps to the line agree, the coordinate being `t` at both. -/
theorem gmEndPoint_dualZero : gmEndPoint k .dualZero = gmEndPoint k .zero := rfl

/-- The geometric point of `𝔾_m` at `∞'` is the one at `∞`. -/
theorem gmEndPoint_dualInfinity : gmEndPoint k .dualInfinity = gmEndPoint k .infinity := rfl

/-- The local monodromy at `0'` is the local monodromy at `0`. -/
theorem gmLocalMonodromy_dualZero : gmLocalMonodromy k .dualZero = gmLocalMonodromy k .zero := rfl

/-- The local monodromy at `∞'` is the local monodromy at `∞`. -/
theorem gmLocalMonodromy_dualInfinity :
    gmLocalMonodromy k .dualInfinity = gmLocalMonodromy k .infinity := rfl

/-- Tameness at `0'` is tameness at `0`. -/
theorem isTameCoverAt_dualZero_iff (E : (gmOpen k : Scheme.{u}).FiniteEtale) :
    IsTameCoverAt k .dualZero E ↔ IsTameCoverAt k .zero E := Iff.rfl

/-- Tameness at `∞'` is tameness at `∞`. -/
theorem isTameCoverAt_dualInfinity_iff (E : (gmOpen k : Scheme.{u}).FiniteEtale) :
    IsTameCoverAt k .dualInfinity E ↔ IsTameCoverAt k .infinity E := Iff.rfl

end DualEnds

section SeparableRoots

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

/-- An `n`-th root in `AlgebraicClosure Ω` of a nonzero `a ∈ K`, with `n` invertible in `K`, comes
from an `n`-th root of `a` in the separably closed field `Ω`: it is separable over `Ω`. -/
theorem exists_algebraMap_eq_of_pow_eq {n : ℕ} (hn : (n : K) ≠ 0) {a : K} (ha : a ≠ 0)
    (w : AlgebraicClosure Ω) (hw : w ^ n = algebraMap K (AlgebraicClosure Ω) a) :
    ∃ ϖ : Ω, algebraMap Ω (AlgebraicClosure Ω) ϖ = w ∧ ϖ ^ n = algebraMap K Ω a := by
  have hn' : ((n : ℕ) : Ω) ≠ 0 := by
    rw [← map_natCast (algebraMap K Ω) n]
    exact (_root_.map_ne_zero _).mpr hn
  have ha' : algebraMap K Ω a ≠ 0 := (_root_.map_ne_zero _).mpr ha
  have hroot : aeval w (X ^ n - C (algebraMap K Ω a)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hw, ← IsScalarTower.algebraMap_apply, sub_self]
  have hsep : IsSeparable Ω w :=
    (separable_X_pow_sub_C _ hn' ha').of_dvd (minpoly.dvd _ w hroot)
  obtain ⟨ϖ, hϖ⟩ := IsPurelyInseparable.inseparable Ω w hsep
  refine ⟨ϖ, hϖ, ?_⟩
  apply (algebraMap Ω (AlgebraicClosure Ω)).injective
  rw [map_pow, hϖ, hw, ← IsScalarTower.algebraMap_apply]

omit [IsSepClosed Ω] in
variable (K Ω) in
/-- The algebra map to the algebraic closure of `Ω` factors through `Ω`. -/
theorem algebraMap_algebraicClosure_eq :
    algebraMap K (AlgebraicClosure Ω) =
      (algebraMap Ω (AlgebraicClosure Ω)).comp (algebraMap K Ω) :=
  IsScalarTower.algebraMap_eq _ _ _

/-- Over a perfect field `K`, an element of `AlgebraicClosure Ω` integral over `K` comes from an
element of the separably closed field `Ω` integral over `K`: it is separable over `K`, hence over
`Ω`. -/
theorem exists_algebraMap_eq_of_isIntegral [PerfectField K] (z : AlgebraicClosure Ω)
    (hz : IsIntegral K z) :
    ∃ ω : Ω, algebraMap Ω (AlgebraicClosure Ω) ω = z ∧ IsIntegral K ω := by
  have hq : (minpoly K z).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hz)
  have hroot : aeval z ((minpoly K z).map (algebraMap K Ω)) = 0 := by
    rw [aeval_map_algebraMap, minpoly.aeval]
  have hsep : IsSeparable Ω z := hq.map.of_dvd (minpoly.dvd _ z hroot)
  obtain ⟨ω, hω⟩ := IsPurelyInseparable.inseparable Ω z hsep
  refine ⟨ω, hω, ?_⟩
  rw [← isIntegral_algebraMap_iff (B := AlgebraicClosure Ω), hω]
  exact hz

end SeparableRoots

section GmKummer

variable (k : Type u) [Field k] (e : FourierEnd)

/-- The exponent `ε = ±1` of an end squares to one. -/
theorem FourierEnd.coordinateExponent_mul_self :
    e.coordinateExponent * e.coordinateExponent = 1 := by
  cases e <;> rfl

/-- The uniformizer of the end trait is nonzero in the end field. -/
theorem endUniformizer_coe_ne_zero : ((endUniformizer k e : endRing k) : endField k) ≠ 0 := by
  change algebraMap (RatFunc k) (endField k) RatFunc.X ≠ 0
  exact fun h => RatFunc.X_ne_zero
    ((map_eq_zero_iff _ (algebraMap (RatFunc k) (endField k)).injective).mp h)

/-- The inclusion `Ω → Ω̄` of the separable generic closure in its algebraic closure. -/
abbrev endClosureInclusion : endGenericClosure k →+* AlgebraicClosure (endGenericClosure k) :=
  @algebraMap _ _ _ _
    (@AlgebraicClosure.instAlgebra (endGenericClosure k) _ (endGenericClosure k) _ (Algebra.id _))

variable (n : ℕ) [NeZero n] (hn : ¬ ringChar k ∣ n)

include hn in
/-- An `n`-th root in `Ω̄` of `t ^ ε`, for `n` prime to the characteristic, lies in the separable
generic closure, and there in the tame closure `endTameField k`. -/
theorem exists_mem_endTameField_of_pow_eq (w : AlgebraicClosure (endGenericClosure k))
    (hw : w ^ n = algebraMap (endField k) _ (endLineCoordinate k e)) :
    ∃ ϖ ∈ endTameField k, endClosureInclusion k ϖ = w := by
  have := IsSepClosure.sep_closed (endField k) (K := endGenericClosure k)
  have hn0 : ((n : ℕ) : endField k) ≠ 0 := by
    have hk : (n : k) ≠ 0 := fun h => hn ((CharP.cast_eq_zero_iff k (ringChar k) n).mp h)
    rw [← map_natCast ((endRing k).subtype.comp (endConstantHom k)) n]
    exact (_root_.map_ne_zero _).mpr hk
  have ha : endLineCoordinate k e ≠ 0 := zpow_ne_zero _ (endUniformizer_coe_ne_zero k e)
  obtain ⟨ϖ', hϖ', hpow⟩ := exists_algebraMap_eq_of_pow_eq hn0 ha w hw
  set ε := e.coordinateExponent
  have hεε : ε * ε = 1 := FourierEnd.coordinateExponent_mul_self e
  have hgen : ϖ' ^ ε ∈ endTameField k := by
    refine IntermediateField.subset_adjoin _ _
      (Or.inr ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), hn, ?_⟩)
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hpow,
      endLineCoordinate, ← map_zpow₀, ← zpow_mul, hεε, zpow_one]
    rfl
  refine ⟨ϖ', ?_, hϖ'⟩
  have : (ϖ' ^ ε) ^ ε = ϖ' := by rw [← zpow_mul, hεε, zpow_one]
  rw [← this]
  exact zpow_mem hgen ε

/-- The `n`-th root of `t ^ ε` attached to a point of the fibre of the Kummer cover `u ^ n = x` at
the geometric point of the end `e`. -/
abbrev gmKummerRoot
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj (gmKummerCover k n hn)) :
    AlgebraicClosure (endGenericClosure k) :=
  kummerRoot (gmNatCast_isUnit k hn) (gmCoordinate_isUnit k) (gmEndPoint k e) x

/-- The root of a point of the fibre of the Kummer cover at the end `e` is an `n`-th root of
`t ^ ε`. -/
theorem gmKummerRoot_pow
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj (gmKummerCover k n hn)) :
    gmKummerRoot k e n hn x ^ n = algebraMap (endField k) _ (endLineCoordinate k e) := by
  exact (kummerRoot_pow _ _ _ x).trans (pointRingHom_gmEndPoint_gmCoordinate k e)

/-- A point of the fibre of the Kummer cover at the end `e` is determined by its root. -/
theorem gmKummerRoot_injective : Function.Injective (gmKummerRoot k e n hn) :=
  kummerRoot_injective _ _ _

/-- Every `n`-th root of `t ^ ε` in `Ω̄` is the root of a point of the fibre of the Kummer cover
at the end `e`. -/
theorem exists_gmKummerRoot_eq (w : AlgebraicClosure (endGenericClosure k))
    (hw : w ^ n = algebraMap (endField k) _ (endLineCoordinate k e)) :
    ∃ x, gmKummerRoot k e n hn x = w :=
  exists_kummerRoot_eq _ _ _ w (by rw [hw, pointRingHom_gmEndPoint_gmCoordinate])

/-- The local monodromy acts on the roots of the Kummer cover through the extension of `σ` to
`Ω̄`. -/
theorem gmKummerRoot_smul (σ : Gal(endGenericClosure k/endField k))
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj (gmKummerCover k n hn)) :
    gmKummerRoot k e n hn (gmLocalMonodromy k e σ • x) =
      fieldGaloisLift (endField k) (endGenericClosure k) σ (gmKummerRoot k e n hn x) :=
  kummerRoot_of_left_eq _ _ _ _ x _ (gmLocalMonodromy_smul_left k e σ _ x)

/-- **The Kummer covers are tame at every end**, for every field `k`: the wild inertia fixes the
`n`-th roots of `t ^ ε` in the tame closure. -/
theorem isTameCoverAt_gmKummerCover : IsTameCoverAt k e (gmKummerCover k n hn) := by
  intro σ hσ x
  apply gmKummerRoot_injective k e n hn
  rw [gmKummerRoot_smul]
  obtain ⟨ϖ, hϖ, hw⟩ := exists_mem_endTameField_of_pow_eq k e n hn _ (gmKummerRoot_pow k e n hn x)
  have hσ' := (IntermediateField.mem_fixingSubgroup_iff (endTameField k) σ).mp hσ
  rw [← hw, fieldGaloisLift_algebraMap, hσ' ϖ hϖ]

end GmKummer

section AffineFibre

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)

/-- The underlying scheme of a finite étale scheme over an affine scheme is affine. -/
instance isAffine_finiteEtale_obj_left [IsAffine Y] (P : Y.FiniteEtale) : IsAffine P.obj.left :=
  have : IsFinite P.obj.hom := P.property
  have : IsAffine ((Functor.fromPUnit Y).obj P.obj.right) := inferInstanceAs (IsAffine Y)
  isAffine_of_isAffineHom P.obj.hom

/-- The ring map `Γ(P) → Ω` of a point of the geometric fibre at `s` of a finite étale
`Y`-scheme `P`. -/
abbrev fiberRingHom {P : Y.FiniteEtale} (x : (Scheme.FiniteEtale.fiber s).obj P) :
    Γ(P.obj.left, ⊤) ⟶ CommRingCat.of Ω :=
  Scheme.pointRingHom x.left

/-- The ring map of a point of the geometric fibre restricts to the ring map of `s` on `Γ(Y)`. -/
theorem appTop_comp_fiberRingHom {P : Y.FiniteEtale} (x : (Scheme.FiniteEtale.fiber s).obj P) :
    P.obj.hom.appTop ≫ fiberRingHom s x = Scheme.pointRingHom s := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
  exact (Category.assoc _ _ _).trans ((congrArg (x.left ≫ ·)
    (Scheme.toSpecΓ_naturality P.obj.hom).symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Y.toSpecΓ) (Scheme.FiniteEtale.fiber_left_comp s x))))

/-- **Points of geometric fibres as ring maps.** Over an affine scheme `Y`, the points of the
geometric fibre at `s` of a finite étale `Y`-scheme `P` are the ring maps `Γ(P) → Ω` restricting
to the ring map of `s` on `Γ(Y)`. -/
def fiberRingHomEquiv [IsAffine Y] (P : Y.FiniteEtale) :
    (Scheme.FiniteEtale.fiber s).obj P ≃
      {φ : Γ(P.obj.left, ⊤) ⟶ CommRingCat.of Ω //
        P.obj.hom.appTop ≫ φ = Scheme.pointRingHom s} where
  toFun x := ⟨fiberRingHom s x, appTop_comp_fiberRingHom s x⟩
  invFun φ := Scheme.FiniteEtale.fiberMk s P (Spec.map φ.1 ≫ P.obj.left.isoSpec.inv) (by
    rw [← cancel_mono Y.toSpecΓ, Category.assoc, Category.assoc, Scheme.toSpecΓ_naturality,
      Scheme.isoSpec_inv_toSpecΓ_assoc, ← Spec.map_comp, φ.2, Spec.map_preimage])
  left_inv x := by
    apply Scheme.FiniteEtale.fiber_ext
    change Spec.map (Spec.preimage (x.left ≫ P.obj.left.toSpecΓ)) ≫ P.obj.left.isoSpec.inv = x.left
    rw [Spec.map_preimage]
    exact (Category.assoc _ _ _).trans ((congrArg (x.left ≫ ·)
      P.obj.left.isoSpec.hom_inv_id).trans (Category.comp_id _))
  right_inv φ := by
    apply Subtype.ext
    change Spec.preimage ((Spec.map φ.1 ≫ P.obj.left.isoSpec.inv) ≫ P.obj.left.isoSpec.hom) = φ.1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Spec.preimage_map]

/-- The ring map attached by `fiberRingHomEquiv` to a point is `fiberRingHom`. -/
@[simp]
theorem fiberRingHomEquiv_apply [IsAffine Y] (P : Y.FiniteEtale)
    (x : (Scheme.FiniteEtale.fiber s).obj P) :
    (fiberRingHomEquiv s P x).1 = fiberRingHom s x :=
  rfl

/-- Precomposing a point of the geometric fibre with `Spec ψ` composes its ring map with `ψ`. -/
theorem fiberRingHom_of_left_eq (ψ : Ω →+* Ω) {P : Y.FiniteEtale}
    (x y : (Scheme.FiniteEtale.fiber s).obj P)
    (h : y.left = Spec.map (CommRingCat.ofHom ψ) ≫ x.left) :
    fiberRingHom s y = fiberRingHom s x ≫ CommRingCat.ofHom ψ := by
  rw [fiberRingHom, h]
  exact pointRingHom_specMap_comp ψ x.left

end AffineFibre

/-- The local monodromy acts on the ring maps of the points of the fibres at the end `e` by
composition with the extension of `σ` to `Ω̄`. -/
theorem fiberRingHom_gmLocalMonodromy_smul (k : Type u) [Field k] (e : FourierEnd)
    (σ : Gal(endGenericClosure k/endField k)) (E : (gmOpen k : Scheme.{u}).FiniteEtale)
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj E) :
    fiberRingHom (gmEndPoint k e) (gmLocalMonodromy k e σ • x) =
      fiberRingHom (gmEndPoint k e) x ≫ CommRingCat.ofHom
        (fieldGaloisLift (endField k) (endGenericClosure k) σ :
          AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (endGenericClosure k)) :=
  fiberRingHom_of_left_eq (gmEndPoint k e) _ x _ (gmLocalMonodromy_smul_left k e σ E x)

section Constants

variable (k : Type u) [Field k]

/-- The constants of the geometric points of the ends factor through the inclusion `Ω → Ω̄`. -/
theorem endPointConstantHom_eq :
    endPointConstantHom k = (endClosureInclusion k).comp
      ((algebraMap (endField k) (endGenericClosure k)).comp
        ((endRing k).subtype.comp (endConstantHom k))) := by
  rw [endPointConstantHom, algebraMap_algebraicClosure_eq (endField k) (endGenericClosure k)]
  rfl

/-- Over a perfect field `k`, an element of `Ω̄` which is a root of a monic polynomial over `k` is
the image of a constant, an element of `endConstants k`. -/
theorem exists_mem_endConstants_of_eval₂_eq_zero [PerfectField k]
    (z : AlgebraicClosure (endGenericClosure k)) (p : k[X]) (hp : p.Monic)
    (hz : p.eval₂ (endPointConstantHom k) z = 0) :
    ∃ ω ∈ endConstants k, endClosureInclusion k ω = z := by
  have := IsSepClosure.sep_closed (endField k) (K := endGenericClosure k)
  let _ : Algebra k (endGenericClosure k) := endClosureConstantAlgebra k
  have hz' : p.eval₂ (algebraMap k (AlgebraicClosure (endGenericClosure k))) z = 0 := by
    rw [algebraMap_algebraicClosure_eq k (endGenericClosure k)]
    rw [endPointConstantHom_eq] at hz
    exact hz
  obtain ⟨ω, hω, hint⟩ := exists_algebraMap_eq_of_isIntegral (K := k) z ⟨p, hp, hz'⟩
  exact ⟨ω, hint, hω⟩

/-- An automorphism `σ` of the separable generic closure fixing the constants extends to an
automorphism of `Ω̄` fixing every root of a monic polynomial over a perfect field `k`. -/
theorem fieldGaloisLift_eq_self_of_eval₂_eq_zero [PerfectField k]
    (σ : Gal(endGenericClosure k/endField k)) (hσ : ∀ c ∈ endConstants k, σ c = c)
    (z : AlgebraicClosure (endGenericClosure k)) (p : k[X]) (hp : p.Monic)
    (hz : p.eval₂ (endPointConstantHom k) z = 0) :
    fieldGaloisLift (endField k) (endGenericClosure k) σ z = z := by
  obtain ⟨ω, hω, rfl⟩ := exists_mem_endConstants_of_eval₂_eq_zero k z p hp hz
  rw [endClosureInclusion, fieldGaloisLift_algebraMap, hσ ω hω]

/-- The constants are contained in the tame closure. -/
theorem endConstants_le_endTameField (c : endGenericClosure k) (hc : c ∈ endConstants k) :
    c ∈ endTameField k :=
  IntermediateField.subset_adjoin _ _ (Or.inl hc)

/-- The constants are contained in the maximal unramified subextension. -/
theorem endConstants_le_endUnramifiedField (c : endGenericClosure k) (hc : c ∈ endConstants k) :
    c ∈ endUnramifiedField k :=
  IntermediateField.subset_adjoin _ _ hc

end Constants

section ConstantCovers

variable (k : Type u) [Field k] (e : FourierEnd)

/-- The local monodromy acts on the ring maps `A → Ω̄` describing the fibre of a constant cover
`𝔾_m ×_k Spec A` by composition with the extension of `σ` to `Ω̄`. -/
theorem fiberConstantCoverEquiv_gmLocalMonodromy_smul (σ : Gal(endGenericClosure k/endField k))
    (A : Scheme.FiniteEtale.FiniteEtaleAlgebra k)
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj
      (Scheme.FiniteEtale.constantCover (gmStructure k) A)) :
    (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) (gmEndPoint k e) A
        (gmLocalMonodromy k e σ • x)).1 =
      (fieldGaloisLift (endField k) (endGenericClosure k) σ :
        AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (endGenericClosure k)).comp
        (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) (gmEndPoint k e) A x).1 := by
  rw [Scheme.FiniteEtale.fiberConstantCoverEquiv_apply,
    Scheme.FiniteEtale.fiberConstantCoverEquiv_apply]
  have h : (gmLocalMonodromy k e σ • x).left ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (fieldGaloisLift (endField k) (endGenericClosure k) σ :
        AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (endGenericClosure k))) ≫
        (x.left ≫ pullback.snd (gmStructure k) A.specHom) :=
    (congrArg (· ≫ pullback.snd (gmStructure k) A.specHom)
      (gmLocalMonodromy_smul_left k e σ _ x)).trans (Category.assoc _ _ _)
  rw [h, spec_preimage_specMap_comp]
  rfl

/-- **Elements fixing the constants act trivially on the constant covers.** Over a perfect field,
if `σ` fixes `endConstants k`, the local monodromy of `σ` acts trivially on the fibre at the end
`e` of every constant cover `𝔾_m ×_k Spec A`. -/
theorem gmLocalMonodromy_smul_constantCover [PerfectField k]
    (σ : Gal(endGenericClosure k/endField k)) (hσ : ∀ c ∈ endConstants k, σ c = c)
    (A : Scheme.FiniteEtale.FiniteEtaleAlgebra k)
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj
      (Scheme.FiniteEtale.constantCover (gmStructure k) A)) :
    gmLocalMonodromy k e σ • x = x := by
  apply (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) (gmEndPoint k e) A).injective
  apply Subtype.ext
  rw [fiberConstantCoverEquiv_gmLocalMonodromy_smul]
  set φ := (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) (gmEndPoint k e) A x).1
  have hφ : φ.comp (algebraMap k A.1) = endPointConstantHom k :=
    (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) (gmEndPoint k e) A x).2.trans
      (baseRingHom_gmEndPoint k e)
  ext a
  refine fieldGaloisLift_eq_self_of_eval₂_eq_zero k σ hσ (φ a) (minpoly k a)
    (minpoly.monic (Algebra.IsIntegral.isIntegral a)) ?_
  rw [← hφ, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

/-- **The constant covers are tame at every end**, over a perfect field. -/
theorem isTameCoverAt_constantCover [PerfectField k] (A : Scheme.FiniteEtale.FiniteEtaleAlgebra k) :
    IsTameCoverAt k e (Scheme.FiniteEtale.constantCover (gmStructure k) A) :=
  fun σ hσ x => gmLocalMonodromy_smul_constantCover k e σ
    (fun c hc => (IntermediateField.mem_fixingSubgroup_iff (endTameField k) σ).mp hσ c
      (endConstants_le_endTameField k c hc)) A x

end ConstantCovers

section Geometric

variable (k : Type u) [Field k] (e : FourierEnd)

/-- Over a perfect field, if `σ` fixes `endConstants k`, the extension of `σ` to `Ω̄` fixes every
point of the geometric fibre at the end `e` of a finite étale `k`-scheme. -/
theorem endGaloisSpec_comp_left_of_fiber [PerfectField k]
    (σ : Gal(endGenericClosure k/endField k)) (hσ : ∀ c ∈ endConstants k, σ c = c)
    (P : (Spec (.of k)).FiniteEtale)
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e ≫ gmStructure k)).obj P) :
    endGaloisSpec k σ ≫ x.left = x.left := by
  have : IsFinite P.obj.hom := P.property
  have : IsAffine ((Functor.fromPUnit (Spec (.of k))).obj P.obj.right) :=
    inferInstanceAs (IsAffine (Spec (.of k)))
  have hfin : P.obj.hom.appTop.hom.Finite := Scheme.Hom.finite_appTop P.obj.hom
  have hpt : Scheme.pointRingHom (gmEndPoint k e ≫ gmStructure k) =
      (Scheme.ΓSpecIso (.of k)).hom ≫ CommRingCat.ofHom (endPointConstantHom k) := by
    rw [gmEndPoint_comp_gmStructure, pointRingHom_eq, Scheme.ΓSpecIso_naturality]
  set φ := fiberRingHom (gmEndPoint k e ≫ gmStructure k) x
  have hφ : φ.hom.comp P.obj.hom.appTop.hom =
      (endPointConstantHom k).comp (Scheme.ΓSpecIso (.of k)).hom.hom :=
    congrArg CommRingCat.Hom.hom ((appTop_comp_fiberRingHom _ x).trans hpt)
  have key : φ ≫ CommRingCat.ofHom (fieldGaloisLift (endField k) (endGenericClosure k) σ :
      AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (endGenericClosure k)) = φ := by
    ext b
    obtain ⟨q, hq, hqb⟩ := hfin.to_isIntegral b
    change fieldGaloisLift (endField k) (endGenericClosure k) σ (φ.hom b) = φ.hom b
    refine fieldGaloisLift_eq_self_of_eval₂_eq_zero k σ hσ (φ.hom b)
      (q.map (Scheme.ΓSpecIso (.of k)).hom.hom) (hq.map _) ?_
    rw [eval₂_map, ← hφ, ← hom_eval₂, hqb, map_zero]
  have hy : (endGaloisSpec k σ ≫ x.left) ≫ P.obj.hom = gmEndPoint k e ≫ gmStructure k :=
    (Category.assoc _ _ _).trans ((congrArg (endGaloisSpec k σ ≫ ·)
      (Scheme.FiniteEtale.fiber_left_comp _ x)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ gmStructure k) (endGaloisSpec_comp_gmEndPoint k e σ))))
  let y := Scheme.FiniteEtale.fiberMk _ P (endGaloisSpec k σ ≫ x.left) hy
  have hyx : y = x := (fiberRingHomEquiv _ P).injective
    (Subtype.ext ((fiberRingHom_of_left_eq _ _ x y rfl).trans key))
  exact congrArg Over.Hom.left hyx

/-- **Elements fixing the constants have geometric local monodromy.** Over a perfect field, if `σ`
fixes `endConstants k` (for instance if `σ` fixes the maximal unramified subextension), the local
monodromy of `σ` at the end `e` lies in the geometric fundamental group: its image in
`π₁(Spec k)` is trivial. -/
theorem gmLocalMonodromy_mem_gmGeometricSubgroup [PerfectField k]
    (σ : Gal(endGenericClosure k/endField k)) (hσ : ∀ c ∈ endConstants k, σ c = c) :
    gmLocalMonodromy k e σ ∈ gmGeometricSubgroup k (gmEndPoint k e) := by
  rw [gmGeometricSubgroup, MonoidHom.mem_ker]
  apply Aut.ext
  apply Iso.ext
  ext P x
  apply Scheme.FiniteEtale.fiber_ext
  change ((Scheme.FiniteEtale.pullbackPathIso (gmStructure k)
    (gmLocalMonodromy k e σ).asIso).hom.app P x).left = x.left
  refine (Scheme.FiniteEtale.pullbackPathIso_hom_app_left _ _ P x).trans ?_
  refine (congrArg (· ≫ pullback.fst P.obj.hom (gmStructure k))
    (gmLocalMonodromy_smul_left k e σ _
      ((Scheme.FiniteEtale.pullbackFiberIso (gmStructure k) (gmEndPoint k e)).inv.app P x))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (endGaloisSpec k σ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
  exact endGaloisSpec_comp_left_of_fiber k e σ hσ P x

/-- Over a perfect field, the local monodromy of an element fixing the maximal unramified
subextension lies in the geometric fundamental group. -/
theorem gmLocalMonodromy_mem_gmGeometricSubgroup_of_mem_fixingSubgroup [PerfectField k]
    (σ : Gal(endGenericClosure k/endField k)) (hσ : σ ∈ (endUnramifiedField k).fixingSubgroup) :
    gmLocalMonodromy k e σ ∈ gmGeometricSubgroup k (gmEndPoint k e) :=
  gmLocalMonodromy_mem_gmGeometricSubgroup k e σ fun c hc =>
    (IntermediateField.mem_fixingSubgroup_iff (endUnramifiedField k) σ).mp hσ c
      (endConstants_le_endUnramifiedField k c hc)

end Geometric

end Langlands.Henniart.Laumon
