import Langlands.Correspondence.Laumon.LocalFourierBaseChange
import Langlands.Correspondence.Laumon.CondensedDerivedPullbackComparisons
import Langlands.Correspondence.Laumon.EndPointCharts
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback
import Langlands.Correspondence.Laumon.TraitEndIsomorphisms

/-!
# The local Fourier kernels under simultaneous negation of both coordinates

Let `ν` be an automorphism of the end ring fixing the constants with `ν t = -t`, and `νF` its
extension to the end field. The end charts and the maps of the punctured ends to the line
intertwine `Spec ν` and `Spec νF` with the negation `x ↦ -x` of the affine line
(`specMap_comp_endTraitToChart`, `specMap_comp_puncturedEndToLine`), since the coordinate of each
chart is `t` or `1/t`. The negation `(x, x') ↦ (-x, -x')` of the Fourier plane fixes the standard
pairing `xx'`, so the arithmetic Fourier kernel `Lψ(xx')` is invariant under it
(`nonempty_arithmeticFourierKernel_planeNeg`). Lifting `ν × ν` to the open `U_φ` of each phase,
the base change of extension by zero along the open immersions and the monoidal structure of the
derived pullback give a natural identification of the pullback of the local kernel along `ν × ν`
with the local kernel of the pullback along `Spec νF` (`nonempty_localFourierKernel_negIso`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Polynomial
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Line

variable (k : Type u) [Field k]

/-- The substitution `X ↦ -X` of the polynomial ring `k[X]`. -/
def polynomialNeg : k[X] →+* k[X] :=
  Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)

theorem polynomialNeg_comp_C : (polynomialNeg k).comp Polynomial.C = Polynomial.C :=
  RingHom.ext fun c => by simp [polynomialNeg]

theorem polynomialNeg_X : polynomialNeg k Polynomial.X = -Polynomial.X := by
  simp [polynomialNeg]

/-- A point `X = φ X` of the affine line followed by the negation is the point `X = -φ X`. -/
theorem specMap_comp_isoSpecPolynomial_inv_comp_neg {R : Type u} [CommRing R] (φ : k[X] →+* R) :
    Spec.map (CommRingCat.ofHom φ) ≫ (affineLine.isoSpecPolynomial k).inv ≫
        AffineSpace.neg PUnit.{u + 1} (Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (φ.comp (polynomialNeg k))) ≫
        (affineLine.isoSpecPolynomial k).inv := by
  rw [← Category.assoc, specMap_comp_isoSpecPolynomial_inv k (R := .of R),
    specMap_comp_isoSpecPolynomial_inv k (R := .of R)]
  refine AffineSpace.hom_ext ?_ fun i => ?_
  · simp only [Category.assoc, AffineSpace.neg_over, AffineSpace.homOfVector_over,
      RingHom.comp_assoc, polynomialNeg_comp_C]
  · simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.neg_appTop_coord,
      map_neg, AffineSpace.homOfVector_appTop_coord, RingHom.comp_apply, polynomialNeg_X]

variable {k}

/-- If `ν` fixes the constants and sends `t` to `-t`, then `Spec ν` followed by the chart map of an
end trait is the chart map followed by the negation of the line. -/
theorem specMap_comp_endTraitToChart (ν : endRing k →+* endRing k)
    (hνc : ∀ c : k, ν (endConstantHom k c) = endConstantHom k c)
    (hνt : ν (endUniformizer k .zero) = -endUniformizer k .zero) (e : FourierEnd) :
    Spec.map (CommRingCat.ofHom ν) ≫ endTraitToChart k e =
      endTraitToChart k e ≫ AffineSpace.neg PUnit.{u + 1} (Spec (.of k)) := by
  have ht : ν (endUniformizer k e) = -endUniformizer k e := hνt
  rw [endTraitToChart, Category.assoc, specMap_comp_isoSpecPolynomial_inv_comp_neg,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  apply Polynomial.ringHom_ext
  · intro c
    simp [endChartCoordinate, polynomialNeg, hνc]
  · simp [endChartCoordinate, polynomialNeg, ht]

/-- If `ν` fixes the constants and sends `t` to `-t`, and `νF` extends `ν`, then `Spec νF` followed
by the map of a punctured end to the line is that map followed by the negation of the line: the
coordinate `t ^ ε`, `ε = ±1`, is sent to `(-t) ^ ε = -t ^ ε`. -/
theorem specMap_comp_puncturedEndToLine (ν : endRing k →+* endRing k)
    (hνc : ∀ c : k, ν (endConstantHom k c) = endConstantHom k c)
    (hνt : ν (endUniformizer k .zero) = -endUniformizer k .zero)
    (νF : endField k →+* endField k) (hνF : ∀ r : endRing k, νF r = ν r) (e : FourierEnd) :
    Spec.map (CommRingCat.ofHom νF) ≫ puncturedEndToLine k e =
      puncturedEndToLine k e ≫ AffineSpace.neg PUnit.{u + 1} (Spec (.of k)) := by
  have ht' : ν (endUniformizer k e) = -endUniformizer k e := hνt
  have ht : νF ((endUniformizer k e : endRing k) : endField k) =
      -((endUniformizer k e : endRing k) : endField k) := by
    rw [hνF, ht']
    simp
  rw [puncturedEndToLine, Category.assoc, specMap_comp_isoSpecPolynomial_inv_comp_neg,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  apply Polynomial.ringHom_ext
  · intro c
    simp [polynomialNeg, hνF, hνc]
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      polynomialNeg, Polynomial.eval₂_neg, endLineCoordinate, map_zpow₀, ht]
    cases e <;> simp [FourierEnd.coordinateExponent]

end Line

section Plane

variable (k : Type u) [Field k]

/-- The negation `(x, x') ↦ (-x, -x')` of the Fourier plane `A × A'`. -/
def planeNeg : pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) ⟶
    pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) :=
  pullback.lift
    (pullback.fst (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) ≫
      AffineSpace.neg PUnit.{u + 1} (Spec (.of k)))
    (pullback.snd (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) ≫
      AffineSpace.neg PUnit.{u + 1} (Spec (.of k)))
    (by simp only [Category.assoc, AffineSpace.neg_over, pullback.condition])

theorem planeNeg_fst :
    planeNeg k ≫ pullback.fst (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) =
      pullback.fst (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) ≫
        AffineSpace.neg PUnit.{u + 1} (Spec (.of k)) :=
  pullback.lift_fst _ _ _

theorem planeNeg_snd :
    planeNeg k ≫ pullback.snd (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) =
      pullback.snd (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) ≫
        AffineSpace.neg PUnit.{u + 1} (Spec (.of k)) :=
  pullback.lift_snd _ _ _

/-- The negation of the plane fixes the standard pairing `xx'`. -/
theorem planeNeg_appTop_stdPairing :
    (planeNeg k).appTop (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) =
      AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)) := by
  rw [AffineSpace.stdPairing, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, planeNeg_fst,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, planeNeg_snd, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, AffineSpace.neg_appTop_coord, map_neg, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, AffineSpace.neg_appTop_coord, map_neg, neg_mul_neg]

/-- The negation of the plane over `k`. -/
theorem planeNeg_over :
    planeNeg k ≫ pullback.fst (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) ≫
        affineLine k ↘ Spec (.of k) =
      pullback.fst (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) ≫
        affineLine k ↘ Spec (.of k) := by
  rw [← Category.assoc, planeNeg_fst, Category.assoc, AffineSpace.neg_over]

/-- The negation of the plane followed by the pairing `xx'` is the pairing. -/
theorem planeNeg_comp_pairing :
    planeNeg k ≫ AffineSpace.homOfVector
        (pullback.fst (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) ≫
          affineLine k ↘ Spec (.of k))
        (fun _ : PUnit.{u + 1} => AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) =
      AffineSpace.homOfVector
        (pullback.fst (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) ≫
          affineLine k ↘ Spec (.of k))
        (fun _ : PUnit.{u + 1} => AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) := by
  rw [AffineSpace.comp_homOfVector, planeNeg_over]
  congr 1
  funext i
  exact planeNeg_appTop_stdPairing k

/-- A map to the plane whose coordinates are both intertwined by `G` with the negation of the
line is intertwined by `G` with the negation of the plane. -/
theorem comp_planeNeg_of_coordinates {D : Scheme.{u}} (G : D ⟶ D)
    (m : D ⟶ pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)))
    (a b : D ⟶ affineLine k)
    (ha : m ≫ pullback.fst (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) = a)
    (hb : m ≫ pullback.snd (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) = b)
    (ha' : G ≫ a = a ≫ AffineSpace.neg PUnit.{u + 1} (Spec (.of k)))
    (hb' : G ≫ b = b ≫ AffineSpace.neg PUnit.{u + 1} (Spec (.of k))) :
    G ≫ m = m ≫ planeNeg k := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, ha, ha', Category.assoc, planeNeg_fst, reassoc_of% ha]
  · rw [Category.assoc, hb, hb', Category.assoc, planeNeg_snd, reassoc_of% hb]

end Plane

section Phases

variable {k : Type u} [Field k] (ν : endRing k →+* endRing k)
  (hνc : ∀ c : k, ν (endConstantHom k c) = endConstantHom k c)
  (hνt : ν (endUniformizer k .zero) = -endUniformizer k .zero)
  (νF : endField k →+* endField k) (hνF : ∀ r : endRing k, νF r = ν r)

include hνF in
/-- The generic point of an end trait intertwines `Spec νF` and `Spec ν`. -/
theorem puncturedEndToTrait_comp_specMap (e : FourierEnd) :
    puncturedEndToTrait k e ≫ Spec.map (CommRingCat.ofHom ν) =
      Spec.map (CommRingCat.ofHom νF) ≫ puncturedEndToTrait k e := by
  simp only [puncturedEndToTrait, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun r => (hνF r).symm

/-- The lift of `ν × ν` to the open `T × η'` of the phase `(0,∞')`. -/
def zeroInfinityNeg :
    LocalFourierPhase.zeroInfinity.domain k ⟶ LocalFourierPhase.zeroInfinity.domain k :=
  pullback.map (localFourierChart k) (puncturedEndToTrait k .dualInfinity) (localFourierChart k)
    (puncturedEndToTrait k .dualInfinity) (localFourierProductMap k ν hνc)
    (Spec.map (CommRingCat.ofHom νF)) (Spec.map (CommRingCat.ofHom ν))
    (localFourierProductMap_chart k ν hνc).symm (puncturedEndToTrait_comp_specMap ν νF hνF _)

/-- The lift of `ν × ν` to the open `η × T'` of the phase `(∞,0')`. -/
def infinityZeroNeg :
    LocalFourierPhase.infinityZero.domain k ⟶ LocalFourierPhase.infinityZero.domain k :=
  pullback.map (localFourierSource k) (puncturedEndToTrait k .infinity) (localFourierSource k)
    (puncturedEndToTrait k .infinity) (localFourierProductMap k ν hνc)
    (Spec.map (CommRingCat.ofHom νF)) (Spec.map (CommRingCat.ofHom ν))
    (pullback.lift_fst _ _ _).symm (puncturedEndToTrait_comp_specMap ν νF hνF _)

theorem zeroInfinityNeg_fst :
    zeroInfinityNeg ν hνc νF hνF ≫
        pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) =
      pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
        localFourierProductMap k ν hνc :=
  pullback.lift_fst _ _ _

theorem zeroInfinityNeg_snd :
    zeroInfinityNeg ν hνc νF hνF ≫
        pullback.snd (localFourierChart k) (puncturedEndToTrait k .dualInfinity) =
      pullback.snd (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
        Spec.map (CommRingCat.ofHom νF) :=
  pullback.lift_snd _ _ _

theorem infinityZeroNeg_fst :
    infinityZeroNeg ν hνc νF hνF ≫
        pullback.fst (localFourierSource k) (puncturedEndToTrait k .infinity) =
      pullback.fst (localFourierSource k) (puncturedEndToTrait k .infinity) ≫
        localFourierProductMap k ν hνc :=
  pullback.lift_fst _ _ _

theorem infinityZeroNeg_snd :
    infinityZeroNeg ν hνc νF hνF ≫
        pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity) =
      pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity) ≫
        Spec.map (CommRingCat.ofHom νF) :=
  pullback.lift_snd _ _ _

theorem localFourierProductMap_source :
    localFourierProductMap k ν hνc ≫ localFourierSource k =
      localFourierSource k ≫ Spec.map (CommRingCat.ofHom ν) :=
  pullback.lift_fst _ _ _

theorem zeroInfinityNeg_fst_source :
    zeroInfinityNeg ν hνc νF hνF ≫
        pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
          localFourierSource k =
      (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
        localFourierSource k) ≫ Spec.map (CommRingCat.ofHom ν) := by
  rw [reassoc_of% zeroInfinityNeg_fst, localFourierProductMap_source, Category.assoc]

/-- The lift of `ν × ν` to the open `η × η'` of the phase `(∞,∞')`. -/
def infinityInfinityNeg :
    LocalFourierPhase.infinityInfinity.domain k ⟶ LocalFourierPhase.infinityInfinity.domain k :=
  pullback.map
    (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
      localFourierSource k) (puncturedEndToTrait k .infinity)
    (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
      localFourierSource k) (puncturedEndToTrait k .infinity)
    (zeroInfinityNeg ν hνc νF hνF) (Spec.map (CommRingCat.ofHom νF))
    (Spec.map (CommRingCat.ofHom ν)) (zeroInfinityNeg_fst_source ν hνc νF hνF).symm
    (puncturedEndToTrait_comp_specMap ν νF hνF _)

theorem infinityInfinityNeg_fst :
    infinityInfinityNeg ν hνc νF hνF ≫
        pullback.fst (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
          localFourierSource k) (puncturedEndToTrait k .infinity) =
      pullback.fst (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
          localFourierSource k) (puncturedEndToTrait k .infinity) ≫
        zeroInfinityNeg ν hνc νF hνF :=
  pullback.lift_fst _ _ _

theorem infinityInfinityNeg_snd :
    infinityInfinityNeg ν hνc νF hνF ≫
        pullback.snd (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
          localFourierSource k) (puncturedEndToTrait k .infinity) =
      pullback.snd (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
          localFourierSource k) (puncturedEndToTrait k .infinity) ≫
        Spec.map (CommRingCat.ofHom νF) :=
  pullback.lift_snd _ _ _

/-- The lift of `ν × ν` to the open `U_φ` of a phase. -/
def localFourierPhaseNeg : (φ : LocalFourierPhase) → φ.domain k ⟶ φ.domain k
  | .zeroInfinity => zeroInfinityNeg ν hνc νF hνF
  | .infinityZero => infinityZeroNeg ν hνc νF hνF
  | .infinityInfinity => infinityInfinityNeg ν hνc νF hνF

theorem isIso_localFourierPhaseNeg (hν : Function.Bijective ν) (hνF' : Function.Bijective νF)
    (φ : LocalFourierPhase) : IsIso (localFourierPhaseNeg ν hνc νF hνF φ) := by
  have := isIso_spec_map_ofHom_of_bijective ν hν
  have := isIso_spec_map_ofHom_of_bijective νF hνF'
  have := isIso_localFourierProductMap k ν hνc hν
  have h₀ : IsIso (zeroInfinityNeg ν hνc νF hνF) := by
    unfold zeroInfinityNeg
    apply pullback.map_isIso
  cases φ
  · exact h₀
  · unfold localFourierPhaseNeg infinityZeroNeg
    apply pullback.map_isIso
  · unfold localFourierPhaseNeg infinityInfinityNeg
    apply pullback.map_isIso

/-- The lift lies over `ν × ν` along the inclusion `U_φ ↪ T ×_k T'`. -/
theorem localFourierPhaseNeg_inclusion (φ : LocalFourierPhase) :
    localFourierPhaseNeg ν hνc νF hνF φ ≫ φ.inclusion k =
      φ.inclusion k ≫ localFourierProductMap k ν hνc := by
  cases φ
  · exact zeroInfinityNeg_fst ν hνc νF hνF
  · exact infinityZeroNeg_fst ν hνc νF hνF
  · change infinityInfinityNeg ν hνc νF hνF ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      (pullback.fst _ _ ≫ pullback.fst _ _) ≫ localFourierProductMap k ν hνc
    rw [reassoc_of% infinityInfinityNeg_fst, zeroInfinityNeg_fst, Category.assoc]

include hνt in
/-- The lift intertwines the coordinates `U_φ → A × A'` of the phase with the negation of the
plane. -/
theorem localFourierPhaseNeg_planeMap (φ : LocalFourierPhase) :
    localFourierPhaseNeg ν hνc νF hνF φ ≫ φ.planeMap k = φ.planeMap k ≫ planeNeg k := by
  have hT := specMap_comp_endTraitToChart ν hνc hνt
  have hL := specMap_comp_puncturedEndToLine ν hνc hνt νF hνF
  cases φ
  · refine comp_planeNeg_of_coordinates k _ _ _ _ (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) ?_ ?_
    · show zeroInfinityNeg ν hνc νF hνF ≫ _ = _
      rw [reassoc_of% zeroInfinityNeg_fst, reassoc_of% localFourierProductMap_source, hT,
        Category.assoc, Category.assoc]
    · show zeroInfinityNeg ν hνc νF hνF ≫ _ = _
      rw [reassoc_of% zeroInfinityNeg_snd, hL, Category.assoc]
  · refine comp_planeNeg_of_coordinates k _ _ _ _ (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) ?_ ?_
    · show infinityZeroNeg ν hνc νF hνF ≫ _ = _
      rw [reassoc_of% infinityZeroNeg_snd, hL, Category.assoc]
    · show infinityZeroNeg ν hνc νF hνF ≫ _ = _
      rw [reassoc_of% infinityZeroNeg_fst, reassoc_of% localFourierProductMap_chart, hT,
        Category.assoc, Category.assoc]
  · refine comp_planeNeg_of_coordinates k _ _ _ _ (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) ?_ ?_
    · show infinityInfinityNeg ν hνc νF hνF ≫ _ = _
      rw [reassoc_of% infinityInfinityNeg_snd, hL, Category.assoc]
    · show infinityInfinityNeg ν hνc νF hνF ≫ _ = _
      rw [reassoc_of% infinityInfinityNeg_fst, reassoc_of% zeroInfinityNeg_snd, hL,
        Category.assoc, Category.assoc]

end Phases

section Kernel

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- **Invariance of `Lψ(xx')` under `(x, x') ↦ (-x, -x')`.** The pullback of the arithmetic
Fourier kernel along the negation of the plane is isomorphic to the kernel, as the negation fixes
the pairing. -/
theorem nonempty_arithmeticFourierKernel_planeNeg :
    Nonempty (L((planeNeg k)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj ≅
      (arithmeticFourierKernel k ℓ ψ).obj) := by
  let : (pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k))).Over
      (Spec (.of k)) :=
    ⟨pullback.fst _ _ ≫ affineLine k ↘ Spec (.of k)⟩
  have : (planeNeg k).IsOver (Spec (.of k)) := ⟨planeNeg_over k⟩
  obtain ⟨e⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback Λ k (planeNeg k)
    (condensedFourierCharacter k ℓ ψ) (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)))
  rw [planeNeg_appTop_stdPairing] at e
  exact ⟨e⟩

/-- **Transport of a local kernel along a lift of an automorphism of the product.** Let `P` be an
automorphism of `T ×_k T'` lying over an automorphism `a` of the source trait itself
(`P ≫ localFourierSource k = localFourierSource k ≫ a`), `b` an automorphism of the punctured
source trait over `a`, and `G` an automorphism of the open `U_φ` over `P` whose composite with the
coordinates of the phase is the composite of the coordinates with an endomorphism `N` of the
plane fixing `Lψ(xx')`. Then the pullback along `P` of the local kernel of `φ` is naturally
isomorphic to the local kernel of the pullback along `b`. -/
theorem nonempty_localFourierKernel_iso (φ : LocalFourierPhase)
    (P : localFourierProduct k ⟶ localFourierProduct k)
    (a : Spec (.of (endRing k)) ⟶ Spec (.of (endRing k)))
    (b : puncturedEnd k .zero ⟶ puncturedEnd k .zero) [IsIso a] [IsIso b] [IsIso P]
    (hb : b ≫ puncturedEndToTrait k .zero = puncturedEndToTrait k .zero ≫ a)
    (hP : P ≫ localFourierSource k = localFourierSource k ≫ a)
    (G : φ.domain k ⟶ φ.domain k) [IsIso G]
    (hG : G ≫ φ.inclusion k = φ.inclusion k ≫ P)
    (N : (fourierPlane k).left ⟶ (fourierPlane k).left)
    (hq : G ≫ φ.planeMap k = φ.planeMap k ≫ N)
    (eN : L((N)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj ≅
      (arithmeticFourierKernel k ℓ ψ).obj) :
    Nonempty (localFourierKernel ℓ ψ φ ⋙ L((P)^*⟦Λ⟧) ≅
      L((b)^*⟦Λ⟧) ⋙ localFourierKernel ℓ ψ φ) := by
  have sq₀ : IsPullback b (puncturedEndToTrait k .zero) (puncturedEndToTrait k .zero) a :=
    IsPullback.of_horiz_isIso ⟨hb⟩
  have sqG : IsPullback G (φ.inclusion k) (φ.inclusion k) P := IsPullback.of_horiz_isIso ⟨hG⟩
  have hs : G ≫ φ.inclusion k ≫ localFourierSource k =
      (φ.inclusion k ≫ localFourierSource k) ≫ a := by
    rw [← Category.assoc, hG, Category.assoc, hP, Category.assoc]
  let W := L((φ.planeMap k)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj
  let eW : L((G)^*⟦Λ⟧).obj W ≅ W :=
    ((leftDerivedUpperStarCompOfEq Λ hq).app (arithmeticFourierKernel k ℓ ψ).obj).symm ≪≫
      (leftDerivedUpperStarComp Λ (φ.planeMap k) N).app (arithmeticFourierKernel k ℓ ψ).obj ≪≫
      L((φ.planeMap k)^*⟦Λ⟧).mapIso eN
  let e₁ : L((G)^*⟦Λ⟧) ⋙ D((φ.inclusion k)_!open⟦Λ⟧) ≅
      D((φ.inclusion k)_!open⟦Λ⟧) ⋙ L((P)^*⟦Λ⟧) :=
    CondensedRing.derivedOpenExtensionPullbackIso Λ sqG
  let e₂ : tensorRight W ⋙ L((G)^*⟦Λ⟧) ≅ L((G)^*⟦Λ⟧) ⋙ tensorRight W :=
    (Functor.Monoidal.commTensorRight L((G)^*⟦Λ⟧) W).symm ≪≫
      Functor.isoWhiskerLeft L((G)^*⟦Λ⟧) ((tensoringRight _).mapIso eW)
  let e₃ : L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧) ⋙ L((G)^*⟦Λ⟧) ≅
      L((a)^*⟦Λ⟧) ⋙ L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧) :=
    (leftDerivedUpperStarCompOfEq Λ hs).symm ≪≫
      leftDerivedUpperStarComp Λ (φ.inclusion k ≫ localFourierSource k) a
  let e₄ : L((b)^*⟦Λ⟧) ⋙ D((puncturedEndToTrait k .zero)_!open⟦Λ⟧) ≅
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧) ⋙ L((a)^*⟦Λ⟧) :=
    CondensedRing.derivedOpenExtensionPullbackIso Λ sq₀
  change Nonempty ((D((puncturedEndToTrait k .zero)_!open⟦Λ⟧) ⋙
      L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧) ⋙ tensorRight W ⋙
        D((φ.inclusion k)_!open⟦Λ⟧)) ⋙ L((P)^*⟦Λ⟧) ≅
    L((b)^*⟦Λ⟧) ⋙ D((puncturedEndToTrait k .zero)_!open⟦Λ⟧) ⋙
      L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧) ⋙ tensorRight W ⋙
        D((φ.inclusion k)_!open⟦Λ⟧))
  exact ⟨Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft D((puncturedEndToTrait k .zero)_!open⟦Λ⟧)
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧)
          (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (tensorRight W) e₁.symm ≪≫
            (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₂ _ ≪≫
            Functor.associator _ _ _) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₃ _ ≪≫
        Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₄.symm _ ≪≫
    Functor.associator _ _ _⟩

/-- **The local kernels under `ν × ν`.** Let `ν` be a bijective endomorphism of the end ring
fixing the constants with `ν t = -t`, and `νF` a bijective endomorphism of the end field extending
it. For each phase, the pullback of the local kernel along `ν × ν` is naturally isomorphic to the
local kernel of the pullback along `Spec νF`. -/
theorem nonempty_localFourierKernel_negIso (ν : endRing k →+* endRing k)
    (hνc : ∀ c : k, ν (endConstantHom k c) = endConstantHom k c)
    (hνt : ν (endUniformizer k .zero) = -endUniformizer k .zero) (hν : Function.Bijective ν)
    (νF : endField k →+* endField k) (hνF : ∀ r : endRing k, νF r = ν r)
    (hνF' : Function.Bijective νF) (φ : LocalFourierPhase) :
    Nonempty (localFourierKernel ℓ ψ φ ⋙ L((localFourierProductMap k ν hνc)^*⟦Λ⟧) ≅
      L((Spec.map (CommRingCat.ofHom νF))^*⟦Λ⟧) ⋙ localFourierKernel ℓ ψ φ) := by
  have := isIso_spec_map_ofHom_of_bijective ν hν
  have := isIso_spec_map_ofHom_of_bijective νF hνF'
  have := isIso_localFourierProductMap k ν hνc hν
  have := isIso_localFourierPhaseNeg ν hνc νF hνF hν hνF' φ
  obtain ⟨eN⟩ := nonempty_arithmeticFourierKernel_planeNeg ℓ ψ
  exact nonempty_localFourierKernel_iso ℓ ψ φ (localFourierProductMap k ν hνc)
    (Spec.map (CommRingCat.ofHom ν)) (Spec.map (CommRingCat.ofHom νF))
    (puncturedEndToTrait_comp_specMap ν νF hνF _).symm (localFourierProductMap_source ν hνc)
    (localFourierPhaseNeg ν hνc νF hνF φ) (localFourierPhaseNeg_inclusion ν hνc νF hνF φ)
    (planeNeg k) (localFourierPhaseNeg_planeMap ν hνc hνt νF hνF φ) eN

end Kernel

end Langlands.Henniart.Laumon
