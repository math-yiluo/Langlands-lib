import Langlands.Geometry.Building.UnramifiedRootFieldFiltrationLie
import Langlands.GroupScheme.Rational.RootPointLieCoordinates

/-! # The tangent lattice of a vector root group -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

section VectorRoot

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (i : S.toGrp ⟶ G) (hS : IsSplitTorus S.toGrp) {a : characterLattice S}
    (ha : a ≠ 0) (hhigh : HasNoHigherRoots i a)

/-- The intrinsic point-to-Lie homomorphism of a relative root with no higher roots,
viewed as taking values in the ambient generic Lie algebra over the coefficient ring. -/
def vectorRootPointLie (R : Type u) [CommRing R] [Algebra R k] :
    Additive (rootGroupPoints i a) →+ GenericLie R G :=
  ((GenericLie.equiv R G).symm.toAddMonoidHom.comp
    (weightSpace i a).subtype.toAddMonoidHom).comp
    (rootPointLieEquiv hS i ha hhigh).toAddMonoidHom

@[simp] theorem equiv_vectorRootPointLie (R : Type u) [CommRing R] [Algebra R k]
    (g : rootGroupPoints i a) :
    GenericLie.equiv R G (vectorRootPointLie i hS ha hhigh R (Additive.ofMul g)) =
      (rootPointLieEquiv hS i ha hhigh (Additive.ofMul g)).val :=
  (GenericLie.equiv R G).apply_symm_apply _

variable {U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom U.X.hom]
    {j : U ⟶ G} (hj : (subgroup i a).IsRepresentedBy j)
    {n : ℕ} {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U.X) ≃* Multiplicative (Fin n → Γ(T.left, ⊤))}
    (he : IsWeightVectorCoordinates (subgroupAction i a j hj) a e)

include he in
/-- When the integral points of a smooth root group model form a coordinate lattice, the
image of the Lie lattice along the differential is given by the intrinsic point-to-Lie map
of those points. -/
theorem mem_map_lieLattice_iff_vectorRootPointLie_of_coordinates
    {R : Type u} [CommRing R] [IsDomain R] [Algebra R k] [IsFractionRing R k]
    (hext : IntegralModel.HasSmoothHomExtension (R := R) (L := k))
    (N : IntegralModel R k U) (hN : N.IsSmooth)
    (C : (Matrix (Fin n) (Fin n) k)ˣ)
    (hC : ∀ g : rationalPoints U, g ∈ N.integralPoints ↔
      ∃ c : Fin n → R, rationalCoordinateVector e g =
        (C : Matrix (Fin n) (Fin n) k) *ᵥ (algebraMap R k ∘ c))
    (X : GenericLie R G) :
    X ∈ N.lieLattice.map (GenericLie.map R j) ↔
      ∃ g ∈ N.integralPoints, vectorRootPointLie i hS ha hhigh R
        (Additive.ofMul (hj.pointsEquiv _ g)) = X := by
  let Q : IntegralModel R k U := IntegralModel.coordinateLatticeModel he.1 C
  have heqpts : N.integralPoints = Q.integralPoints := by
    ext g
    rw [hC, IntegralModel.coordinateLatticeModel_mem_integralPoints]
  have heqLie := IntegralModel.lieLattice_eq_of_integralPoints_eq hext hN
    (IntegralModel.coordinateLatticeModel_isSmooth he.1 C) heqpts
  let Λ : GenericLie R U ≃ₗ[k] (Fin n → k) :=
    (GenericLie.equiv R U).trans (vectorLieCoordinates e he.1 (CommAlgCat.of k k))
  let τ : rationalPoints U → GenericLie R U := fun g =>
    (GenericLie.equiv R U).symm ((representedRootLieEquiv hS i ha hhigh hj).symm
      (rootPointLieEquiv hS i ha hhigh (Additive.ofMul (hj.pointsEquiv _ g))))
  have hτ : ∀ g, Λ (τ g) = rationalCoordinateVector e g := fun g => by
    simp only [Λ, τ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact vectorLieCoordinates_representedRootLieEquiv_symm_rootPointLieEquiv hS i ha hhigh hj he g
  have hmap : ∀ g, GenericLie.map R j (τ g) =
      vectorRootPointLie i hS ha hhigh R (Additive.ofMul (hj.pointsEquiv _ g)) := by
    intro g
    apply (GenericLie.equiv R G).injective
    rw [equiv_vectorRootPointLie, GenericLie.map_apply, LinearEquiv.apply_symm_apply]
    rw [← representedRootLieEquiv_coe hS i ha hhigh hj,
      show GenericLie.equiv R U (τ g) = _ from (GenericLie.equiv R U).apply_symm_apply _,
      LinearEquiv.apply_symm_apply]
  have hmem : ∀ g, τ g ∈ N.lieLattice ↔ g ∈ N.integralPoints := by
    intro g
    rw [heqLie, hC, IntegralModel.coordinateLatticeModel_mem_lieLattice, ← hτ g]
    rfl
  have hsurj : Function.Surjective τ := by
    intro Y
    obtain ⟨g, hg⟩ := exists_rationalCoordinateVector_eq e (Λ Y)
    exact ⟨g, Λ.injective ((hτ g).trans hg)⟩
  constructor
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨g, rfl⟩ := hsurj Y
    exact ⟨g, (hmem g).mp hY, hmap g |>.symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨τ g, (hmem g).mpr hg, hmap g⟩

end VectorRoot

/-- The depth filtration of a relative root without higher roots in a quasi-split group
has a full lattice of point coordinates over the Henselian discrete valuation ring. -/
theorem exists_vectorRootCoordinateLattice
    {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (hG : IsConnectedReductive G) (hQS : IsQuasiSplit G) (i : S.toGrp ⟶ G)
    [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (a : relativeRoots i)
    (ha : HasNoHigherRoots i a) {U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom U.X.hom]
    {j : U ⟶ G} (hj : (subgroup i a.val).IsRepresentedBy j)
    {n : ℕ} {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U.X) ≃* Multiplicative (Fin n → Γ(T.left, ⊤))}
    (he : IsWeightVectorCoordinates (subgroupAction i a.val j hj) a.val e)
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (D : KPApartmentData i (IntegerValuation.order v))
    (Z : CentralizerDatum i) (hD : IntegerValuation.IsOmegaCompatible v D Z)
    (x : D.Apartment) (t : ℝ) :
    ∃ C : (Matrix (Fin n) (Fin n) k)ˣ, ∀ g : rationalPoints U,
      rationalPoints.map j g ∈ D.filtration x a.val t ↔
        ∃ c : Fin n → v.valuationSubring, rationalCoordinateVector e g =
          (C : Matrix (Fin n) (Fin n) k) *ᵥ (algebraMap v.valuationSubring k ∘ c) := by
  let hS := hi.1.1
  obtain ⟨E, _, _, _, _, L, c, hc⟩ :=
    quasiSplit_exists_rootPointLieEquiv_filtration_iff hG hQS i hi v hv hH D Z hD x a ha
  let Δ := FieldTheory.henselianSeparableDepthLattice v hH E (t - c)
  let Φ : E ≃ₗ[k] (Fin n → k) := L.trans
    ((representedRootLieEquiv hS i a.property.1 ha hj).symm.trans
      (vectorLieCoordinates e he.1 (CommAlgCat.of k k)))
  let Λ := Δ.map (Φ.toLinearMap.restrictScalars v.valuationSubring)
  let : IsDiscreteValuationRing v.valuationSubring :=
    FieldTheory.integerValuationSubring_isDiscreteValuationRing v hv
  have : Submodule.IsLattice k Λ := by
    refine ⟨?_, ?_⟩
    · have h := FieldTheory.henselianSeparableDepthLattice_finite v hH E hv (t - c)
      exact (Module.Finite.iff_fg.mp h).map _
    · rw [show (Λ : Set (Fin n → k)) = Φ.toLinearMap '' (Δ : Set E) from rfl,
        Submodule.span_image]
      rw [FieldTheory.henselianSeparableDepthLattice_span v hH E hv (t - c),
        Submodule.map_top, LinearMap.range_eq_top.mpr Φ.surjective]
  obtain ⟨C, hC⟩ := IntegralModel.exists_matrix_of_isLattice Λ
  refine ⟨C, fun g => ?_⟩
  rw [← hC]
  let u := hj.pointsEquiv (Over.mk (𝟙 _)) g
  have hcoord : rationalCoordinateVector e g =
      Φ (L.symm (rootPointLieEquiv hS i a.property.1 ha (Additive.ofMul u))) := by
    dsimp only [Φ, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply]
    exact (vectorLieCoordinates_representedRootLieEquiv_symm_rootPointLieEquiv
      hS i a.property.1 ha hj he g).symm
  change (u : rationalPoints G) ∈ _ ↔ _
  rw [hc t u, hcoord]
  constructor
  · exact fun hz => Submodule.mem_map_of_mem hz
  · rintro ⟨z, hz, heq⟩
    exact Φ.injective heq ▸ hz

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "𝒪" => fixedFieldIntegers F

/-- In weight coordinates on a root group without higher roots over the maximal
unramified field, the depth filtration is a full lattice over `fixedFieldIntegers F`. -/
theorem exists_vectorRootCoordinateLattice
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    (B : BuildingData F H) (a : relativeRoots B.i)
    (ha : HasNoHigherRoots B.i a.val)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom]
    {j : U ⟶ H} (hj : (subgroup B.i a.val).IsRepresentedBy j)
    {n : ℕ} {e : ∀ T : Over (Spec (CommRingCat.of K)),
      (T ⟶ U.X) ≃* Multiplicative (Fin n → Γ(T.left, ⊤))}
    (he : IsWeightVectorCoordinates (subgroupAction B.i a.val j hj) a.val e)
    (x : B.Apartment) (t : ℝ) :
    ∃ C : (Matrix (Fin n) (Fin n) K)ˣ, ∀ g : rationalPoints U,
      rationalPoints.map j g ∈ B.filtration x a.val t ↔
        ∃ c : Fin n → 𝒪, rationalCoordinateVector e g =
          (C : Matrix (Fin n) (Fin n) K) *ᵥ (algebraMap 𝒪 K ∘ c) := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨C, hC⟩ := Building.exists_vectorRootCoordinateLattice B.isConnectedReductive
    (MaximalUnramified.isQuasiSplit F B.isConnectedReductive) B.i B.isMaximalSplitTorus
    a ha hj he (MaximalUnramified.valuation F) (MaximalUnramified.valuation_surjective F)
    (MaximalUnramified.valuationSubring_isHenselian F) B.apartment B.centralizer
    B.isOmegaCompatible x t
  refine ⟨C, fun g => (hC g).trans ?_⟩
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨MaximalUnramified.integersEquiv F ∘ d, hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨(MaximalUnramified.integersEquiv F).symm ∘ d, hd⟩

end MaximalUnramified.BuildingData

end Langlands.Geometry.Building
