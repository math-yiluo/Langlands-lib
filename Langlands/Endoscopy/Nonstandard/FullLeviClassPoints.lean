import Langlands.Endoscopy.Weighted.SplittingFieldChart
import Langlands.Endoscopy.Weighted.DiagramLieCoverTorus
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Endoscopy.Weighted.ToralChartVector
import Langlands.Endoscopy.Nonstandard.FullLeviLocal
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof

/-! # Class points at the full Levi subset

Conjugacy of rational Lie vectors over an extension field is an equivalence relation that does
not depend on the choice of the algebraically closed field. With the identity embedding, the class
points of a rational vector represent the rational orbits of all rational vectors conjugate to it
exactly once. In particular they represent the rational orbits in a regular stable toral class.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MulAction
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.FullLevi

section Conjugacy

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

theorem lieKernelMapLinear_ofId {K₁ K₂ : Type} [Field K₁] [Algebra F K₁] [Field K₂]
    [Algebra F K₂] (ψ : K₁ →ₐ[F] K₂) (V : Additive (lieKernel G F)) :
    lieKernelMapLinear G ψ (lieKernelMapLinear G (Algebra.ofId F K₁) V) =
      lieKernelMapLinear G (Algebra.ofId F K₂) V := by
  have h : ψ.comp (Algebra.ofId F K₁) = Algebra.ofId F K₂ := AlgHom.ext fun x => ψ.commutes x
  exact (congrArg Additive.ofMul (lieKernelMap_comp G (Algebra.ofId F K₁) ψ V.toMul)).symm.trans
    (congrArg (fun a : F →ₐ[F] K₂ => lieKernelMapLinear G a V) h)

/-- Conjugacy over a field passes to any extension of it. -/
theorem lieConjugateOver_map {K₁ K₂ : Type} [Field K₁] [Algebra F K₁] [Field K₂] [Algebra F K₂]
    (ψ : K₁ →ₐ[F] K₂) {Y Y' : Additive (lieKernel G F)} (h : LieConjugateOver K₁ Y Y') :
    LieConjugateOver K₂ Y Y' := by
  obtain ⟨g, hg⟩ := h
  refine ⟨Lie.affineMap G ψ g, ?_⟩
  have h' := congrArg (lieKernelMapLinear G ψ) hg
  rwa [adjoint_naturality, lieKernelMapLinear_ofId, lieKernelMapLinear_ofId] at h'

variable {K : Type} [Field K] [Algebra F K]

theorem lieConjugateOver_symm {Y Y' : Additive (lieKernel G F)} (h : LieConjugateOver K Y Y') :
    LieConjugateOver K Y' Y := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [← hg, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem lieConjugateOver_trans {Y Y' Y'' : Additive (lieKernel G F)}
    (h₁ : LieConjugateOver K Y Y') (h₂ : LieConjugateOver K Y' Y'') :
    LieConjugateOver K Y Y'' := by
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨g', hg'⟩ := h₂
  refine ⟨g' * g, ?_⟩
  rw [map_mul, Module.End.mul_apply, hg, hg']

/-- Two rational vectors in one stable toral class are conjugate over the field of the pinning. -/
theorem lieConjugateOver_of_mem (d : GaloisPinningData F K G)
    (X : ToralPoint (LocalDuality.pinningDatum d) K) {Y Y' : Additive (lieKernel G F)}
    (hY : Y ∈ stableToralClass d X) (hY' : Y' ∈ stableToralClass d X) :
    LieConjugateOver K Y Y' := by
  obtain ⟨g, hg⟩ := (DiagramLieCoverTorus.mem_iff_vec d X Y).mp hY
  obtain ⟨g', hg'⟩ := (DiagramLieCoverTorus.mem_iff_vec d X Y').mp hY'
  refine ⟨g'⁻¹ * g, ?_⟩
  rw [map_mul, Module.End.mul_apply, hg, ← hg', ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Module.End.one_apply]

/-- A regular stable toral class with a rational point consists of the rational vectors
conjugate to a given vector over a second field isomorphic to the field of the pinning,
provided that vector is conjugate over the second field to a point of the class. -/
theorem stableToralClass_eq [CharZero F] [IsAlgClosure F K] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F K G) (X : ToralPoint (LocalDuality.pinningDatum d) K)
    (hreg : ToralRegular X) {Ω : Type} [Field Ω] [Algebra F Ω] (φ : Ω ≃ₐ[F] K)
    {Y₀ y : Additive (lieKernel G F)} (hY₀ : Y₀ ∈ stableToralClass d X)
    (hy : LieConjugateOver Ω y Y₀) :
    stableToralClass d X = {Y' | LieConjugateOver Ω y Y'} := by
  ext Y'
  rw [((stableToralClassRational d X hreg).2.2 Y₀ hY₀).1 Y']
  constructor
  · intro h
    exact lieConjugateOver_trans hy (lieConjugateOver_map φ.symm.toAlgHom h)
  · intro h
    exact lieConjugateOver_map φ.toAlgHom (lieConjugateOver_trans (lieConjugateOver_symm hy) h)

end Conjugacy

section Points

open GeometricLie StableOrbit
open scoped RationalLie GeometricLie

variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

omit [IsGalois F K] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem targetMapLinear_id (x : RationalLie.Space G) : Lie.targetMapLinear (𝟙 G) F x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Category.comp_id _

omit [IsAffine G.X.left] in
theorem point_id (x : RationalLie.Space G) (A : LieClassPoints (Points K G) (extend K G x))
    (c : RationalClasses (Points K G) (extend K G x)) :
    point K G (𝟙 G) x A c = endpoint K G x (A.repr c) := by
  rw [point_eq, targetMapLinear_id]

/-- With the identity embedding, the class points of a rational vector represent the rational
orbits of all rational vectors conjugate to it over `K`, each exactly once. -/
theorem representatives_point (x : RationalLie.Space G)
    (A : LieClassPoints (Points K G) (extend K G x)) :
    LieOrbitRepresentatives (rationalPoints G) {y | LieConjugateOver K x y}
      (point K G (𝟙 G) x A) := by
  refine ⟨fun c => ?_, fun y hy => ?_, fun c c' h => ?_⟩
  · rw [point_id]
    exact ⟨(A.repr c).val, (extend_endpoint K G x (A.repr c)).symm⟩
  · obtain ⟨g, hg⟩ := hy
    have hfix : g • (extend K G x).val ∈ fixedPoints (K ≃ₐ[F] K) (Additive (lieKernel G K)) := by
      change adjoint G K g (extend K G x).val ∈ _
      rw [show adjoint G K g (extend K G x).val = (extend K G y).val from hg]
      exact (extend K G y).property
    let t : Transporter (Points K G) (extend K G x) := ⟨g, hfix⟩
    refine ⟨rationalClass _ _ t, ?_⟩
    obtain ⟨m, hm⟩ := (rationalClass_eq_iff K G x (A.repr (rationalClass _ _ t)) t).mp
      (A.class_repr _)
    have he : endpoint K G x t = y := (Equiv.symm_apply_eq _).mpr (Subtype.ext hg)
    rw [point_id, ← hm, he]
    exact ⟨m⁻¹, inv_smul_smul m y⟩
  · obtain ⟨m, hm⟩ := h
    rw [point_id, point_id] at hm
    have hc := (rationalClass_eq_iff K G x (A.repr c') (A.repr c)).mpr ⟨m, hm⟩
    rw [A.class_repr, A.class_repr] at hc
    exact hc.symm

end Points

section SepChart

open SplittingFieldLift Nonstandard Langlands.Ngo.Nonstandard GeometricLie

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (φ : SeparableClosure F ≃ₐ[F] K) (P : GaloisPinningData F K G)
  [IsAffineHom P.torus.toGrp.X.hom]

local notation "Ω" => SeparableClosure F

/-- A rational vector moved over the separable closure onto the chart vector of the moved values
of a toral point lies in the stable toral class of the lifted pinning at those values. -/
theorem mem_stableToralClass_sep_of_chart {g : Lie.AffinePoints G Ω}
    {V : Additive (lieKernel G F)} {U : ToralPoint (LocalDuality.pinningDatum P) K}
    (h : adjoint G Ω g (lieKernelMapLinear G (Algebra.ofId F Ω) V) =
      toralCoordinate.chartVector (T := P.torus) P.inclusion (sepPin φ P).isSplitTorus
        (sepDatum φ P).weightEquiv (sepValues φ P U)) :
    V ∈ stableToralClass (sepPin φ P) (sepToral φ P U) := by
  refine ⟨sepTangent φ P U, fun ψ => ?_, g, ?_⟩
  · obtain ⟨χ, rfl⟩ := (sepDatum φ P).weightEquiv.surjective ψ
    have hc := toralCoordinate.lift_apply (T := P.torus) (sepPin φ P).isSplitTorus
      (sepDatum φ P).weightEquiv (sepValues φ P U) χ
    rw [toralCoordinate_eq] at hc
    exact hc.trans (congrArg (sepValues φ P U)
      ((sepDatum φ P).weightEquiv.symm_apply_apply χ)).symm
  · exact h.trans (congrArg Additive.ofMul (sepTangent_target φ P U).symm)

/-- A point of a stable toral class over `K` lies in the stable toral class of the lifted pinning
at the moved values. -/
theorem mem_stableToralClass_sep_of_mem {U : ToralPoint (LocalDuality.pinningDatum P) K}
    {V : Additive (lieKernel G F)} (hV : V ∈ stableToralClass P U) :
    V ∈ stableToralClass (sepPin φ P) (sepToral φ P U) := by
  obtain ⟨g, hg⟩ := (DiagramLieCoverTorus.mem_iff_vec P U V).mp hV
  exact mem_stableToralClass_sep φ P hg

end SepChart

section FamilyPoints

open SplittingFieldLift Nonstandard Langlands.Ngo.Nonstandard GeometricLie
open Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization
open scoped ValuativeRel RationalLie GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] {Γ : Type} [Group Γ] [Finite Γ]

local notation "Ω" => SeparableClosure F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The weights of the Levi coordinates, pulled back along the identification of tori, are
those of the lifted pinning. -/
theorem weight_trans_chartPullback {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (φ : Ω ≃ₐ[F] K) (P : GaloisPinningData F K G)
    (Q : GaloisPinningData F Ω G)
    (E : RootPairing.Equiv (LocalDuality.pinningDatum P).datum Q.toSplitPinning.rootDatum)
    (t : (sepPin φ P).toSplitPinning.torus ≅ Q.toSplitPinning.torus)
    (ht : ∀ χ, E.weightMap χ = characterLattice.congr t ((sepDatum φ P).weightMap χ)) :
    (leviCoordinates Q.toSplitPinning E).weight.trans (chartPullback t) =
      (sepDatum φ P).weightEquiv := by
  ext χ : 1
  change t.hom ≫ E.weightMap χ = _
  rw [ht χ]
  change t.hom ≫ t.inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
  rfl

/-- **The representative lies in the transported stable class.** For the local Levi datum at the
full Levi subset built from a pinning `Q` over the separable closure, a point `g` conjugating the
torus of the lifted pinning of `A` onto that of `Q` and Levi coordinates compatible with the
induced identification of characters, the representative of a regular parameter containing the
moved values of `X` lies in the stable toral class of the lifted pinning at those values. -/
theorem y_mem_stableToralClass [CharZero F] (A : DiagramPinned F K) {π : UnramifiedQuotient F Γ}
    {σ : Γ →* A.datum.datum.Aut} (hG : IsConnectedReductive A.group)
    (B : IntegralModel ↥𝒪[F] F A.group) (hB : IsReductive B.group)
    (charts : LocalParabolics B (𝟙 A.group)) (Q : GaloisPinningData F Ω A.group)
    [IsAffineHom Q.torus.toGrp.X.hom]
    (E : RootPairing.Equiv A.datum.datum Q.toSplitPinning.rootDatum)
    (hQ : RationalKostant.Compatible π σ Q (leviCoordinates Q.toSplitPinning E))
    (φ : Ω ≃ₐ[F] K)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of Ω))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F Ω)).obj A.group).X)
    (t : (sepPin φ A.pin).toSplitPinning.torus ≅ Q.toSplitPinning.torus)
    (hg : (sepPin φ A.pin).toSplitPinning.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F Ω)).obj A.group).innerIso g).hom =
      CommGroupScheme.groupHom t.hom ≫ Q.toSplitPinning.inclusion)
    (ht : ∀ χ, E.weightMap χ = characterLattice.congr t ((sepDatum φ A.pin).weightMap χ))
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A.datum}
    (U : LocalLieFamily (localLevi A hG B hB charts Q E hQ) e)
    (b : RegularParameter π σ Set.univ) (X : ToralPoint A.datum K)
    (hx : toralOrbit Set.univ (pointTransport φ X) = b.val) :
    U.y b ∈ stableToralClass (sepPin φ A.pin) (sepToral φ A.pin X) := by
  have hT : IsTorus A.pin.torus.toGrp := ⟨K, inferInstance, inferInstance, A.pin.isSplitTorus⟩
  have : IsAffineHom A.pin.torus.toGrp.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨z, hz, -, -, -, -, -, -, g₁, hg₁, -⟩ := U.represents b (pointTransport φ X) hx
  have hd : (localLevi A hG B hB charts Q E hQ).Diagonalizes (U.y b) (pointTransport φ X) g₁ :=
    ⟨z.ξ, hz ▸ z.tangent, hg₁⟩
  have h₁ := LocalLevi.diagonalizes_iff.mp hd
  let m : Points Ω A.group :=
    Lie.affineBaseChangeEquiv F Ω A.group Ω (AffineWeil.sectionsCoeffEquiv Ω _ g)
  have hm : sectionOver Ω m = g := by
    simp only [sectionOver, m, MulEquiv.symm_apply_apply]
  have hc : ConjugatesTori Ω A.pin.inclusion Q.inclusion m t := by
    unfold ConjugatesTori
    rw [hm]
    exact hg.symm
  have hA := ConjugatesTori.adjoint_chartVector hc (sepPin φ A.pin).isSplitTorus Q.isSplitTorus
    (leviCoordinates Q.toSplitPinning E).weight (pointTransport φ X)
  rw [weight_trans_chartPullback φ A.pin Q E t ht] at hA
  let g₂ : Points Ω A.group := g₁
  let y : RationalLie.Space A.group := U.y b
  have h₂ : adjoint A.group Ω g₂ (extend Ω A.group y).val =
      toralCoordinate.chartVector (T := Q.torus) Q.inclusion Q.isSplitTorus
        (leviCoordinates Q.toSplitPinning E).weight (pointTransport φ X) := h₁
  refine mem_stableToralClass_sep_of_chart φ A.pin (g := m⁻¹ * g₂) (V := y) ?_
  change adjoint A.group Ω (m⁻¹ * g₂) (extend Ω A.group y).val = _
  rw [map_mul, Module.End.mul_apply, h₂, ← hA, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, Module.End.one_apply]
  rfl

/-- **The class points of the family represent the stable class.** In the setting of
`y_mem_stableToralClass`, if the stable toral class of `A` at `X` has a rational point, then the
class points of the representative at the full Levi subset meet each rational orbit in this stable
class exactly once. -/
theorem representatives_family [CharZero F] [IsAlgClosure F K] (A : DiagramPinned F K)
    {π : UnramifiedQuotient F Γ}
    {σ : Γ →* A.datum.datum.Aut} (hG : IsConnectedReductive A.group)
    (B : IntegralModel ↥𝒪[F] F A.group) (hB : IsReductive B.group)
    (charts : LocalParabolics B (𝟙 A.group)) (Q : GaloisPinningData F Ω A.group)
    [IsAffineHom Q.torus.toGrp.X.hom]
    (E : RootPairing.Equiv A.datum.datum Q.toSplitPinning.rootDatum)
    (hQ : RationalKostant.Compatible π σ Q (leviCoordinates Q.toSplitPinning E))
    (φ : Ω ≃ₐ[F] K)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of Ω))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F Ω)).obj A.group).X)
    (t : (sepPin φ A.pin).toSplitPinning.torus ≅ Q.toSplitPinning.torus)
    (hg : (sepPin φ A.pin).toSplitPinning.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F Ω)).obj A.group).innerIso g).hom =
      CommGroupScheme.groupHom t.hom ≫ Q.toSplitPinning.inclusion)
    (ht : ∀ χ, E.weightMap χ = characterLattice.congr t ((sepDatum φ A.pin).weightMap χ))
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A.datum}
    (U : LocalLieFamily (localLevi A hG B hB charts Q E hQ) e)
    (b : RegularParameter π σ Set.univ) (X : ToralPoint A.datum K)
    (hx : toralOrbit Set.univ (pointTransport φ X) = b.val)
    (hne : (stableToralClass A.pin X).Nonempty) :
    LieOrbitRepresentatives (rationalPoints A.group) (stableToralClass A.pin X)
      (GeometricLie.point Ω (localLevi A hG B hB charts Q E hQ).M
        (localLevi A hG B hB charts Q E hQ).i (U.y b) (U.orbit b).A) := by
  have hT : IsTorus A.pin.torus.toGrp := ⟨K, inferInstance, inferInstance, A.pin.isSplitTorus⟩
  have : IsAffineHom A.pin.torus.toGrp.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨Y₀, hY₀⟩ := hne
  have hy : LieConjugateOver Ω (U.y b) Y₀ :=
    lieConjugateOver_of_mem (sepPin φ A.pin) (sepToral φ A.pin X)
      (y_mem_stableToralClass A hG B hB charts Q E hQ φ g t hg ht U b X hx)
      (mem_stableToralClass_sep_of_mem φ A.pin hY₀)
  have hreg : ToralRegular X := by
    intro i h
    refine toralRegular_of_toralOrbit b hx i ?_
    change φ.symm (X _) = 0
    rw [h, map_zero]
  rw [stableToralClass_eq A.pin X hreg φ hY₀ hy]
  exact representatives_point (K := Ω) (G := A.group) (U.y b) (U.orbit b).A

end FamilyPoints

end Langlands.Endoscopy.Weighted.FullLevi
