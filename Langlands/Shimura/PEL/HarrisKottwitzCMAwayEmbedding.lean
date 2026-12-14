import Langlands.Shimura.PEL.HarrisKottwitzTraitCMField

/-! # Conjugation on the away realizations of the CM Frobenius field -/

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple IntegralRepresentation
open KottwitzUnramified Global.PrimeToFiniteAdeleCoordinates IsLocalRing

section Realization
variable {E K S : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Field S] [NumberField S] [IsCMField S] [Algebra K S]

omit [NumberField E] in
theorem frobeniusConj_center (E : Type) [Field E] [IsTotallyReal E]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] (k : K) :
    IsCMField.complexConj S (algebraMap K S k) = algebraMap K S (cmConjugation E K k) := by
  let φ : S →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  exact (embedding_cmConjugation E K (φ.comp (algebraMap K S)) k).symm

omit [NumberField E] in
/-- In a realization fixing the center, the similitude equation on the generating
unit forces compatibility with conjugation on the entire field. -/
theorem WeilGenerator.map_complexConj {R B : Type} [CommRing R] [Ring B]
    [Algebra R B] [Algebra ℚ B] (g : WeilGenerator K S) (i : S →+* B)
    (τ : AlgebraInvolution R B) (x : Bˣ) (hx : i g.gen = (x : B))
    (hc : ∀ k : K, i (algebraMap K S (cmConjugation E K k)) = τ (i (algebraMap K S k)))
    (hn : (x : B) * τ x = algebraMap ℚ B (g.multiplier : ℚ)) (s : S) :
    i (IsCMField.complexConj S s) = τ (i s) := by
  have hs : s ∈ Algebra.adjoin K {g.gen} := by rw [g.adjoin]; trivial
  induction hs using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.mp hy, hx]
    apply x.mul_right_inj.mp
    rw [hn, ← hx, ← map_mul, g.gen_mul_complexConj]
    exact i.toRatAlgHom.commutes _
  | algebraMap a => rw [frobeniusConj_center E, hc]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, map_add, τ.apply_add]
  | mul y z _ _ hy hz =>
    rw [map_mul, map_mul, hy, hz, mul_comm y z, map_mul, τ.apply_mul]

end Realization

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U : TameLevel D p}
    {g : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {RW : IntegralRepresentation Dat P hAway compatibility
      (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹))}
    {m : ℕ} {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW
      (CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹))
      (CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹))
      (traitGeometricFrobenius v m) y)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (.of (LocalResidueClosure v.1))))

variable
    (η : t.representative.tuple.AwayFrame hAway compatibility (traitAwayPoint v))
    (hη : t.representative.level.orbit (traitAwayPoint v) =
      TameOrbit.mk _ (fun x => η.1 x))

local notation "κ" => LocalResidueClosure v.1
local notation "X₀" => t.representative.tuple
local notation "λ₀" => homPToHom0 p (X₀).abelian ((X₀).dualWitness.dual P) (X₀).polarization
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

local notation "Sπ" => traitFrobeniusAlgebra t
variable (cp : PlaceCharts K A (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : f (t.traitFramedFrobenius η hη) ≠ 0)

local notation "Tπ" => traitCMFrobeniusField t η hη cp hdiv q₀ hq cq wq f hs hf
local notation "σ" => D.toSecondKindInvolution.rationalInvolution
local notation "δ" => t.traitFramedFrobenius η hη
private local instance (priority := 2000) (r : Global.FinitePlace ℚ) : Algebra ℚ (FiniteCompletion ℚ r) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ r


/-- The embedding given by a frame intertwines conjugation and the involution
on the image of the global field in each retained completion. -/
theorem traitFrobeniusCenterMap_conj (u : PrimeToFinitePlace p) (s : (Tπ).carrier) :
    (traitFrobeniusCenterMap t η u).hom (1 ⊗ₜ[ℚ] (show (Sπ).carrier from IsCMField.complexConj (Tπ).carrier s)) =
      ((σ).baseChange (FiniteCompletion ℚ u.1)) ((traitFrobeniusCenterMap t η u).hom
        (1 ⊗ₜ[ℚ] (show (Sπ).carrier from s))) := by
  let H := traitFrobeniusCenterMap t η u
  let i : (Sπ).carrier →+* _ := H.hom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  let x := (σ).pointsMap (eval p u) δ
  refine (Tπ).generator.map_complexConj (E := E) i ((σ).baseChange (FiniteCompletion ℚ u.1))
    x.val.1 (traitFrobeniusCenterMap_gen t η hη u) ?_ ?_ s
  · intro k
    change H.hom (1 ⊗ₜ[ℚ] algebraMap K (Sπ).carrier (cmConjugation E K k)) =
      ((σ).baseChange _) (H.hom (1 ⊗ₜ[ℚ] algebraMap K (Sπ).carrier k))
    rw [H.center, H.center, AlgebraInvolution.baseChange_tmul,
      SecondKindInvolution.rationalInvolution_center]
  · rw [(((σ).baseChange _).mem_similitudes_iff _).mp x.property]
    have he : x.val.2 = Units.map (eval p u).toMonoidHom
        (Units.map (algebraMap ℚ (PrimeToFiniteAdeles p)).toMonoidHom t.traitFrobeniusMultiplier) :=
      ((σ).pointsMap_multiplier (eval p u) δ).trans
        (congrArg (Units.map (eval p u).toMonoidHom) (t.traitFramedFrobenius_multiplier η hη))
    rw [he]
    change algebraMap (FiniteCompletion ℚ u.1) _ (eval p u (algebraMap ℚ _
      (t.traitFrobeniusMultiplier : ℚ))) = _
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    rfl

section Restriction
open PlaceTensor
variable {S : Type} [Field S] [NumberField S] [IsCMField S]
  [Algebra K S] [Algebra E S] [IsScalarTower E K S]

/-- Conjugation of the CM field viewed as a linear involution over the totally real base. -/
def frobeniusInvolution (E K S : Type) [Field E] [IsTotallyReal E] [Field K]
    [NumberField K] [IsTotallyComplex K] [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Field S] [NumberField S] [IsCMField S] [Algebra K S] [Algebra E S]
    [IsScalarTower E K S] : AlgebraInvolution E S where
  linear := {
    toFun := IsCMField.complexConj S
    map_add' := map_add _
    map_smul' := fun e s => by
      simp only [RingHom.id_apply, Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply E K S, frobeniusConj_center E, AlgEquiv.commutes] }
  map_one := map_one (IsCMField.complexConj S)
  map_mul := fun a b => (map_mul (IsCMField.complexConj S) a b).trans (mul_comm _ _)
  involutive := IsCMField.complexConj_apply_apply (K := S)

/-- A completed embedding preserving scalars and intertwining involutions. -/
structure CMPlaceEmbedding (E K S A R : Type) [Field E] [Field K] [Ring S] [Ring A]
    [Algebra K S] [Algebra K A] [Algebra E S] [Algebra E A]
    [CommRing R] [Algebra E R] (c : AlgebraInvolution E S) (τ : AlgebraInvolution E A) where
  hom : R ⊗[E] S →ₐ[R] R ⊗[E] A
  injective : Function.Injective hom
  center : ∀ k : K, hom (1 ⊗ₜ[E] algebraMap K S k) = 1 ⊗ₜ[E] algebraMap K A k
  involution : ∀ z, hom (c.baseChange R z) = τ.baseChange R (hom z)

omit [NumberField E] [IsTotallyReal E] [NumberField K] [IsTotallyComplex K]
  [Algebra.IsQuadraticExtension E K] [Algebra K A] [IsScalarTower E K A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] [NumberField S]
  [IsCMField S] [Algebra K S] [IsScalarTower E K S] in
theorem intertwine_of_one_tmul {R : Type} [CommRing R] [Algebra E R]
    (c : AlgebraInvolution E S) (τ : AlgebraInvolution E A)
    (φ : R ⊗[E] S →ₐ[R] R ⊗[E] A)
    (h : ∀ s, φ (1 ⊗ₜ[E] c s) = τ.baseChange R (φ (1 ⊗ₜ[E] s))) (z : R ⊗[E] S) :
    φ (c.baseChange R z) = τ.baseChange R (φ z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r s =>
    have he : r ⊗ₜ[E] s = r • ((1 : R) ⊗ₜ[E] s) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, AlgebraInvolution.apply_smul, AlgebraInvolution.baseChange_tmul, map_smul,
      h, map_smul, AlgebraInvolution.apply_smul]

variable [Algebra ℚ S] [IsScalarTower ℚ K S] [IsScalarTower ℚ E S]
    {r : Global.FinitePlace ℚ} (H : PlaceTensor.CenterMap r K S A)
    (τ : SecondKindInvolution E K A)

/-- Restrict an equivariant rational completion to any factor over the real subfield. -/
def cmPlaceEmbeddingOfCenterMap (hi : Function.Injective H.hom)
    (hc : ∀ s, H.hom (1 ⊗ₜ[ℚ] IsCMField.complexConj S s) =
      τ.rationalInvolution.baseChange (FiniteCompletion ℚ r) (H.hom (1 ⊗ₜ[ℚ] s)))
    (w : FinitePlacesAbove E r) :
    CMPlaceEmbedding E K S A (FiniteCompletion E w.1) (frobeniusInvolution E K S) τ.involution := by
  let H₀ : CenterMap r E S A := {
    hom := H.hom
    center := fun e => by rw [IsScalarTower.algebraMap_apply E K S,
      IsScalarTower.algebraMap_apply E K A, H.center] }
  refine ⟨H₀.localMap w, H₀.localMap_injective w hi, ?_, ?_⟩
  · intro k
    rw [CenterMap.localMap_one_tmul]
    change placeTensorEquiv r A (H.hom (1 ⊗ₜ[ℚ] algebraMap K S k)) w = _
    rw [H.center, placeTensorEquiv_tmul, map_one]
  · apply intertwine_of_one_tmul
    intro s
    rw [CenterMap.localMap_one_tmul, CenterMap.localMap_one_tmul]
    change placeTensorEquiv r A (H.hom (1 ⊗ₜ[ℚ] IsCMField.complexConj S s)) w =
      τ.involution.baseChange _ (placeTensorEquiv r A (H.hom (1 ⊗ₜ[ℚ] s)) w)
    rw [hc]
    generalize H.hom (1 ⊗ₜ[ℚ] s) = z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul b a =>
      rw [AlgebraInvolution.baseChange_tmul, placeTensorEquiv_tmul, placeTensorEquiv_tmul,
        AlgebraInvolution.baseChange_tmul]
      rfl

end Restriction

/-- The algebra structure through the CM center. -/
@[instance_reducible] def CMFrobeniusField.realAlgebra {K : Type} [Field K] {n : ℕ} (T : CMFrobeniusField K n)
    (E : Type) [Field E] [Algebra E K] : Algebra E T.carrier :=
  ((algebraMap K T.carrier).comp (algebraMap E K)).toAlgebra

theorem CMFrobeniusField.realTower {K : Type} [Field K] {n : ℕ} (T : CMFrobeniusField K n)
    (E : Type) [Field E] [Algebra E K] : letI := T.realAlgebra E; IsScalarTower E K T.carrier := by
  let := T.realAlgebra E
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The completed CM embedding of a regular fixed tuple at each place over a
retained rational prime. -/
def traitCMAwayEmbedding (u : PrimeToFinitePlace p) (w : FinitePlacesAbove E u.1) :
    letI := (Tπ).realAlgebra E
    letI := (Tπ).realTower E
    CMPlaceEmbedding E K (Tπ).carrier A (FiniteCompletion E w.1)
      (frobeniusInvolution E K (Tπ).carrier) D.toSecondKindInvolution.involution := by
  letI := (Tπ).realAlgebra E
  letI := (Tπ).realTower E
  letI : Algebra ℚ (Tπ).carrier := (Sπ).rat
  letI : IsScalarTower ℚ K (Tπ).carrier := (Sπ).tower
  letI : IsScalarTower ℚ E (Tπ).carrier := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply ℚ K (Tπ).carrier,
      IsScalarTower.algebraMap_apply ℚ E K, IsScalarTower.algebraMap_apply E K (Tπ).carrier]
  exact cmPlaceEmbeddingOfCenterMap (S := (Tπ).carrier) (traitFrobeniusCenterMap t η u)
    D.toSecondKindInvolution (traitFrobeniusCenterMap_injective t η u)
    (traitFrobeniusCenterMap_conj t η hη cp hdiv q₀ hq cq wq f hs hf u) w

end Langlands.Shimura.PEL.KottwitzPointCount
