import Langlands.Shimura.PEL.HarrisKottwitzVirtualIsogeny
import Langlands.AbelianScheme.LocalIsogenyRationalInverse
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeCommutantProof

/-! # Similitudes between changes of a rational virtual polarization -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

namespace VirtualDatum

variable {X Y Z : VirtualDatum C P v r}

/-- Similarity of arbitrary rational forms by isomorphisms in the rational
category respecting the algebra action and Frobenius. -/
def Similar (X Y : VirtualDatum C P v r) (μ : Hom0 X.abelian (X.dualWitness.dual P))
    (ν : Hom0 Y.abelian (Y.dualWitness.dual P)) : Prop :=
  ∃ (f : Rationalization.of X.abelian ≅ Rationalization.of Y.abelian) (q : ℚˣ),
    X.Intertwines Y f.hom ∧ X.dualWitness.rationalPullback P Y.dualWitness f.hom ν = (q : ℚ) • μ

variable {μ : Hom0 X.abelian (X.dualWitness.dual P)} {ν : Hom0 Y.abelian (Y.dualWitness.dual P)}
    {ξ : Hom0 Z.abelian (Z.dualWitness.dual P)}

theorem Similar.symm (h : X.Similar Y μ ν) : Y.Similar X ν μ := by
  obtain ⟨f, q, hf, hq⟩ := h
  exact ⟨f.symm, q⁻¹, Intertwines.inv (f := f) hf,
    DualWitness.rationalPullback_inverse_multiple P X.dualWitness Y.dualWitness f q μ ν hq⟩

theorem Similar.trans (h : X.Similar Y μ ν) (h' : Y.Similar Z ν ξ) : X.Similar Z μ ξ := by
  obtain ⟨f, q, hf, hq⟩ := h
  obtain ⟨g, s, hg, hs⟩ := h'
  refine ⟨f.trans g, s * q, hf.comp hg, ?_⟩
  change X.dualWitness.rationalPullback P Z.dualWitness (comp0 _ _ _ f.hom g.hom) ξ = _
  rw [DualWitness.rationalPullback_comp, hs, DualWitness.rationalPullback_smul, hq,
    smul_smul, Units.val_mul]

theorem MarkedBy.isogenous_iff_similar {ξ' : Hom0 Z.abelian (Z.dualWitness.dual P)}
    (hx : X.MarkedBy Z ξ) (hy : Y.MarkedBy Z ξ') :
    X.Isogenous Y ↔ Z.Similar Z ξ' ξ := by
  change X.Similar Z X.polarization ξ at hx
  change Y.Similar Z Y.polarization ξ' at hy
  change X.Similar Y X.polarization Y.polarization ↔ _
  exact ⟨fun e => hy.symm.trans (e.symm.trans hx), fun e => hx.trans (e.symm.trans hy.symm)⟩

/-- Composing with the polarization detects equality of rational endomorphisms. -/
theorem changeForm_injective (X : VirtualDatum C P v r) : Function.Injective X.changeForm := by
  intro a b hab
  obtain ⟨d, lam₀, _, hpol, hd⟩ := X.isPolarization
  have h : comp0 _ _ _ a.asHom (homToHom0 lam₀) = comp0 _ _ _ b.asHom (homToHom0 lam₀) := by
    rw [hd, map_smul, map_smul]
    exact congrArg ((d : ℚ) • ·) hab
  let f : Hom0 (X.dualWitness.dual P) X.abelian := localIsogenyInverse hpol.1
  have hi : comp0 _ _ _ (homToHom0 lam₀) f = id0 X.abelian := comp0_localIsogenyInverse hpol.1
  have h' := congrArg (fun g : Hom0 X.abelian (X.dualWitness.dual P) => comp0 _ _ _ g f) h
  dsimp only at h'
  rw [comp0_assoc, comp0_assoc, hi, comp0_id0, comp0_id0] at h'
  exact CategoryTheory.End.ext h'

end VirtualDatum

variable {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {γ : D.rationalInvolution.similitudes}
    (Z : VirtualReference C P v r hAway γ) (hD : D.IsDivision)
local notation "S" => D.similitudeSubfield γ
local notation "c₀" => VirtualChange.conjugation D γ hD
local notation "W" => Z.X.dualWitness
local notation "M" x:max => Z.X.changeForm (Z.ρ x)

namespace VirtualReference

include hD in
theorem form_smul : letI := D.similitudeSubfieldField γ hD
    ∀ (q : ℚ) (x : S), M (q • x) = q • M x := by
  let := D.similitudeSubfieldField γ hD
  intro q x
  have hρ : Z.ρ (q • x) = q • Z.ρ x := map_smul (RingHom.toRatAlgHom Z.ρ) q x

  unfold VirtualDatum.changeForm
  rw [hρ, CategoryTheory.End.smul_asHom, map_smul, LinearMap.smul_apply]

/-- Pullback by an element of the commutant multiplies the coefficient
of the form by its norm under the adjoint involution. -/
theorem form_pullback : letI := D.similitudeSubfieldField γ hD
    ∀ x b : S, (W).rationalPullback P W (Z.ρ x).asHom (M b) = M (b * c₀ x * x) := by
  let := D.similitudeSubfieldField γ hD
  intro x b
  have hadj := Z.adjoint (c₀ x) x (by
    exact D.rationalInvolution.apply_apply (x : A))

  rw [mul_comm b, map_mul, map_mul]
  unfold DualWitness.rationalPullback VirtualDatum.changeForm
  unfold VirtualDatum.changeForm at hadj
  change comp0 _ _ _ (comp0 _ _ _ (Z.ρ x).asHom (comp0 _ _ _ (Z.ρ b).asHom Z.X.polarization))
      ((W).rationalMap P W (Z.ρ x).asHom) =
    comp0 _ _ _ (comp0 _ _ _ (Z.ρ x).asHom (comp0 _ _ _ (Z.ρ b).asHom (Z.ρ (c₀ x)).asHom)) Z.X.polarization
  simp only [comp0_assoc, hadj]

/-- The algebra and Frobenius commutant on rational automorphisms. -/
theorem exists_unit_of_intertwines
    (f : Rationalization.of Z.X.abelian ≅ Rationalization.of Z.X.abelian)
    (hf : Z.X.Intertwines Z.X f.hom) : ∃ x : (S)ˣ, (Z.ρ x.val).asHom = f.hom := by
  obtain ⟨x, hx⟩ := (Z.commutant (CategoryTheory.End.of f.hom)).mpr hf
  obtain ⟨y, hy⟩ := (Z.commutant (CategoryTheory.End.of f.inv)).mpr (VirtualDatum.Intertwines.inv (f := f) hf)
  have hxy : x * y = 1 := by
    apply Z.faithful
    rw [map_mul, hx, hy, map_one]
    exact CategoryTheory.End.ext f.inv_hom_id
  have hyx : y * x = 1 := by
    apply Z.faithful
    rw [map_mul, hx, hy, map_one]
    exact CategoryTheory.End.ext f.hom_inv_id
  exact ⟨⟨x, y, hxy, hyx⟩, congrArg CategoryTheory.End.asHom hx⟩

/-- The rational norm criterion for two forms in the commutant. -/
theorem similar_iff_norm : letI := D.similitudeSubfieldField γ hD
    ∀ b b' : S, Z.X.Similar Z.X (M b') (M b) ↔
      ∃ (a : ℚˣ) (x : (S)ˣ), b' = (a : ℚ) • (b * c₀ x.val * x.val) := by
  let := D.similitudeSubfieldField γ hD
  intro b b'
  constructor
  · rintro ⟨f, q, hf, hq⟩
    obtain ⟨x, hx⟩ := Z.exists_unit_of_intertwines f hf
    refine ⟨q⁻¹, x, ?_⟩
    apply Z.faithful
    apply Z.X.changeForm_injective
    rw [form_smul Z hD, ← form_pullback Z hD, hx, hq, smul_smul, Units.inv_mul, one_smul]
  · rintro ⟨a, x, rfl⟩
    let e := (Aut.unitsEndEquivAut (Rationalization.of Z.X.abelian) (Units.map Z.ρ.toMonoidHom x)).asIso
    refine ⟨e, a⁻¹, (Z.commutant (Z.ρ x.val)).mp ⟨_, rfl⟩, ?_⟩
    change (W).rationalPullback P W (Z.ρ x.val).asHom (Z.X.changeForm (Z.ρ b)) = _
    rw [form_pullback Z hD, form_smul Z hD, smul_smul, Units.inv_mul, one_smul]

end VirtualReference

open scoped TensorProduct
variable [IsScalarTower ℚ K A]

/-- The local equivalence relation at the rational field is similarity
modulo norms from the generated field. -/
theorem VirtualChange.equivalent_rat_iff_norm (hreg : IsRegularRational D γ)
    (b b' : VirtualChange (D := D) γ) : letI := D.similitudeSubfieldField γ hD
    b.Equivalent ℚ b' ↔ ∃ (a : ℚˣ) (x : (S)ˣ), b'.val.val = (a : ℚ) • (b.val.val * c₀ x.val * x.val) := by
  let := D.similitudeSubfieldField γ hD
  constructor
  · intro hb
    obtain ⟨a, z, hz⟩ := harrisKottwitzVirtualChangeCommutant D γ hD hreg ℚ b b' hb
    let e := Algebra.TensorProduct.lid ℚ S
    let x := Units.map e.toMonoidHom z
    have he : z.val = (1 : ℚ) ⊗ₜ[ℚ] x.val := (e.symm_apply_apply z.val).symm
    refine ⟨a, x, ?_⟩
    rw [he, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at hz
    have hx := congrArg (Algebra.TensorProduct.lid ℚ S) hz
    simpa only [map_smul, map_mul, Algebra.TensorProduct.lid_tmul, one_smul] using hx
  · rintro ⟨a, x, hx⟩
    let j := RingHom.toRatAlgHom (S).val.toRingHom
    let i := (Algebra.TensorProduct.lid ℚ A).symm
    let u := Units.map (i.toAlgHom.comp j).toMonoidHom x
    have hu : u.val = (1 : ℚ) ⊗ₜ[ℚ] (x.val : A) := rfl
    refine ⟨a, u, ?_, ?_⟩
    · let y : S := ⟨(D.rationalInvolution.underlyingUnit γ : A), Algebra.self_mem_adjoin_singleton _ _⟩
      exact (Commute.all x.val y).map (i.toAlgHom.comp j)
    · have hh := congrArg (i.toAlgHom.comp j) hx
      rw [map_smul, map_mul, map_mul] at hh
      rw [hu, AlgebraInvolution.baseChange_tmul]
      exact hh

open KottwitzLocal
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

/-- Two objects marked by changes on the same regular reference are
isogenous exactly when the changes are rationally equivalent. -/
theorem VirtualReference.ChangedBy.isogenous_iff_equivalent
    {U : FrobeniusExtension.{0} p r} {t : KottwitzTriple D p U.field.Carrier}
    {Z₀ : VirtualReference C P v r hAway t.rational}
    {b b' : VirtualChange (D := D) t.rational} {X Y : VirtualDatum C P v r}
    (hx : Z₀.ChangedBy U t b X) (hy : Z₀.ChangedBy U t b' Y)
    (hdiv : D.IsDivision) (hreg : IsRegularRational D t.rational) :
    X.Isogenous Y ↔ b.Equivalent ℚ b' := by
  change X.MarkedBy Z₀.X (Z₀.X.changeForm (Z₀.ρ b.val.val)) at hx
  change Y.MarkedBy Z₀.X (Z₀.X.changeForm (Z₀.ρ b'.val.val)) at hy
  exact (hx.isogenous_iff_similar hy).trans ((Z₀.similar_iff_norm hdiv _ _).trans
    (VirtualChange.equivalent_rat_iff_norm hdiv hreg b b').symm)

end Langlands.Shimura.PEL.KottwitzPointCount
