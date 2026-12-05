import Langlands.BaseChange.HoweFactorizationCompositumRestriction
import Langlands.ClassFieldTheory.Local.LocalInvariantFamilyArithmeticProof
import Langlands.ClassFieldTheory.Local.UnramifiedInvariant
import Langlands.Weil.Local.ExtensionResidue

/-! # Residue degrees in a Howe factorization compositum -/

noncomputable section

namespace Langlands.BaseChange

open ClassFieldTheory.Local IntermediateField IsLocalRing LocalGalois Weil.Local

universe u v

section ResidueRestriction

variable {p : ℕ} [Fact p.Prime] (B : PadicField.{u} p) (L C N : PadicField.{v} p)
  [Algebra B.Carrier L.Carrier] [IsScalarTower (Padic p) B.Carrier L.Carrier]
  [FiniteDimensional B.Carrier L.Carrier]
  [Algebra C.Carrier N.Carrier] [IsScalarTower (Padic p) C.Carrier N.Carrier]
  [FiniteDimensional C.Carrier N.Carrier]

private local instance : NontriviallyNormedField B.Carrier := B.canonicalNormedField
private local instance : NormedAlgebra (Padic p) B.Carrier := B.canonicalNormedAlgebra
private local instance : IsUltrametricDist B.Carrier :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := Padic p) (L := B.Carrier))
private local instance : ProperSpace B.Carrier := FiniteDimensional.proper (Padic p) B.Carrier

private local instance : NontriviallyNormedField C.Carrier := C.canonicalNormedField
private local instance : NormedAlgebra (Padic p) C.Carrier := C.canonicalNormedAlgebra
private local instance : IsUltrametricDist C.Carrier :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := Padic p) (L := C.Carrier))
private local instance : ProperSpace C.Carrier := FiniteDimensional.proper (Padic p) C.Carrier

local notation "κL" => ResidueField (extensionIntegers B.Carrier L.Carrier)
local notation "κN" => ResidueField (extensionIntegers C.Carrier N.Carrier)

variable (i : L.Carrier →ₐ[Padic p] N.Carrier)

private def spectralIntegerMap :
    extensionIntegers B.Carrier L.Carrier →+* extensionIntegers C.Carrier N.Carrier :=
  (ArithmeticCoordinate.extensionIntegerEquiv C N).symm.toRingHom.comp
    ((extensionIntegerMap L N i).comp (ArithmeticCoordinate.extensionIntegerEquiv B L).toRingHom)

private instance : IsLocalHom (spectralIntegerMap B L C N i) := by
  constructor
  intro x hx
  apply IsUnit.of_map (ArithmeticCoordinate.extensionIntegerEquiv B L) x
  apply IsUnit.of_map (extensionIntegerMap L N i) _
  apply IsUnit.of_map (ArithmeticCoordinate.extensionIntegerEquiv C N).symm _
  exact hx

private def spectralResidueMap : κL →+* κN :=
  ResidueField.map (spectralIntegerMap B L C N i)

variable (R : Gal(N.Carrier/C.Carrier) →* Gal(L.Carrier/B.Carrier))
  (hR : ∀ τ x, i (R τ x) = τ (i x))

include hR in
private theorem spectralResidueMap_commutes (τ : Gal(N.Carrier/C.Carrier)) (x : κL) :
    spectralResidueMap B L C N i (residueHom B.Carrier L.Carrier (R τ) x) =
      residueHom C.Carrier N.Carrier τ (spectralResidueMap B L C N i x) := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  simp only [spectralResidueMap, residueHom_apply, ResidueField.map_residue]
  apply congrArg (residue (extensionIntegers C.Carrier N.Carrier))
  apply Subtype.ext
  exact hR τ x

omit [IsScalarTower (Padic p) B.Carrier L.Carrier] in
private theorem residueHom_pow {q : ℕ} (σ : Gal(L.Carrier/B.Carrier))
    (hσ : ∀ x : κL, residueHom B.Carrier L.Carrier σ x = x ^ q) (j : ℕ) (x : κL) :
    residueHom B.Carrier L.Carrier (σ ^ j) x = x ^ q ^ j := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => rw [pow_succ, map_mul, AlgEquiv.mul_apply, hσ, ih, ← pow_mul, ← pow_succ']

variable [IsGalois B.Carrier L.Carrier] [IsGalois C.Carrier N.Carrier]

include hR in
private theorem ramificationIndex_eq_of_restriction (hinj : Function.Injective R)
    (he : B.canonicalTopologicalData.ramificationIndex =
      L.canonicalTopologicalData.ramificationIndex) :
    C.canonicalTopologicalData.ramificationIndex = N.canonicalTopologicalData.ramificationIndex := by
  apply ArithmeticNormalizationProof.ramificationIndex_eq_of_residueHom_injective C N
  intro σ τ h
  apply hinj
  apply ArithmeticCoordinate.residueHom_injective B L he
  apply AlgEquiv.ext
  intro x
  apply (spectralResidueMap B L C N i).injective
  rw [spectralResidueMap_commutes B L C N i R hR,
    spectralResidueMap_commutes B L C N i R hR]
  exact DFunLike.congr_fun h _

include hR in
private theorem frobenius_restriction
    (j : B.Carrier →ₐ[Padic p] C.Carrier)
    (he : B.canonicalTopologicalData.ramificationIndex =
      L.canonicalTopologicalData.ramificationIndex)
    {φ : Gal(L.Carrier/B.Carrier)} {ψ : Gal(N.Carrier/C.Carrier)}
    (hφ : ∀ x : κL, residueHom B.Carrier L.Carrier φ x =
      x ^ Nat.card (ResidueField (baseIntegers B.Carrier)))
    (hψ : ∀ x : κN, residueHom C.Carrier N.Carrier ψ x =
      x ^ Nat.card (ResidueField (baseIntegers C.Carrier))) :
    R ψ = φ ^ extensionResidueDegree B C j := by
  apply ArithmeticCoordinate.residueHom_injective B L he
  apply AlgEquiv.ext
  intro x
  rw [residueHom_pow B L φ hφ]
  apply (spectralResidueMap B L C N i).injective
  rw [spectralResidueMap_commutes B L C N i R hR, hψ, map_pow,
    Nat.card_congr (ArithmeticCoordinate.baseResidueEquiv C).toEquiv,
    Nat.card_congr (ArithmeticCoordinate.baseResidueEquiv B).toEquiv]
  exact congrArg (fun q : ℕ => spectralResidueMap B L C N i x ^ q)
    (extensionResidueCardinality B C j)

include hR in
private theorem finrank_eq_of_restriction
    (j : B.Carrier →ₐ[Padic p] C.Carrier) (hinj : Function.Injective R)
    (he : B.canonicalTopologicalData.ramificationIndex =
      L.canonicalTopologicalData.ramificationIndex) :
    Module.finrank C.Carrier N.Carrier = Module.finrank B.Carrier L.Carrier /
      Nat.gcd (Module.finrank B.Carrier L.Carrier) (extensionResidueDegree B C j) := by
  obtain ⟨χ, -, hφ⟩ := ArithmeticCoordinate.coordinate_exists B L he
  obtain ⟨ξ, -, hψ⟩ := ArithmeticCoordinate.coordinate_exists C N
    (ramificationIndex_eq_of_restriction B L C N i R hR hinj he)
  let φ := cyclicCoordinateGenerator χ
  let ψ := cyclicCoordinateGenerator ξ
  have hr : R ψ = φ ^ extensionResidueDegree B C j :=
    frobenius_restriction B L C N i R hR j he hφ hψ
  have ho : orderOf φ = Module.finrank B.Carrier L.Carrier :=
    (orderOf_eq_card_of_forall_mem_zpowers (cyclicCoordinateGenerator_generates χ)).trans
      (IsGalois.card_aut_eq_finrank B.Carrier L.Carrier)
  have ho' : orderOf ψ = Module.finrank C.Carrier N.Carrier :=
    (orderOf_eq_card_of_forall_mem_zpowers (cyclicCoordinateGenerator_generates ξ)).trans
      (IsGalois.card_aut_eq_finrank C.Carrier N.Carrier)
  rw [← ho', ← orderOf_injective R hinj ψ, hr, orderOf_pow, ho]

end ResidueRestriction

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) :
    PadicField p where
  Carrier := L

private abbrev intermediateInclusion {E M : IntermediateField F.Carrier K.Carrier}
    (hEM : E ≤ M) : E →ₐ[Padic p] M :=
  (inclusion hEM).restrictScalars (Padic p)

private local instance (E D : IntermediateField F.Carrier K.Carrier) : Algebra E ↥(E ⊔ D) :=
  (inclusion le_sup_left).toAlgebra

private local instance (E D : IntermediateField F.Carrier K.Carrier) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) E ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) D ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower F.Carrier D ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional D ↥(E ⊔ D) :=
  FiniteDimensional.right (Padic p) D ↥(E ⊔ D)

variable (E D : IntermediateField F.Carrier K.Carrier) [IsGalois F.Carrier E]

local notation "EP" => intermediatePadicField F K E
local notation "DP" => intermediatePadicField F K D
local notation "MP" => intermediatePadicField F K (E ⊔ D)
local notation "fDF" => extensionResidueDegree F DP (IsScalarTower.toAlgHom (Padic p) F.Carrier D)

/-- Unramifiedness persists over the scale field in the compositum. -/
theorem howeCompositum_ramificationIndex_eq
    (he : F.canonicalTopologicalData.ramificationIndex =
      (EP).canonicalTopologicalData.ramificationIndex) :
    (DP).canonicalTopologicalData.ramificationIndex = (MP).canonicalTopologicalData.ramificationIndex := by
  let : IsGalois (DP).Carrier (MP).Carrier := howeCompositum_isGalois E D
  exact ramificationIndex_eq_of_restriction F EP DP MP
    (intermediateInclusion F K le_sup_left) (howeCompositumRestriction E D)
    (howeCompositumRestriction_commutes E D)
    (howeFactorizationCompositumRestriction F.Carrier K.Carrier E D).1 he

private theorem compositumDegree_eq
    (he : F.canonicalTopologicalData.ramificationIndex =
      (EP).canonicalTopologicalData.ramificationIndex) :
    Module.finrank D ↥(E ⊔ D) =
      Module.finrank F.Carrier E / Nat.gcd (Module.finrank F.Carrier E) fDF := by
  let : IsGalois (DP).Carrier (MP).Carrier := howeCompositum_isGalois E D
  exact finrank_eq_of_restriction F EP DP MP
    (intermediateInclusion F K le_sup_left) (howeCompositumRestriction E D)
    (howeCompositumRestriction_commutes E D) (IsScalarTower.toAlgHom (Padic p) F.Carrier D)
    (howeFactorizationCompositumRestriction F.Carrier K.Carrier E D).1 he

private theorem residueDegree_eq_finrank_of_unramified
    (B : PadicField.{u} p) (L : PadicField.{v} p)
    [Algebra B.Carrier L.Carrier] [IsScalarTower (Padic p) B.Carrier L.Carrier]
    [FiniteDimensional B.Carrier L.Carrier]
    (he : B.canonicalTopologicalData.ramificationIndex = L.canonicalTopologicalData.ramificationIndex) :
    extensionResidueDegree B L (IsScalarTower.toAlgHom (Padic p) B.Carrier L.Carrier) =
      Module.finrank B.Carrier L.Carrier := by
  let TB := B.canonicalTopologicalData
  let TL := L.canonicalTopologicalData
  have hf := extensionResidueCardinality B L (IsScalarTower.toAlgHom (Padic p) B.Carrier L.Carrier)
  change TL.residueCardinality = TB.residueCardinality ^ _ at hf
  rw [TL.residueCardinality_eq_pow, TB.residueCardinality_eq_pow, ← pow_mul] at hf
  have hdeg := Nat.pow_right_injective (Fact.out : p.Prime).two_le hf
  have hdim := TL.ramificationIndex_mul_residueDegree
  rw [← he, hdeg, ← mul_assoc, TB.ramificationIndex_mul_residueDegree,
    ← Module.finrank_mul_finrank (Padic p) B.Carrier L.Carrier] at hdim
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hdim

/-- If `E/F` is unramified Galois, the degree of `ED/D` and the residue
degree of `ED/E` are obtained by dividing the original degrees by their gcd. -/
def HoweFactorizationCompositumArithmeticStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier] (E D : IntermediateField F.Carrier K.Carrier)
    [IsGalois F.Carrier E],
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    let M := E ⊔ D
    let r := Module.finrank F.Carrier E
    let f := extensionResidueDegree F (intermediatePadicField F K D)
      (IsScalarTower.toAlgHom (Padic p) F.Carrier D)
    Module.finrank D M = r / Nat.gcd r f ∧
      extensionResidueDegree (intermediatePadicField F K E) (intermediatePadicField F K M)
        (intermediateInclusion F K (le_sup_left : E ≤ M)) = f / Nat.gcd r f

/-- Proof of `HoweFactorizationCompositumArithmeticStatement`. -/
theorem howeFactorizationCompositumArithmetic : HoweFactorizationCompositumArithmeticStatement.{u, v} := by
  intro p _ F K _ _ _ E D _ he rM r f
  let PE := intermediatePadicField F K E
  let PD := intermediatePadicField F K D
  let PM := intermediatePadicField F K rM
  let fr : E →ₐ[Padic p] ↥rM := intermediateInclusion F K le_sup_left
  let fs := IsScalarTower.toAlgHom (Padic p) D ↥rM
  let fE := IsScalarTower.toAlgHom (Padic p) F.Carrier E
  let fD := IsScalarTower.toAlgHom (Padic p) F.Carrier D
  let g := Nat.gcd r f
  let r' := Module.finrank D ↥rM
  let f' := extensionResidueDegree PE PM fr
  have hr := compositumDegree_eq F K E D he
  refine ⟨hr, ?_⟩
  have hcomp : fr.comp fE = fs.comp fD := by
    apply AlgHom.ext
    intro x
    rfl
  have hfE := residueDegree_eq_finrank_of_unramified F PE he
  have hfM := residueDegree_eq_finrank_of_unramified PD PM
    (howeCompositum_ramificationIndex_eq F K E D he)
  have hrel : extensionResidueDegree F PE fE * f' = f * extensionResidueDegree PD PM fs := by
    rw [show f' = extensionResidueDegree PE PM fr from rfl,
      ← extensionResidueDegree_comp F PE PM fE fr, hcomp]
    exact extensionResidueDegree_comp F PD PM fD fs
  rw [hfE, hfM] at hrel
  have hrg : r' * g = r := by
    change Module.finrank D ↥(E ⊔ D) * g = r
    rw [hr]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left r f)
  have hfg : (f / g) * g = f := Nat.div_mul_cancel (Nat.gcd_dvd_right r f)
  have hr'pos : 0 < r' := by
    change 0 < Module.finrank D ↥(E ⊔ D)
    let : Module.IsTorsionFree D ↥(E ⊔ D) := DivisionSemiring.to_moduleIsTorsionFree
    exact Module.finrank_pos
  change f' = f / g
  apply Nat.eq_of_mul_eq_mul_left hr'pos
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left f (show 0 < r from Module.finrank_pos))
  calc
    (r' * f') * g = (r' * g) * f' := by ac_rfl
    _ = r * f' := by rw [hrg]
    _ = f * r' := hrel
    _ = (r' * (f / g)) * g := by rw [mul_assoc, hfg, mul_comm]

end Langlands.BaseChange
