import Langlands.Endoscopy.TransferFactor.ArchCentralFinite
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.LocalField.Uniformizer
import Mathlib.GroupTheory.Torsion

/-! # Uniformizer values in the cancellation criterion -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj WithZero
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral.Dilation
open GroupScheme Global Global.AdelicGroupPoints Global.PositiveRealTorus
open Global.HeckeFunctionalEquation Stabilization.TwistedElliptic
open Global.CompletionPadic LocalFactor.PadicAbelian
open Global.AdelicFunctoriality.FiniteExtension

open private Langlands.GaloisRepresentation.finitePart from
  Langlands.Galois.HeckeAvatarFinitePartProof

universe u v
variable {F : Type u} [Field F] [NumberField F]

/-- The class of a nonzero complex number modulo the roots of unity. -/
def modRoots : ℂˣ →* ℂˣ ⧸ CommGroup.torsion ℂˣ :=
  QuotientGroup.mk' (CommGroup.torsion ℂˣ)

theorem modRoots_eq_one (x : ℂˣ) : modRoots x = 1 ↔ IsOfFinOrder x :=
  (QuotientGroup.eq_one_iff (N := CommGroup.torsion ℂˣ) x).trans (CommGroup.mem_torsion x)

theorem local_unit_trivial (ψ : Ideles F →ₜ* ℂˣ) (w : Global.FinitePlace F)
    (x : (FiniteCompletion F w)ˣ) (hx : Valued.v x.val = 1) :
    modRoots (ψ (finiteIdeleInclusion F w x)) = 1 := by
  classical
  have hu := (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
    (K := F) (v := w) (a := x)).mpr hx
  let y : (w.adicCompletionIntegers F)ˣ :=
    { val := ⟨x.val, hu.1⟩
      inv := ⟨x.inv, hu.2⟩
      val_inv := Subtype.ext x.val_inv
      inv_val := Subtype.ext x.inv_val }
  have h := integral_torsion ψ (Pi.mulSingle w y)
  rw [integralUnitIdeles_mulSingle] at h
  exact (modRoots_eq_one _).mpr h

private theorem valued_ne_zero (w : Global.FinitePlace F) (x : (FiniteCompletion F w)ˣ) :
    Valued.v x.val ≠ 0 :=
  (Valued.v : Valuation (FiniteCompletion F w) ℤᵐ⁰).ne_zero_iff.mpr x.ne_zero

private theorem valued_eq_exp (w : Global.FinitePlace F) (x : (FiniteCompletion F w)ˣ) :
    Valued.v x.val = WithZero.exp (-(topologicalData w).ord x.val) := by
  rw [PadicField.TopologicalData.ord, neg_neg, topologicalData_discreteValuation]
  exact (WithZero.exp_log (valued_ne_zero w x)).symm

/-- Modulo roots of unity, the local character is completely determined by
its value on any uniformizer, even in the presence of ramification. -/
theorem local_class (ψ : Ideles F →ₜ* ℂˣ) (w : Global.FinitePlace F)
    (π : (FiniteCompletion F w)ˣ) (hπ : (topologicalData w).ord π.val = 1)
    (x : (FiniteCompletion F w)ˣ) :
    modRoots (ψ (finiteIdeleInclusion F w x)) =
      modRoots (ψ (finiteIdeleInclusion F w π)) ^ (topologicalData w).ord x.val := by
  let k := (topologicalData w).ord x.val
  have hv : Valued.v ((π ^ k).val) = Valued.v x.val := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, valued_eq_exp w π, hπ,
      ← WithZero.exp_zsmul, Int.zsmul_eq_mul, mul_neg_one, valued_eq_exp w x]
  have hu : Valued.v (x / π ^ k).val = 1 := by
    rw [Units.val_div_eq_div_val, map_div₀, hv, div_self (valued_ne_zero w x)]
  have h := local_unit_trivial ψ w (x / π ^ k) hu
  simp only [map_div, map_zpow] at h
  exact div_eq_one.mp h

variable {I : Type u} [Fintype I] [DecidableEq I]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  [IsAffine T.toGrp.X.left] (χ : AdelicGroupPoints F T.toGrp →ₜ* ℂˣ)

/-- The character of the local multiplicative group in one splitting coordinate. -/
def localCharacter (i : I) (w : Global.FinitePlace F) : (FiniteCompletion F w)ˣ →ₜ* ℂˣ :=
  ((finiteCharacter T e χ i).comp
    (Langlands.GaloisRepresentation.finitePart F)).comp (finiteIdeleInclusion F w)

/-- The class of the value at any uniformizer, computed using the uniformizer of
the completion's given topological data. -/
def uniformizerClass (i : I) (w : Global.FinitePlace F) : ℂˣ ⧸ CommGroup.torsion ℂˣ :=
  modRoots (localCharacter T e χ i w (uniformizerUnit (topologicalData w)))

theorem localCharacter_class (i : I) (w : Global.FinitePlace F) (x : (FiniteCompletion F w)ˣ) :
    modRoots (localCharacter T e χ i w x) =
      uniformizerClass T e χ i w ^ (topologicalData w).ord x.val :=
  local_class ((finiteCharacter T e χ i).comp (Langlands.GaloisRepresentation.finitePart F)) w
    (uniformizerUnit (topologicalData w)) (uniformizerUnit_ord _) x

theorem uniformizerClass_eq (i : I) (w : Global.FinitePlace F)
    (π : (FiniteCompletion F w)ˣ) (hπ : (topologicalData w).ord π.val = 1) :
    uniformizerClass T e χ i w = modRoots (localCharacter T e χ i w π) := by
  rw [localCharacter_class, hπ, zpow_one]

/-- The product of local uniformizer classes with the actual multiplicities
of the places in the principal ideal of `n`. -/
def uniformizerProduct (i : I) (n : ℕ) (hn : n ≠ 0) : ℂˣ ⧸ CommGroup.torsion ℂˣ :=
  ∏ w ∈ nonunitPlaces (principalNat F n hn),
    uniformizerClass T e χ i w ^ (topologicalData w).ord (n : FiniteCompletion F w)

theorem productAbove_class (i : I) (n : ℕ) (hn : n ≠ 0) :
    modRoots (productAbove T e χ i n hn) = uniformizerProduct T e χ i n hn := by
  rw [productAbove, map_prod, uniformizerProduct]
  refine Finset.prod_congr rfl fun w _ => ?_
  change modRoots (localCharacter T e χ i w (finiteIdeleProjection F w (principalNat F n hn))) = _
  rw [localCharacter_class]
  have hv : (finiteIdeleProjection F w (principalNat F n hn)).val =
      (n : FiniteCompletion F w) := by
    change finiteProjection F w (diagonal F (n : F)) = _
    rw [map_natCast, map_natCast]
  rw [hv]

theorem uniformizerProduct_eq_one (i : I) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ w : Global.FinitePlace F, (n : 𝓞 F) ∈ w.asIdeal →
      ∃ π : (FiniteCompletion F w)ˣ, (topologicalData w).ord π.val = 1 ∧
        IsOfFinOrder (localCharacter T e χ i w π)) :
    uniformizerProduct T e χ i n hn = 1 := by
  refine Finset.prod_eq_one fun w hw => ?_
  obtain ⟨π, hπ, ht⟩ := h w ((mem_nonunitPlaces_principalNat_iff n hn w).mp hw)
  rw [uniformizerClass_eq T e χ i w π hπ, (modRoots_eq_one _).mpr ht, one_zpow]

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {j : T.toGrp ⟶ G}

/-- An exact uniformizer criterion for the positive twisted centre. -/
theorem cancel_iff_uniformizers (hG : IsConnectedReductive G) (hj : IsTwistedSplitComponent θ j)
    {J : Type v} [Fintype J] (a : J → positiveTwistedCentre θ →* ℂˣ)
    (hχ : ∀ q, χ (rational F T.toGrp q) = 1)
    (he : ∀ x : intrinsicSubgroup F T, χ x.val = ∏ k, a k (intoCentre T hj x)) :
    multiplier a = 1 ↔ ∀ i, uniformizerProduct T e χ i 2 (by decide) = 1 ∧
      uniformizerProduct T e χ i 3 (by decide) = 1 := by
  rw [cancel_iff_productAbove T e χ hG hj a hχ he]
  simp only [← modRoots_eq_one, productAbove_class]

end Langlands.Endoscopy.TransferFactor.ArchCentral.Dilation
