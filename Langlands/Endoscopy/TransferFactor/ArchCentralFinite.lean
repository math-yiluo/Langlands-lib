import Langlands.Endoscopy.TransferFactor.ArchCentralPrimes
import Langlands.Global.Factors.HeckeMultiplicativeProductFormula
import Langlands.Global.IntegralFiniteAdeles
import Langlands.Global.RealSplitTorusAdelicComparison
import Langlands.Topology.LocallyProfiniteProof
import Langlands.Galois.HeckeAvatarFinitePartProof

/-! # Local factors detecting cancellation on the twisted split component -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral.Dilation
open GroupScheme Global Global.AdelicGroupPoints Global.PositiveRealTorus
open Global.HeckeFunctionalEquation Stabilization.TwistedElliptic

universe u v
variable {F : Type u} [Field F] [NumberField F]

private theorem torsion_mul_right_iff {x y : ℂˣ} (hy : IsOfFinOrder y) :
    IsOfFinOrder (x * y) ↔ IsOfFinOrder x := by
  refine ⟨fun h => ?_, fun h => h.mul hy⟩
  simpa using h.mul (isOfFinOrder_inv_iff.mpr hy)

/-- A continuous complex character takes torsion values on the whole product of
integral units, including at ramified places. -/
theorem integral_torsion (ψ : Ideles F →ₜ* ℂˣ)
    (x : ∀ w : Global.FinitePlace F, (w.adicCompletionIntegers F)ˣ) :
    IsOfFinOrder (ψ (integralUnitIdeles F x)) := by
  let U := ∀ w : Global.FinitePlace F, (w.adicCompletionIntegers F)ˣ
  let : ∀ w : Global.FinitePlace F, CompactSpace (w.adicCompletionIntegers F)ˣ := fun w => by
    let : CompactSpace (w.adicCompletionIntegers F) :=
      isCompact_iff_compactSpace.mp (isCompact_adicCompletionIntegers F w)
    infer_instance
  let : ∀ w : Global.FinitePlace F, TotallyDisconnectedSpace (w.adicCompletionIntegers F)ˣ :=
    fun w => by
      let : ValuativeRel (FiniteCompletion F w) :=
        (CompletionPadic.topologicalData w).valuativeRel
      let : IsNonarchimedeanLocalField (FiniteCompletion F w) :=
        (CompletionPadic.topologicalData w).localField
      have hc : Continuous (fun a : (w.adicCompletionIntegers F)ˣ =>
          ((a : w.adicCompletionIntegers F) : FiniteCompletion F w)) :=
        continuous_subtype_val.comp Units.continuous_val
      exact ⟨isTotallyDisconnected_of_image hc.continuousOn
        (Subtype.val_injective.comp Units.val_injective)
        (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let : NonarchimedeanGroup U := by
    constructor
    intro V hV
    obtain ⟨H, _, hH⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig U).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 V hV
    exact ⟨H, hH⟩
  let rho := (ψ.comp (integralUnitIdeles F)).toMonoidHom
  have hopen : IsOpen (rho.ker : Set U) :=
    Langlands.isOpen_ker_of_continuous_complex_character rho (ψ.comp (integralUnitIdeles F)).continuous
  let := Subgroup.quotient_finite_of_isOpen rho.ker hopen
  refine isOfFinOrder_iff_pow_eq_one.mpr
    ⟨rho.ker.index, Nat.pos_of_ne_zero rho.ker.index_ne_zero_of_finite, ?_⟩
  exact (map_pow rho x _).symm.trans (MonoidHom.mem_ker.mp (rho.ker.pow_index_mem x))

open private Langlands.GaloisRepresentation.finitePart from
  Langlands.Galois.HeckeAvatarFinitePartProof

/-- Torsion of the finite value is detected by the product over precisely the
places where the idele is not an integral unit. -/
theorem finite_torsion_iff (ψ : FiniteIdeles F →ₜ* ℂˣ) (a : Ideles F) :
    IsOfFinOrder (ψ (Langlands.GaloisRepresentation.finitePart F a)) ↔
      IsOfFinOrder (∏ w ∈ nonunitPlaces a, ψ (Langlands.GaloisRepresentation.finitePart F
        (finiteIdeleInclusion F w (finiteIdeleProjection F w a)))) := by
  classical
  let S := nonunitPlaces a
  let x : ∀ w : Global.FinitePlace F, (w.adicCompletionIntegers F)ˣ :=
    fun w => if h : w ∈ S then 1 else integralUnitAt a w h
  have hsplit : Langlands.GaloisRepresentation.finitePart F a =
      Langlands.GaloisRepresentation.finitePart F (finiteMultiplicativePartialProduct S a) *
        Langlands.GaloisRepresentation.finitePart F (integralUnitIdeles F x) := by
    apply Units.ext
    apply RestrictedProduct.ext
    intro w
    change a.val.2 w = finiteProjection F w (finiteMultiplicativePartialProduct S a).val *
      ((x w).val : FiniteCompletion F w)
    rw [finiteProjection_finiteMultiplicativePartialProduct]
    by_cases hw : w ∈ S <;> simp [x, hw, integralUnitAt]
  have ht : IsOfFinOrder (ψ (Langlands.GaloisRepresentation.finitePart F (integralUnitIdeles F x))) :=
    integral_torsion (ψ.comp (Langlands.GaloisRepresentation.finitePart F)) x
  rw [hsplit, map_mul, torsion_mul_right_iff ht,
    finiteMultiplicativePartialProduct, map_prod, map_prod]

/-- The principal idele of a nonzero natural number. -/
def principalNat (F : Type u) [Field F] [NumberField F] (n : ℕ) (hn : n ≠ 0) : Ideles F :=
  diagonalUnits F (Units.mk0 (n : F) (Nat.cast_ne_zero.mpr hn))

theorem mem_nonunitPlaces_principalNat_iff (n : ℕ) (hn : n ≠ 0) (w : Global.FinitePlace F) :
    w ∈ nonunitPlaces (principalNat F n hn) ↔ (n : 𝓞 F) ∈ w.asIdeal := by
  classical
  let a := principalNat F n hn
  rw [← not_iff_not]
  have hu : w ∉ nonunitPlaces a ↔ finiteIdeleProjection F w a ∈
      (w.adicCompletionIntegers F).units := by
    simp only [nonunitPlaces, Finset.mem_union, nonintegralPlaces, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, not_or, not_not]
    rfl
  rw [hu, HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one,
    ← HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F), map_natCast]
  exact iff_of_eq (congrArg (· = 1) (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (n : F)))

variable {I : Type u} [Fintype I] [DecidableEq I]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  [IsAffine T.toGrp.X.left] (χ : AdelicGroupPoints F T.toGrp →ₜ* ℂˣ)

/-- The character on the finite ideles in one splitting coordinate. -/
def finiteCharacter (i : I) : FiniteIdeles F →ₜ* ℂˣ where
  toMonoidHom := (χ.toMonoidHom.comp (ofFinite F T.toGrp).toMonoidHom).comp
    ((coordinates F I T e (FiniteAdeles F)).symm.toMonoidHom.comp
      (MonoidHom.mulSingle (fun _ : I => FiniteIdeles F) i))
  continuous_toFun := by
    have hc : Continuous (fun x : FiniteIdeles F => (Pi.mulSingle i x : I → FiniteIdeles F)) :=
      continuous_mulSingle (A := fun _ : I => FiniteIdeles F) i
    have h := χ.continuous.comp ((ofFinite F T.toGrp).continuous.comp
      ((continuous_coordinates_symm F I T e (FiniteAdeles F)).comp hc))
    exact h

theorem finitePart_value (i : I) (n : ℕ) (hn : n ≠ 0) :
    χ (finitePart T e i n hn) =
      finiteCharacter T e χ i (Langlands.GaloisRepresentation.finitePart F (principalNat F n hn)) := by
  change χ (ofFinite F T.toGrp _) = χ (ofFinite F T.toGrp
    ((coordinates F I T e (FiniteAdeles F)).symm
      (Pi.mulSingle i (Langlands.GaloisRepresentation.finitePart F (principalNat F n hn)))))
  apply congrArg χ
  apply congrArg (ofFinite F T.toGrp)
  apply (coordinates F I T e (FiniteAdeles F)).injective
  rw [MulEquiv.apply_symm_apply]
  let f := AlgHom.snd F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
  let g := Algebra.ofId F (AdeleRing (𝓞 F) F)
  funext j
  have hf := congrFun (coordinates_affineMap F T I e f
    (rational F T.toGrp (point T e i n hn))) j
  have hg := congrFun (coordinates_affineMap F T I e g (point T e i n hn)) j
  refine hf.trans ?_
  refine (congrArg (Units.map f.toMonoidHom) hg).trans ?_
  rw [point, MulEquiv.apply_symm_apply]
  by_cases h : j = i
  · subst j
    simp only [Pi.mulSingle_eq_same]
    rfl
  · simp only [Pi.mulSingle_eq_of_ne h, map_one]

/-- The value on the local integer `n` in coordinate `i`, extended by one at
all other places. -/
def localValue (i : I) (n : ℕ) (hn : n ≠ 0) (w : Global.FinitePlace F) : ℂˣ :=
  finiteCharacter T e χ i (Langlands.GaloisRepresentation.finitePart F
    (finiteIdeleInclusion F w (finiteIdeleProjection F w (principalNat F n hn))))

/-- The finite product at places dividing `n`, with no restriction on ramification. -/
def productAbove (i : I) (n : ℕ) (hn : n ≠ 0) : ℂˣ :=
  ∏ w ∈ nonunitPlaces (principalNat F n hn), localValue T e χ i n hn w

theorem finitePart_torsion_iff (i : I) (n : ℕ) (hn : n ≠ 0) :
    IsOfFinOrder (χ (finitePart T e i n hn)) ↔ IsOfFinOrder (productAbove T e χ i n hn) := by
  rw [finitePart_value]
  exact finite_torsion_iff (finiteCharacter T e χ i) (principalNat F n hn)

theorem productAbove_torsion (i : I) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ w : Global.FinitePlace F, (n : 𝓞 F) ∈ w.asIdeal →
      IsOfFinOrder (localValue T e χ i n hn w)) :
    IsOfFinOrder (productAbove T e χ i n hn) := by
  classical
  suffices ∀ s : Finset (Global.FinitePlace F), s ⊆ nonunitPlaces (principalNat F n hn) →
      IsOfFinOrder (∏ w ∈ s, localValue T e χ i n hn w) from this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, implies_true, IsOfFinOrder.one]
  | @insert w s hw ih =>
    intro hs
    rw [Finset.prod_insert hw]
    exact (h w ((mem_nonunitPlaces_principalNat_iff n hn w).mp
      (hs (Finset.mem_insert_self w s)))).mul (ih (Finset.Subset.trans (Finset.subset_insert w s) hs))

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {j : T.toGrp ⟶ G}

/-- Only the two products over primes above `2` and `3` need to be torsion.
The individual factors at different places over the same prime may cancel. -/
theorem cancel_iff_productAbove (hG : IsConnectedReductive G) (hj : IsTwistedSplitComponent θ j)
    {J : Type v} [Fintype J] (a : J → positiveTwistedCentre θ →* ℂˣ)
    (hχ : ∀ q, χ (rational F T.toGrp q) = 1)
    (he : ∀ x : intrinsicSubgroup F T, χ x.val = ∏ k, a k (intoCentre T hj x)) :
    multiplier a = 1 ↔ ∀ i, IsOfFinOrder (productAbove T e χ i 2 (by decide)) ∧
      IsOfFinOrder (productAbove T e χ i 3 (by decide)) := by
  rw [cancel_iff T e χ hG hj a hχ he, FiniteOrderAtPrimes]
  simp only [finitePart_torsion_iff]

end Langlands.Endoscopy.TransferFactor.ArchCentral.Dilation
