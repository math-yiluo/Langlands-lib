import Langlands.BaseChange.Unitary.SimilitudeIwahoriPrincipalSeriesStatement
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.Representation.Compact.CharZeroAverage
import Langlands.Representation.Exponents.DualEigenfunctionalExistence
import Langlands.Representation.Induction.StructuralProof
import Langlands.Representation.Jacquet.SmoothTwist
import Langlands.Representation.Classification.JuxtaposedJacquetImage
import Langlands.Representation.Plancherel.NormalizedCompactPicture

/-! # Unramified induction from torus-fixed Borel coinvariants -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open Aubert.General

universe u v w x

section Character

variable {M : Type*} [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M]
  {V : Type x} [AddCommGroup V] [Module ℂ V]

private theorem exists_character_of_fixedVectors (ρ : Representation ℂ M V) (hρ : IsSmooth ρ)
    (K : OpenSubgroup M) (hK : IsCompact (K : Set M))
    [FiniteDimensional ℂ (fixedVectors ρ K.toSubgroup)] [Nontrivial (fixedVectors ρ K.toSubgroup)] :
    ∃ (χ : M →* ℂˣ) (ℓ : V →ₗ[ℂ] ℂ), ℓ ≠ 0 ∧
      (∀ k : K, χ k.val = 1) ∧ ∀ m x, ℓ (ρ m x) = (χ m : ℂ) * ℓ x := by
  classical
  let W := fixedVectors ρ K.toSubgroup
  let T (m : M) : ρ.IntertwiningMap ρ :=
    { toLinearMap := ρ m
      isIntertwining' := fun g => by
        rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, mul_comm m g] }
  let f (m : M) : Module.End ℂ W := fixedVectorsMap (T m) K.toSubgroup
  have hcomm (m n : M) : Commute (f m) (f n) := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    change ρ m (ρ n w.val) = ρ n (ρ m w.val)
    rw [← Module.End.mul_apply, ← map_mul, mul_comm m n, map_mul, Module.End.mul_apply]
  let E (c : M → ℂ) := ⨅ m, (f m).maxGenEigenspace (c m)
  have htop : ⨆ c, E c = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
      (fun m n _ => hcomm m n) (fun m => Module.End.iSup_maxGenEigenspace_eq_top (f m))
  have hex : ∃ c, E c ≠ ⊥ := by
    by_contra! hz
    have h : (⊥ : Submodule ℂ W) = ⊤ := by simpa only [hz, iSup_const] using htop
    exact bot_ne_top h
  obtain ⟨c, hc⟩ := hex
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  change w ∈ ⨅ m, (f m).maxGenEigenspace (c m) at hw
  rw [Submodule.mem_iInf] at hw
  obtain ⟨dual, hdual, hEig⟩ := DualEigenfunctional.exists_dual_eigenvector f hcomm c hw0 hw
  let P := Compact.CharZero.fixedProjection ρ hρ K hK
  let ℓ := dual.comp P
  have hℓ : ℓ ≠ 0 := by
    intro hz
    apply hdual
    ext x
    have hPx : P x.val = x := Compact.CharZero.fixedProjection_fixed ρ hρ K hK x
    have h := LinearMap.congr_fun hz x.val
    simpa only [ℓ, LinearMap.comp_apply, hPx, LinearMap.zero_apply] using h
  have htrans (m : M) (x : V) : ℓ (ρ m x) = c m * ℓ x := by
    have hc' := LinearMap.congr_fun (Compact.CharZero.averageMap_commute ρ ρ hρ hρ K hK (T m)) x
    have hp : f m (P x) = P (ρ m x) := Subtype.ext hc'
    change dual (P (ρ m x)) = c m * dual (P x)
    rw [← hp, hEig]
  obtain ⟨x, hx⟩ : ∃ x, ℓ x ≠ 0 := by
    by_contra! h
    exact hℓ (LinearMap.ext fun x => h x)
  have hone : c 1 = 1 := mul_right_cancel₀ hx (by simpa using (htrans 1 x).symm)
  have hmul (m n : M) : c (m * n) = c m * c n := by
    apply mul_right_cancel₀ hx
    rw [← htrans, map_mul, Module.End.mul_apply, htrans m, htrans n, mul_assoc]
  have hne (m : M) : c m ≠ 0 := by
    intro hz
    have hh := hmul m m⁻¹
    rw [mul_inv_cancel, hone, hz, zero_mul] at hh
    exact one_ne_zero hh
  let χ : M →* ℂˣ :=
    { toFun := fun m => Units.mk0 (c m) (hne m)
      map_one' := Units.ext hone
      map_mul' := fun m n => Units.ext (hmul m n) }
  refine ⟨χ, ℓ, hℓ, ?_, htrans⟩
  intro k
  apply Units.ext
  change c k.val = 1
  apply mul_right_cancel₀ hx
  rw [← htrans, one_mul]
  exact congrArg dual (Compact.CharZero.fixedProjection_apply_rho ρ hρ K hK k x)


end Character

variable {S : Type u} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel.{v,w} S n)
  {V : Type x} [AddCommGroup V] [Module ℂ V]

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
private theorem isUnit_two (C : SimilitudeModel.{v,w} S n) : IsUnit (2 : S) := by
  let inverse : C.M := fun w => (2 : C.unitary.B w)⁻¹
  have hfixed : C.unitary.coefficientConjugation inverse = inverse := by
    funext w
    change C.unitary.c w ((2 : C.unitary.B (C.unitary.bar w))⁻¹) = _
    rw [map_inv₀, map_ofNat]
  obtain ⟨s, hs⟩ := (C.fixedCoefficients inverse).mp hfixed
  apply IsUnit.of_mul_eq_one s
  apply C.scalar_closedEmbedding.injective
  rw [map_mul, hs, map_ofNat, map_one]
  funext w
  change (2 : C.unitary.B w) * (2 : C.unitary.B w)⁻¹ = 1
  exact mul_inv_cancel₀ (by norm_num)

/-- Finite-dimensional nonzero torus invariants in the Borel coinvariants yield an
embedding into a normalized unramified principal series. -/
theorem isUnramifiedPrincipalSeriesSubquotient_of_jacquet
    (ρ : Representation ℂ C.G V) (hs : IsSmooth ρ) (hirr : ρ.IsIrreducible)
    (hfin : FiniteDimensional ℂ (fixedVectors
      (Jacquet.action ρ C.N C.T C.principalSeriesBorel.decomposition.levi_le_normalizer)
      C.torusLevel.subgroup))
    (hne : fixedVectors
      (Jacquet.action ρ C.N C.T C.principalSeriesBorel.decomposition.levi_le_normalizer)
      C.torusLevel.subgroup ≠ ⊥) :
    C.IsUnramifiedPrincipalSeriesSubquotient ρ := by
  classical
  let d : IsSemidirectDecomposition C.B C.T C.N := C.principalSeriesBorel.decomposition
  let hN := C.principalSeriesBorel.borel.closed_U
  let J := Jacquet.action ρ C.N C.T d.levi_le_normalizer
  let K := C.torusLevel.openSubgroup
  let : CommGroup C.T := { (inferInstance : Group C.T) with
    mul_comm := fun a b => Subtype.ext (C.torus_commute a b).eq }
  let : FiniteDimensional ℂ (fixedVectors J K.toSubgroup) := hfin
  have hne' : fixedVectors J K.toSubgroup ≠ ⊥ := hne
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
  let : Nontrivial (fixedVectors J K.toSubgroup) :=
    ⟨⟨⟨y, hy⟩, 0, fun h => hy0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨η, ℓ, hℓ, hη, hEigen⟩ := exists_character_of_fixedVectors J
    (Jacquet.isSmooth_action ρ C.N C.T d.levi_le_normalizer hs) K C.torusLevel.isCompact
  let δ := HaarModulus.closedHalfCharacter C.N hN C.T d.levi_le_normalizer
  let χ : C.UnramifiedCharacter := ⟨δ⁻¹ * η, fun t ht => by
    have ht' : (t : C.G) ∈ C.K.openSubgroup := ht
    have he := HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen C.N C.T hN
      d.levi_le_normalizer C.principalSeriesBorel.borel.closed_M C.K.openSubgroup C.K.isCompact ht'
    change (δ t)⁻¹ * η t = 1
    rw [show δ t = 1 from he, hη ⟨t, ht⟩, inv_one, mul_one]⟩
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups C.N hN
    (C.principalSeriesBorel_isLimitOfCompactSubgroups (C.isUnit_two))
  have hchar : C.principalSeriesCharacter χ = η.comp d.projection := by
    change HaarModulus.closedHalfCharacter C.N hN C.B d.le_normalizer *
      (δ⁻¹ * η).comp d.projection = _
    rw [closedHalfCharacter_eq_comp_projection d hN hδ]
    apply MonoidHom.ext
    intro p
    change δ (d.projection p) * ((δ (d.projection p))⁻¹ * η (d.projection p)) = η (d.projection p)
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  let A : Representation.IntertwiningMap (ρ.comp C.B.subtype)
      (characterRepresentation (C.principalSeriesCharacter χ)) :=
    { toLinearMap := ℓ.comp (Jacquet.mk ρ C.N)
      isIntertwining' := fun p => LinearMap.ext fun v => by
        change ℓ (Jacquet.mk ρ C.N (ρ (p : C.G) v)) =
          (C.principalSeriesCharacter χ p : ℂ) * ℓ (Jacquet.mk ρ C.N v)
        let t := d.projection p
        let b : C.N := ⟨(t : C.G)⁻¹ * (p : C.G), d.projection_inv_mul_mem p⟩
        have hp : (p : C.G) = (t : C.G) * b := (mul_inv_cancel_left _ _).symm
        rw [hp, map_mul, Module.End.mul_apply, ← Jacquet.action_mk ρ C.N C.T
          d.levi_le_normalizer t, Jacquet.mk_apply_subgroup ρ C.N b, hEigen, hchar]
        rfl }
  have hA : A ≠ 0 := by
    intro hz
    apply hℓ
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ C.N y
    exact congrArg (fun f : Representation.IntertwiningMap (ρ.comp C.B.subtype)
      (characterRepresentation (C.principalSeriesCharacter χ)) => f v) hz
  let e := Induction.smoothFrobeniusEquiv C.B ρ
    (characterRepresentation (C.principalSeriesCharacter χ)) hs
  let j := e.symm A
  have hj : j ≠ 0 := (LinearEquiv.map_ne_zero_iff e.symm).mpr hA
  let : ρ.IsIrreducible := hirr
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero j).resolve_right hj
  let eRange := Classification.JuxtaposedShuffle.rangeEquivOfInjective j hinj
  exact ⟨χ, j.range, eRange.symm.toIntertwiningMap, eRange.symm.surjective⟩

end Langlands.BaseChange.Unitary.SimilitudeModel
