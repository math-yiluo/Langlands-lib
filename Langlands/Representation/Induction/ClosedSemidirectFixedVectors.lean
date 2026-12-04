import Langlands.Representation.Induction.ClosedSemidirect
import Langlands.Representation.Plancherel.NormalizedCompactPicture

/-!
# Fixed vectors of normalized induction under a compact open subgroup

Let `T` be a closed semidirect triple in a locally compact nonarchimedean group `G`, and let
`K` be a compact open subgroup with `G = P K` whose intersection with `P` projects into `K`.
Evaluation at the identity identifies the `K`-fixed vectors of the normalized induction of a
smooth representation `A` of `M` with the vectors of `A` fixed by `M ∩ K`.
-/

noncomputable section

namespace Langlands.ClosedSemidirect

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {T : Triple G} (χ : Character T) (K : OpenSubgroup G)

/-- The subgroup `M ∩ K` of the Levi factor. -/
abbrev leviInter : Subgroup T.M :=
  K.toSubgroup.comap T.M.subtype

variable (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ p : T.P, ∃ k : K, g = (p : G) * k)
  (hproj : ∀ p : T.P, (p : G) ∈ K → ((T.projection p : T.M) : G) ∈ K)
  (hinf : ∀ p : T.P, (p : G) ∈ K → χ.inflation p = 1)
  (A : SmoothRep.{0, uG, uV} ℂ T.M)

include hK in
/-- The half modulus is trivial on `M ∩ K`. -/
theorem halfModulus_eq_one_of_mem_compactOpen {m : T.M} (hm : (m : G) ∈ K) :
    T.halfModulus m = 1 :=
  HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen T.U T.M T.closed_U T.normalizes
    T.closed_M K hK hm

include hK hproj hinf in
/-- An element of `P ∩ K` acts trivially through the inducing representation on the vectors
fixed by `M ∩ K`. -/
theorem inducingRepresentation_apply_of_mem {p : T.P} (hp : (p : G) ∈ K)
    (v : fixedVectors A.representation (leviInter K)) :
    χ.inducingRepresentation A.representation p v = v := by
  have hm := hproj p hp
  rw [Character.covariance_apply, hinf p hp, halfModulus_eq_one_of_mem_compactOpen K hK hm,
    Units.val_one, one_mul, one_smul]
  exact v.property ⟨T.projection p, hm⟩

/-- A chosen decomposition `g = p k` with `p ∈ P` and `k ∈ K`. -/
def iwasawaP (g : G) : T.P := (hPK g).choose

/-- The `K` factor of the chosen decomposition. -/
def iwasawaK (g : G) : K := (hPK g).choose_spec.choose

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem iwasawa_spec (g : G) : g = (iwasawaP K hPK g : G) * iwasawaK K hPK g :=
  (hPK g).choose_spec.choose_spec

/-- The function `p k ↦ p · v` on `G` attached to a vector `v` fixed by `M ∩ K`. -/
def fixedExtension (v : fixedVectors A.representation (leviInter K)) (g : G) : A :=
  χ.inducingRepresentation A.representation (iwasawaP K hPK g) v

include hK hproj hinf in
/-- The value of `fixedExtension` does not depend on the decomposition. -/
theorem fixedExtension_eq (v : fixedVectors A.representation (leviInter K)) (p : T.P) (k : K) :
    fixedExtension χ K hPK A v ((p : G) * k) = χ.inducingRepresentation A.representation p v := by
  let g := (p : G) * k
  have hg := iwasawa_spec K hPK g
  let p₀ := iwasawaP K hPK g
  let k₀ := iwasawaK K hPK g
  have hmem : ((p⁻¹ * p₀ : T.P) : G) ∈ K := by
    have h : ((p⁻¹ * p₀ : T.P) : G) = (k : G) * (k₀ : G)⁻¹ := by
      change (p : G)⁻¹ * (p₀ : G) = _
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hg, inv_mul_cancel_left]
    rw [h]
    exact K.mul_mem k.property (K.inv_mem k₀.property)
  change χ.inducingRepresentation A.representation p₀ v = _
  have hp₀ : p₀ = p * (p⁻¹ * p₀) := by rw [mul_inv_cancel_left]
  rw [hp₀, map_mul, Module.End.mul_apply,
    inducingRepresentation_apply_of_mem χ K hK hproj hinf A hmem]

include hK hproj hinf in
/-- The induced function attached to a vector fixed by `M ∩ K`. -/
def fixedExtensionFunction (v : fixedVectors A.representation (leviInter K)) :
    χ.normalizedInductionFunctor.obj A :=
  Induction.smoothFunctionOf T.P (χ.inducingRepresentation A.representation)
    (fixedExtension χ K hPK A v) (by
      intro p x
      have hx := iwasawa_spec K hPK x
      have h : (p : G) * x = ((p * iwasawaP K hPK x : T.P) : G) * iwasawaK K hPK x := by
        rw [Subgroup.coe_mul, mul_assoc, ← hx]
      rw [h, fixedExtension_eq χ K hK hPK hproj hinf A, map_mul, Module.End.mul_apply]
      rfl) K (by
      intro k x
      have hx := iwasawa_spec K hPK x
      have h : x * (k : G) = (iwasawaP K hPK x : G) * ((iwasawaK K hPK x * k : K) : G) := by
        rw [Subgroup.coe_mul, ← mul_assoc, ← hx]
      rw [h, fixedExtension_eq χ K hK hPK hproj hinf A]
      rfl)

include hK hproj hinf in
@[simp] theorem eval_fixedExtensionFunction (v : fixedVectors A.representation (leviInter K))
    (g : G) :
    χ.eval T.halfModulus A.representation (fixedExtensionFunction χ K hK hPK hproj hinf A v) g =
      fixedExtension χ K hPK A v g := rfl

include hK in
/-- The value at the identity of a `K`-fixed induced function is fixed by `M ∩ K`. -/
theorem eval_one_mem_fixedVectors
    (f : fixedVectors (χ.normalizedInductionFunctor.obj A).representation K.toSubgroup) :
    χ.eval T.halfModulus A.representation f.val 1 ∈
      fixedVectors A.representation (leviInter K) := by
  intro j
  have hcov := χ.normalizedInductionFunctor_covariant_P A f.val (T.sectionM j.val) 1
  rw [χ.inflation_sectionM, T.projection_sectionM,
    halfModulus_eq_one_of_mem_compactOpen K hK j.property, Units.val_one, one_mul, one_smul,
    mul_one] at hcov
  have hfix : χ.eval T.halfModulus A.representation f.val (T.sectionM j.val : G) =
      χ.eval T.halfModulus A.representation f.val 1 := by
    have h : χ.eval T.halfModulus A.representation
        ((χ.normalizedInductionFunctor.obj A).representation (j.val : G) f.val) 1 =
          χ.eval T.halfModulus A.representation f.val 1 :=
      congrArg (fun F => χ.eval T.halfModulus A.representation F 1)
        (f.property ⟨(j.val : G), j.property⟩)
    rw [χ.normalizedInductionFunctor_obj_apply, one_mul] at h
    exact h
  change A.representation j.val _ = _
  rw [← hcov, hfix]

include hK hproj hinf in
/-- Evaluation at the identity identifies the `K`-fixed vectors of the normalized induction
with the vectors fixed by `M ∩ K`. -/
def fixedVectorsEvalEquiv :
    fixedVectors (χ.normalizedInductionFunctor.obj A).representation K.toSubgroup ≃ₗ[ℂ]
      fixedVectors A.representation (leviInter K) where
  toFun f := ⟨χ.eval T.halfModulus A.representation f.val 1,
    eval_one_mem_fixedVectors χ K hK A f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fixedExtensionFunction χ K hK hPK hproj hinf A v, by
    intro k
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change fixedExtension χ K hPK A v (x * (k.val : G)) = fixedExtension χ K hPK A v x
    have hx := iwasawa_spec K hPK x
    have h : x * (k.val : G) =
        (iwasawaP K hPK x : G) * ((iwasawaK K hPK x * ⟨k.val, k.property⟩ : K) : G) := by
      rw [Subgroup.coe_mul, ← mul_assoc, ← hx]
    rw [h, fixedExtension_eq χ K hK hPK hproj hinf A]
    rfl⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change χ.inducingRepresentation A.representation (iwasawaP K hPK x)
        (χ.eval T.halfModulus A.representation f.val 1) =
      χ.eval T.halfModulus A.representation f.val x
    have hx := iwasawa_spec K hPK x
    have hk : χ.eval T.halfModulus A.representation f.val x =
        χ.eval T.halfModulus A.representation f.val (iwasawaP K hPK x : G) := by
      have h : χ.eval T.halfModulus A.representation
          ((χ.normalizedInductionFunctor.obj A).representation
            ((iwasawaK K hPK x : K) : G) f.val) (iwasawaP K hPK x : G) =
            χ.eval T.halfModulus A.representation f.val (iwasawaP K hPK x : G) :=
        congrArg (fun F => χ.eval T.halfModulus A.representation F (iwasawaP K hPK x : G))
          (f.property ⟨((iwasawaK K hPK x : K) : G), (iwasawaK K hPK x).property⟩)
      rw [χ.normalizedInductionFunctor_obj_apply] at h
      exact (congrArg (χ.eval T.halfModulus A.representation f.val) hx).trans h
    rw [hk]
    have hcov := χ.normalizedInductionFunctor_covariant_P A f.val (iwasawaP K hPK x) 1
    rw [mul_one] at hcov
    rw [hcov]
    rfl
  right_inv v := by
    apply Subtype.ext
    change fixedExtension χ K hPK A v 1 = v
    have h := fixedExtension_eq χ K hK hPK hproj hinf A v 1 1
    simp only [OneMemClass.coe_one, mul_one, map_one, Module.End.one_apply] at h
    exact h

include hK hPK hproj hinf in
/-- The `K`-fixed vectors of the normalized induction have the rank of the vectors of the
inducing representation fixed by `M ∩ K`. -/
theorem lift_rank_fixedVectors_normalizedInduction :
    Cardinal.lift.{uV} (Module.rank ℂ
      (fixedVectors (χ.normalizedInductionFunctor.obj A).representation K.toSubgroup)) =
      Cardinal.lift.{max uG uV} (Module.rank ℂ (fixedVectors A.representation (leviInter K))) :=
  (fixedVectorsEvalEquiv χ K hK hPK hproj hinf A).lift_rank_eq

include hK hPK hproj hinf in
/-- The `K`-fixed vectors of the normalized induction form a line exactly when the vectors of
the inducing representation fixed by `M ∩ K` do. -/
theorem rank_fixedVectors_normalizedInduction_eq_one_iff :
    Module.rank ℂ
      (fixedVectors (χ.normalizedInductionFunctor.obj A).representation K.toSubgroup) = 1 ↔
      Module.rank ℂ (fixedVectors A.representation (leviInter K)) = 1 := by
  have e := lift_rank_fixedVectors_normalizedInduction χ K hK hPK hproj hinf A
  constructor
  · intro h
    rw [h, Cardinal.lift_one] at e
    exact Cardinal.lift_eq_one.mp e.symm
  · intro h
    rw [h, Cardinal.lift_one] at e
    exact Cardinal.lift_eq_one.mp e

end Langlands.ClosedSemidirect
