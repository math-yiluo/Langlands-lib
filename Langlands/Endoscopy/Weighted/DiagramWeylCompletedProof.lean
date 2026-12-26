import Langlands.Endoscopy.Weighted.DiagramWeylCompleted
import Langlands.Endoscopy.Weighted.IntegralFixedCosetDescentProof
import Batteries.Tactic.OpenPrivate
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof
import Langlands.Ngo.Counting.CompletedLangProof
import Langlands.Ngo.Counting.CompletedPointsProof
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuationProof
import Langlands.GroupScheme.IntegralModel.SchematicClosure
import Langlands.GroupScheme.IntegralModel.IntegralPointAutomorphisms
import Langlands.GroupScheme.IntegralModel.ConnectedFibreDescent
import Langlands.GroupScheme.IntegralModel.IntegralPointDescent
import Langlands.GroupScheme.LocalUnramifiedTwistDescent

/-! # Periodic representatives from a toral Frobenius product: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel NNReal

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion ValuativeRel

universe u

namespace DiagramWeylCompletedProof

open UnramifiedUnitLangProof

/-! ### Group identities -/

section Group

variable {Γ R : Type*} [Group Γ] [Group R] [MulDistribMulAction Γ R]

/-- Compute the twisted product of the inverse of `u⁻¹ * n * (g • u)`. -/
theorem twistedProduct_conj (g : Γ) (u n : R) (k : ℕ) :
    twistedProduct g (u⁻¹ * n * (g • u))⁻¹ k = (g ^ k • u)⁻¹ * twistedProduct g n⁻¹ k * u := by
  induction k with
  | zero => simp [twistedProduct_zero]
  | succ k ih =>
    rw [twistedProduct_succ, ih, twistedProduct_succ, smul_mul', smul_mul', smul_inv',
      ← mul_smul, ← pow_succ']
    group

/-- A trivial twisted product of length `d` makes the defect fixed by `g ^ d`. -/
theorem smul_pow_eq_of_twistedProduct {g : Γ} {a : R} {d : ℕ} (h : twistedProduct g a d = 1) :
    g ^ d • a = a := by
  have h1 := twistedProduct_add g a d 1
  rw [twistedProduct_succ g a d, h, smul_one, one_mul, twistedProduct_one, mul_one] at h1
  exact h1.symm

/-- If `g ^ d • u = P * u` for the twisted product `P` of `n⁻¹` of length `d`,
the inverse of the twisted conjugate `u⁻¹ * n * (g • u)` has trivial twisted product
of length `d`. -/
theorem twistedProduct_conj_eq_one (g : Γ) {u n P : R} {d : ℕ}
    (hP : twistedProduct g n⁻¹ d = P) (hu : g ^ d • u = P * u) :
    twistedProduct g (u⁻¹ * n * (g • u))⁻¹ d = 1 := by
  rw [twistedProduct_conj, hP, hu]
  group

/-- An element fixed by `g ^ d` is fixed by `g⁻¹ ^ d`. -/
theorem inv_pow_smul_eq {g : Γ} {a : R} {d : ℕ} (h : g ^ d • a = a) : g⁻¹ ^ d • a = a := by
  conv_lhs => rw [← h]
  rw [smul_smul, inv_pow, inv_mul_cancel, one_smul]

end Group

/-- Two elements have the same conjugation action on `z` once an injective homomorphism carries
`c` to `α⁻¹ Φ(n) β` with `α`, `β`, `Φ(z)` and `Φ(n z n⁻¹)` in a commutative subgroup. -/
theorem conj_eq_of_map {G₁ G₂ : Type*} [Group G₁] [Group G₂] (Φ : G₁ →* G₂)
    (hΦ : Function.Injective Φ) (S : Subgroup G₂) (hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    {c n z : G₁} {α β : G₂} (hα : α ∈ S) (hβ : β ∈ S) (hc : Φ c = α⁻¹ * Φ n * β)
    (hz : Φ z ∈ S) (hnz : Φ (n * z * n⁻¹) ∈ S) : c * z * c⁻¹ = n * z * n⁻¹ := by
  apply hΦ
  have e1 : β * Φ z * β⁻¹ = Φ z := by rw [hS β hβ _ hz, mul_inv_cancel_right]
  have e2 : α⁻¹ * Φ (n * z * n⁻¹) * α = Φ (n * z * n⁻¹) := by
    rw [mul_assoc, hS _ hnz α hα, inv_mul_cancel_left]
  calc Φ (c * z * c⁻¹) = α⁻¹ * Φ n * (β * Φ z * β⁻¹) * (Φ n)⁻¹ * α := by
        simp only [map_mul, map_inv, hc]
        group
    _ = α⁻¹ * Φ (n * z * n⁻¹) * α := by
        rw [e1]
        simp only [map_mul, map_inv]
        group
    _ = Φ (n * z * n⁻¹) := e2

/-! ### Coefficient maps -/

section Coefficients

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Two factorizations of the same coefficient map induce the same map on points. -/
theorem affinePointMap_comm {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [Algebra F A] [Algebra F B] [Algebra F C] [Algebra F D]
    {f₁ : A →ₐ[F] B} {g₁ : B →ₐ[F] D} {f₂ : A →ₐ[F] C} {g₂ : C →ₐ[F] D}
    (h : g₁.comp f₁ = g₂.comp f₂) (x : G.affinePoints (CommAlgCat.of F A)) :
    G.affinePointMap (CommAlgCat.ofHom g₁) (G.affinePointMap (CommAlgCat.ofHom f₁) x) =
      G.affinePointMap (CommAlgCat.ofHom g₂) (G.affinePointMap (CommAlgCat.ofHom f₂) x) := by
  change Lie.affineMap G g₁ (Lie.affineMap G f₁ x) = Lie.affineMap G g₂ (Lie.affineMap G f₂ x)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, h]

/-- An injective coefficient map is injective on the points of an affine group. -/
theorem affinePointMap_injective [IsAffine G.X.left] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (f : A →ₐ[F] B) (hf : Function.Injective f) :
    Function.Injective (G.affinePointMap (CommAlgCat.ofHom f)) := by
  intro x y hxy
  apply (GaloisPoint.coordinates F G A).injective
  apply AlgHom.ext
  intro a
  apply hf
  rw [← coordinates_affinePointMap, ← coordinates_affinePointMap, hxy]

/-- Homomorphisms of group schemes commute with coefficient maps. -/
theorem affinePointsTarget_affinePointMap {H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) {A B : Type u} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    (φ : A →ₐ[F] B) (x : G.affinePoints (CommAlgCat.of F A)) :
    H.affinePointMap (CommAlgCat.ofHom φ) (G.affinePointsTarget f (CommAlgCat.of F A) x) =
      G.affinePointsTarget f (CommAlgCat.of F B) (G.affinePointMap (CommAlgCat.ofHom φ) x) :=
  DFunLike.congr_fun (G.affinePointsTarget_naturality f (CommAlgCat.ofHom φ)) x

/-- Homomorphisms of group schemes are equivariant for coefficient automorphisms. -/
theorem affinePointsTarget_smul {H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    {B : Type u} [Field B] [Algebra F B] (g : B ≃ₐ[F] B)
    (x : G.affinePoints (CommAlgCat.of F B)) :
    G.affinePointsTarget f (CommAlgCat.of F B) (g • x) =
      g • G.affinePointsTarget f (CommAlgCat.of F B) x :=
  (affinePointsTarget_affinePointMap f g.toAlgHom x).symm

/-- A coefficient map intertwining two coefficient automorphisms intertwines their actions on
points. -/
theorem affinePointMap_smul {A B : Type u} [Field A] [Field B] [Algebra F A] [Algebra F B]
    (f : A →ₐ[F] B) (g : A ≃ₐ[F] A) (g' : B ≃ₐ[F] B) (h : ∀ a, f (g a) = g' (f a))
    (x : G.affinePoints (CommAlgCat.of F A)) :
    G.affinePointMap (CommAlgCat.ofHom f) (g • x) =
      g' • G.affinePointMap (CommAlgCat.ofHom f) x :=
  affinePointMap_comm (f₁ := g.toAlgHom) (g₁ := f) (f₂ := f) (g₂ := g'.toAlgHom)
    (AlgHom.ext fun a => h a) x

/-- Iterated coefficient conjugation of rational points is the action of the power. -/
theorem baseChangeCoeffEquiv_rationalConjugate_iterate {L : Type u} [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (k : ℕ) (x : rationalPoints (baseChanged F L G)) :
    baseChangeCoeffEquiv F L G ((rationalConjugate F L G σ)^[k] x) =
      σ ^ k • baseChangeCoeffEquiv F L G x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', baseChangeCoeffEquiv_rationalConjugate, ih, pow_succ',
      mul_smul]
    rfl

/-- Inverse base-change comparison commutes with homomorphisms. -/
theorem baseChangeCoeffEquiv_symm_map {L : Type u} [Field L] [Algebra F L]
    {H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (v : G.affinePoints (CommAlgCat.of F L)) :
    (baseChangeCoeffEquiv F L H).symm (G.affinePointsTarget f (CommAlgCat.of F L) v) =
      rationalPoints.map ((GroupScheme.baseChange (baseMap F L)).map f)
        ((baseChangeCoeffEquiv F L G).symm v) := by
  apply (baseChangeCoeffEquiv F L H).injective
  rw [MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply]

/-- Inverse base-change comparison is equivariant for coefficient automorphisms. -/
theorem baseChangeCoeffEquiv_symm_smul {L : Type u} [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (y : G.affinePoints (CommAlgCat.of F L)) :
    (baseChangeCoeffEquiv F L G).symm (σ • y) =
      rationalConjugate F L G σ ((baseChangeCoeffEquiv F L G).symm y) := by
  apply (baseChangeCoeffEquiv F L G).injective
  rw [MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_rationalConjugate,
    MulEquiv.apply_symm_apply]
  rfl

end Coefficients

/-! ### Integral models over the completed field -/

section Completed

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (j : inertiaFixedField F →ₐ[F] CompletedField F)
  (hj : ∀ a, j a = ((fixedFieldEquiv F).symm a : CompletedField F))

set_option maxHeartbeats 1800000 in
include hj in
/-- An element of the maximal unramified extension is integral in the completion exactly when
it is integral over `𝒪[F]`. -/
theorem completed_integer_iff_isIntegral (x : inertiaFixedField F) :
    j x ∈ Set.range (algebraMap ↥𝒪[CompletedField F] (CompletedField F)) ↔
      IsIntegral ↥𝒪[F] x := by
  rw [← IntegralModel.mem_range_fixedFieldIntegers_iff_isIntegral, completed_integer_iff, hj,
    UniformSpace.Completion.norm_coe]
  change (fixedFieldValuation F x : ℝ) ≤ 1 ↔ _
  rw [← NNReal.coe_one, NNReal.coe_le_coe]
  constructor
  · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.property

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 140000 in
include hj in
/-- A point over the maximal unramified extension is integral exactly when its image over the
completion is integral. -/
theorem completed_integral_iff {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F G) (b : G.affinePoints (CommAlgCat.of F (inertiaFixedField F))) :
    (baseChangeCoeffEquiv F (CompletedField F) G).symm
        (G.affinePointMap (CommAlgCat.ofHom j) b) ∈
        (M.baseChangeValued (CompletedField F)).integralPoints ↔
      (baseChangeCoeffEquiv F (inertiaFixedField F) G).symm b ∈
        M.baseChangeUnramified.integralPoints := by
  let : (valuation F).HasExtension (valuation (CompletedField F)) := completedHasExtension F
  let : IsScalarTower ↥𝒪[F] ↥𝒪[CompletedField F] (CompletedField F) :=
    IsScalarTower.of_algebraMap_eq' rfl
  rw [M.mem_baseChangeUnramified_integralPoints_iff,
    ← (M.baseChangeValued (CompletedField F)).mem_coefficientIntegralPoints_iff F
      (CompletedField F)]
  refine (M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates
    ↥𝒪[CompletedField F] (CompletedField F) _).trans ?_
  refine forall_congr' fun a => ?_
  rw [affinePointEvaluation_map G (CommAlgCat.ofHom j) b (M.genericCoordinate a)]
  exact completed_integer_iff_isIntegral F j hj _

end Completed

end DiagramWeylCompletedProof

open DiagramWeylCompletedProof UnramifiedUnitLangProof

open private Langlands.Endoscopy.Weighted.baseChangeValued_integralPoints_eq_comap from
  Langlands.Endoscopy.Weighted.IntegralFixedCosetDescentProof

set_option hygiene false in
/-- The maximal unramified extension of the bound local field `F` inside its separable
closure. -/
local notation "Fur" => inertiaFixedField F

set_option hygiene false in
/-- The completed maximal unramified extension of the bound local field `F`. -/
local notation "Lc" => CompletedField F

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Periodic representatives from a toral Frobenius product, by the integral Lang equation for
the torus model over the completed maximal unramified extension. -/
theorem diagramWeylCompleted : DiagramWeylCompletedStatement.{u} := by
  intro F _ _ _ _ _ σ A H hH M hM T t ht Q hQ U n hn hnU d hd hdU
  obtain ⟨hQred, ⟨e, hcl⟩, -, hQunit⟩ := hQ
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : Smooth H.X.hom := hH.smooth
  -- A lift of geometric Frobenius, the comparison with the completion, and the Lang equation.
  obtain ⟨⟨Fr, hFr⟩, hlift⟩ := Ngo.Counting.completedPoints F
  obtain ⟨-, j, hj, hpts⟩ := hlift Fr hFr
  obtain ⟨-, J, -, hcommon, -, -, hper, -⟩ := hpts H
  obtain ⟨hτ, hLang⟩ := Ngo.Counting.completedLang F Fr hFr
  have : Smooth Q.group.X.hom := hQred.smooth
  have : ConnectedSpace (BaseChange.Unitary.integralSpecialFibre F Q.group).X.left :=
    Q.hasConnectedSpecialFibre_of_hasConnectedFibres
      (fun s => (hQred.isConnectedReductive_residueFiber s).connectedSpace)
  let : (valuation F).HasExtension (valuation Lc) := completedHasExtension F
  let : IsScalarTower ↥𝒪[F] ↥𝒪[Lc] Lc := IsScalarTower.of_algebraMap_eq' rfl
  -- The arithmetic Frobenius on `Fur` and on `Lc`.
  obtain ⟨φE, hφEdef⟩ : ∃ φE : Fur ≃ₐ[F] Fur, φE = σ.restrictNormal Fur := ⟨_, rfl⟩
  have hφE : φE = (exists_fixedField_arithmeticFrobenius F).choose := by
    rw [hφEdef]
    exact AlgEquiv.restrict_liftNormal _ _
  obtain ⟨τ', hτ'def⟩ : ∃ τ' : Lc ≃ₐ[F] Lc, τ' = completedFieldAut F φE := ⟨_, rfl⟩
  have hττ : completedFieldAut F (Fr.restrictNormal Fur) = τ'⁻¹ := by
    rw [hτ, inv_inj, hτ'def, hφE]
    rfl
  have hτ'int : ∀ x : Lc, τ' x ∈ Set.range (algebraMap ↥𝒪[Lc] Lc) ↔
      x ∈ Set.range (algebraMap ↥𝒪[Lc] Lc) := by
    rw [hτ'def]
    exact completedFieldAut_integer F φE
  -- The coefficient maps out of `Fur` and their equivariance.
  let iK := H.affinePointMap (CommAlgCat.ofHom (Fur).val)
  let iL := H.affinePointMap (CommAlgCat.ofHom j)
  have hiK : ∀ x, iK (φE • x) = σ • iK x := fun x =>
    affinePointMap_smul (Fur).val φE σ
      (fun a => by rw [hφEdef]; exact AlgEquiv.restrictNormal_commutes σ Fur a) x
  have hiL : ∀ x, iL (φE • x) = τ' • iL x := fun x =>
    affinePointMap_smul j φE τ' (fun a => by rw [hτ'def, hj, hj, completedFieldAut_coe]; rfl) x
  -- `n` comes from an integral point `nE` over `Fur`.
  obtain ⟨nE', hnE', hnE⟩ := Subgroup.mem_map.mp hn
  obtain ⟨nE, hnEdef⟩ : ∃ nE, nE = baseChangeCoeffEquiv F Fur H nE' := ⟨_, rfl⟩
  have hn' : iK nE = n := by rw [hnEdef]; exact hnE
  have hnEint : (baseChangeCoeffEquiv F Fur H).symm nE ∈ M.baseChangeUnramified.integralPoints := by
    rw [hnEdef, MulEquiv.symm_apply_apply]
    exact hnE'
  -- The Frobenius product descends to `Fur`, where it is a point of the torus.
  have hPK : twistedProduct σ n⁻¹ d = iK (twistedProduct φE nE⁻¹ d) := by
    rw [map_twistedProduct iK hiK, map_inv, hn']
  have hPunit : twistedProduct σ n⁻¹ d ∈ unramifiedUnit M :=
    twistedProduct_mem _ (fun x hx => smul_mem_unramifiedUnit M σ hx) (inv_mem hn) d
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp hdU
  have hxQ : x ∈ unramifiedUnit Q := by
    rw [hQunit, Subgroup.mem_comap]
    change _ ∈ unramifiedUnit M
    rw [hx]
    exact hPunit
  obtain ⟨xE', hxE', hxE⟩ := Subgroup.mem_map.mp hxQ
  obtain ⟨xE, hxEdef⟩ : ∃ xE, xE = baseChangeCoeffEquiv F Fur T.toGrp xE' := ⟨_, rfl⟩
  have htE : affinePointsTarget T.toGrp t (CommAlgCat.of F Fur) xE =
      twistedProduct φE nE⁻¹ d := by
    apply affinePointMap_injective (Fur).val Subtype.val_injective
    rw [affinePointsTarget_affinePointMap, ← hPK, hxEdef]
    exact (congrArg _ hxE).trans hx
  -- Transport to `Lc`.
  obtain ⟨nL, hnLdef⟩ : ∃ nL, nL = iL nE := ⟨_, rfl⟩
  have hPL : twistedProduct τ' nL⁻¹ d = iL (twistedProduct φE nE⁻¹ d) := by
    rw [map_twistedProduct iL hiL, map_inv, hnLdef]
  have hnLint : (baseChangeCoeffEquiv F Lc H).symm nL ∈ (M.baseChangeValued Lc).integralPoints := by
    rw [hnLdef]
    exact (completed_integral_iff F j hj M nE).mpr hnEint
  obtain ⟨xL, hxLdef⟩ : ∃ xL, xL = GroupScheme.affinePointMap T.toGrp (CommAlgCat.ofHom j) xE := ⟨_, rfl⟩
  let tL := affinePointsTarget T.toGrp t (CommAlgCat.of F Lc)
  have htL : tL xL = iL (twistedProduct φE nE⁻¹ d) := by
    rw [← htE, hxLdef]
    exact (affinePointsTarget_affinePointMap t j xE).symm
  have hxLint : (baseChangeCoeffEquiv F Lc T.toGrp).symm xL ∈
      (Q.baseChangeValued Lc).integralPoints := by
    rw [hxLdef]
    refine (completed_integral_iff F j hj Q xE).mpr ?_
    rw [hxEdef, MulEquiv.symm_apply_apply]
    exact hxE'
  -- The Lang equation for the torus model over `𝒪[Lc]`.
  obtain ⟨b, hb, hab⟩ := hLang Q d hd _ hxLint
  obtain ⟨w, hwdef⟩ : ∃ w, w = baseChangeCoeffEquiv F Lc T.toGrp b := ⟨_, rfl⟩
  have hw : xL * ((τ'⁻¹) ^ d • w) = w := by
    have h := congrArg (baseChangeCoeffEquiv F Lc T.toGrp) hab
    rw [map_mul, MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_rationalConjugate_iterate,
      hττ, ← hwdef] at h
    exact h
  obtain ⟨u, hudef⟩ : ∃ u, u = (τ'⁻¹) ^ d • w := ⟨_, rfl⟩
  rw [← hudef] at hw
  have hu : τ' ^ d • u = xL * u := by
    rw [hw, hudef, smul_smul, inv_pow, mul_inv_cancel, one_smul]
  have huint : (baseChangeCoeffEquiv F Lc T.toGrp).symm u ∈
      (Q.baseChangeValued Lc).integralPoints := by
    rw [eq_inv_mul_of_mul_eq hw, map_mul, map_inv, hwdef, MulEquiv.symm_apply_apply]
    exact mul_mem (inv_mem hxLint) hb
  -- The corrected point `m = u⁻¹ nL τ'(u)` is periodic and integral.
  have huH : τ' ^ d • tL u = iL (twistedProduct φE nE⁻¹ d) * tL u := by
    rw [← affinePointsTarget_smul, hu, map_mul, htL]
  obtain ⟨m, hmdef⟩ : ∃ m, m = (tL u)⁻¹ * nL * (τ' • tL u) := ⟨_, rfl⟩
  have hm1 : twistedProduct τ' m⁻¹ d = 1 := by
    rw [hmdef]
    exact twistedProduct_conj_eq_one τ' hPL huH
  have hmfix : τ' ^ d • m = m := by
    have h := smul_pow_eq_of_twistedProduct hm1
    rw [smul_inv'] at h
    exact inv_injective h
  have hcomapL := Langlands.Endoscopy.Weighted.baseChangeValued_integralPoints_eq_comap (E := Lc) e hcl
  have huHint : (baseChangeCoeffEquiv F Lc H).symm (tL u) ∈
      (M.baseChangeValued Lc).integralPoints := by
    rw [baseChangeCoeffEquiv_symm_map]
    rw [hcomapL] at huint
    exact huint
  have hmint : (baseChangeCoeffEquiv F Lc H).symm m ∈ (M.baseChangeValued Lc).integralPoints := by
    rw [hmdef, map_mul, map_mul, map_inv]
    refine mul_mem (mul_mem (inv_mem huHint) hnLint) ?_
    rw [baseChangeCoeffEquiv_symm_smul]
    exact (M.mem_baseChange_integralPoints_rationalConjugate_iff ↥𝒪[Lc] Lc τ' hτ'int _).mpr
      huHint
  -- `m` comes from an unramified point `cE`.
  obtain ⟨a, ha⟩ := (hper m).mp ⟨d, hd, by
    change (fun y => completedFieldAut F (Fr.restrictNormal Fur) • y)^[d] m = m
    rw [smul_iterate, hττ]
    exact inv_pow_smul_eq hmfix⟩
  obtain ⟨cE, hcK, hcL⟩ := hcommon a
  have hcLm : iL cE = m := hcL.trans ha
  refine ⟨iK cE, ?_, ⟨d, hd, ?_⟩, ?_⟩
  · -- The point is unramified integral.
    refine Subgroup.mem_map.mpr ⟨(baseChangeCoeffEquiv F Fur H).symm cE, ?_, ?_⟩
    · refine (completed_integral_iff F j hj M cE).mp ?_
      rw [hcLm]
      exact hmint
    · change iK (baseChangeCoeffEquiv F Fur H ((baseChangeCoeffEquiv F Fur H).symm cE)) = iK cE
      rw [MulEquiv.apply_symm_apply]
  · -- Its inverse has a periodic Frobenius defect.
    change twistedProduct σ (iK cE)⁻¹ d = 1
    have h1 : iL (twistedProduct φE cE⁻¹ d) = 1 := by
      rw [map_twistedProduct iL hiL, map_inv, hcLm, hm1]
    have h2 : twistedProduct φE cE⁻¹ d = 1 :=
      affinePointMap_injective j j.toRingHom.injective (h1.trans (map_one iL).symm)
    rw [← map_inv, ← map_twistedProduct iK hiK, h2, map_one]
  · -- It has the conjugation action of `n` on the torus.
    intro z hz
    obtain ⟨y, rfl⟩ := MonoidHom.mem_range.mp hz
    simp only [MulAut.conj_apply]
    let Ω := AlgebraicClosure Lc
    let ιL : Lc →ₐ[F] Ω := IsScalarTower.toAlgHom F Lc Ω
    let : Algebra Fur Ω := (ιL.toRingHom.comp j.toRingHom).toAlgebra
    have := IsScalarTower.of_algebraMap_eq (R := F) (S := Fur) (A := Ω) fun x => by
      change algebraMap F Ω x = ιL (j (algebraMap F Fur x))
      rw [AlgHom.commutes, AlgHom.commutes]
    have : Algebra.IsAlgebraic Fur (SeparableClosure F) :=
      Algebra.IsAlgebraic.tower_top (K := F) Fur
    let ιK : SeparableClosure F →ₐ[F] Ω :=
      (IsAlgClosed.lift : SeparableClosure F →ₐ[Fur] Ω).restrictScalars F
    have hιK : ∀ a : Fur, ιK ((Fur).val a) = ιL (j a) := fun a =>
      (IsAlgClosed.lift : SeparableClosure F →ₐ[Fur] Ω).commutes a
    let ΦK := H.affinePointMap (CommAlgCat.ofHom ιK)
    let ΦL := H.affinePointMap (CommAlgCat.ofHom ιL)
    have hΦ : ∀ p, ΦK (iK p) = ΦL (iL p) := fun p =>
      affinePointMap_comm (f₁ := (Fur).val) (g₁ := ιK) (f₂ := j) (g₂ := ιL)
        (AlgHom.ext hιK) p
    have hΦinj : Function.Injective ΦK := affinePointMap_injective ιK ιK.toRingHom.injective
    let S := (affinePointsTarget T.toGrp t (CommAlgCat.of F Ω)).range
    have hS : ∀ p ∈ S, ∀ q ∈ S, p * q = q * p := by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      rw [← map_mul, mul_comm, map_mul]
    have hSL : ∀ v, ΦL (tL v) ∈ S := fun v =>
      ⟨_, (affinePointsTarget_affinePointMap t ιL v).symm⟩
    have hSK : ∀ v, ΦK (affinePointsTarget T.toGrp t A v) ∈ S := fun v =>
      ⟨_, (affinePointsTarget_affinePointMap t ιK v).symm⟩
    refine conj_eq_of_map ΦK hΦinj S hS (hSL u) (hSL (τ' • u)) ?_ (hSK y) ?_
    · rw [hΦ, hcLm, ← hn', hΦ, hmdef, ← hnLdef, affinePointsTarget_smul, map_mul, map_mul,
        map_inv]
    · have hmem : MulAut.conj n (affinePointsTarget T.toGrp t A y) ∈ U := by
        rw [← hnU]
        exact Subgroup.mem_map_of_mem _ ⟨y, rfl⟩
      obtain ⟨y', hy'⟩ := MonoidHom.mem_range.mp hmem
      rw [MulAut.conj_apply] at hy'
      rw [← hy']
      exact hSK y'

end Langlands.Endoscopy.Weighted
