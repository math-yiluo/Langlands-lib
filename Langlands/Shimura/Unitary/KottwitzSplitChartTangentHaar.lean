import Langlands.Shimura.Unitary.KottwitzSplitChartCentralizer
import Langlands.Shimura.Unitary.KottwitzCayleyBoxVolume

/-!
# Norm associated Haar measures on regular centralizers at a split chart

Let `c` be an unramified chart of a unitary similitude group `G` above a prime `p` at which
every place of `E` above `p` splits in `K`, and let `D` be a test datum with unramified
extension `L` of `ℚ_p` and Frobenius twist `D.twist`. For `gamma ∈ G(ℚ_p)` regular semisimple,
`tangentHaarNormAssociatedAt_of_split` proves `TangentHaarNormAssociatedAt D gamma` (Part 4 of
the regular case in `KottwitzSplitChartRegularParts`): Haar measures on the centralizer of `x`
and on the twisted centralizer of `δ` normalized by one tangent volume
(`CentralizerTangentVolume.AssociatedOrdinaryHaar`, `AssociatedTwistedHaar`) are norm
associated (`IsNormAssociatedHaar`).

The proof takes `h ∈ G(L)` with `h⁻¹ N(δ) h = x_L` and `h⁻¹ δ φ(h)` commuting with `x_L`, and
the group isomorphism `splitCentralizerPointsEquiv : s ↦ h s_L h⁻¹` between the two
centralizers. Its tangent map `splitTangent D h` carries the tangent bases of the two
normalizations into each other up to a matrix over `ℚ_p` of determinant one
(`exists_det_eq_one_splitTangent`), and the isomorphism carries Cayley boxes to Cayley boxes
(`exists_preimage_cayleyBox_splitConj`). With `exists_measure_cayleyBox_eq_of_det_eq_one`, the
two measures agree on one Cayley box, so by uniqueness of Haar measure
(`map_eq_of_measure_preimage_eq`) the isomorphism carries one measure to the other.
-/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula
open Langlands.HarmonicAnalysis

section GroupLemmas

variable {G : Type*} [Group G]

/-- Membership in the ordinary centralizer is commutation. -/
theorem mem_twistedCentralizer_id_iff (x s : G) :
    s ∈ twistedCentralizer (MonoidHom.id G) x ↔ Commute s x := by
  rw [mem_twistedCentralizer]
  constructor
  · intro h
    have h' : s⁻¹ * x * s = x := h
    calc s * x = s * (s⁻¹ * x * s) := by rw [h']
      _ = x * s := by group
  · intro h
    change s⁻¹ * x * s = x
    rw [mul_assoc, ← h.eq, inv_mul_cancel_left]

/-- Conjugation by `h⁻¹` carries the twisted centralizer of `δ` to the twisted centralizer of
the twisted conjugate `h⁻¹ δ τ(h)`. -/
theorem mem_twistedCentralizer_twistedConj_iff (τ : G →* G) (δ h a : G) :
    h⁻¹ * a * h ∈ twistedCentralizer τ (h⁻¹ * δ * τ h) ↔ a ∈ twistedCentralizer τ δ := by
  rw [mem_twistedCentralizer, mem_twistedCentralizer, map_mul, map_mul, map_inv]
  have e : (h⁻¹ * a * h)⁻¹ * (h⁻¹ * δ * τ h) * ((τ h)⁻¹ * τ a * τ h) =
      h⁻¹ * (a⁻¹ * δ * τ a) * τ h := by group
  rw [e]
  constructor
  · intro H
    exact mul_left_cancel (mul_right_cancel H)
  · intro H
    rw [H]

end GroupLemmas

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

section Commutant

variable (c) in
omit [IsScalarTower E K A] in
/-- **Commutants of a regular element over a commutative algebra.** Two elements of
`S ⊗ A`, for a commutative `ℚ_p`-algebra `S`, that commute with the scalar extension of an
element of `ℚ_p ⊗ A` with separable chart components commute with each other. -/
theorem commute_of_commute_changeCoefficients {S : Type*} [CommRing S] [Algebra ℚ S]
    [Algebra (BaseField p) S] [IsScalarTower ℚ (BaseField p) S] {x : BaseField p ⊗[ℚ] A}
    (hx : ∀ w, (chartEquiv c.charts x w).charpoly.Separable) {a b : S ⊗[ℚ] A}
    (ha : Commute a (AlgebraInvolution.changeCoefficients
      (IsScalarTower.toAlgHom ℚ (BaseField p) S) x))
    (hb : Commute b (AlgebraInvolution.changeCoefficients
      (IsScalarTower.toAlgHom ℚ (BaseField p) S) x)) :
    Commute a b := by
  classical
  have key : ∀ y : S ⊗[ℚ] A, Commute y (AlgebraInvolution.changeCoefficients
      (IsScalarTower.toAlgHom ℚ (BaseField p) S) x) →
      ∀ w : FinitePlacesAbove K (rationalPrimePlace p), Commute (extensionChart c S y w)
        ((chartEquiv c.charts x w).map (algebraMap (w.1.adicCompletion K)
          (w.1.adicCompletion K ⊗[BaseField p] S))) := by
    intro y hy w
    have e : (chartEquiv c.charts x w).map (algebraMap (w.1.adicCompletion K)
        (w.1.adicCompletion K ⊗[BaseField p] S)) =
        extensionChart c S (AlgebraInvolution.changeCoefficients
          (IsScalarTower.toAlgHom ℚ (BaseField p) S) x) w := by
      ext k l
      rw [Matrix.map_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, extensionChart_baseChange]
    rw [e]
    exact (hy.map (extensionChart c S)).map (Pi.evalRingHom _ w)
  apply (extensionChart c S).injective
  rw [map_mul, map_mul]
  funext w
  exact (commute_of_commute_map_of_separable (w.1.adicCompletion K ⊗[BaseField p] S) (hx w)
    (key a ha w) (key b hb w)).eq

end Commutant

section TwistedCentralizer

variable {D : TestDatum.{u, v, w, uU} c θ nfun j}

/-- **The twisted centralizer over the unramified extension.** Let `z` be an extension point
whose norm is the scalar extension of a base point `x` with separable chart components, and
which commutes with it. The Frobenius twisted centralizer of `z` consists of the scalar
extensions of the elements commuting with `x`. -/
theorem mem_twistedCentralizer_twist_iff (hsplit : IsSplitAbovePrime E K p)
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {z : D.ExtensionPoints} (hN : D.norm z = D.extendPoints x)
    (hC : Commute z (D.extendPoints x)) (a : D.ExtensionPoints) :
    a ∈ twistedCentralizer D.twist z ↔
      ∃ s : LocalPoints σ (rationalPrimePlace p), Commute s x ∧ D.extendPoints s = a := by
  have hinj : Function.Injective D.extension.baseMap := D.extension.baseMap.toRingHom.injective
  have hzC : Commute z (basePointsMap D.extension.field.Carrier x) := by
    rw [← extendPoints_eq_basePointsMap]
    exact hC
  constructor
  · intro ha
    have ha' := ha
    rw [mem_twistedCentralizer] at ha'
    have hax : Commute a (D.extendPoints x) := by
      have h1 := iteratedNorm_twistedConj D.twist (localDegree p θ nfun * j) a z
      rw [ha', ← norm_eq_iteratedNorm, hN, twist_iterate_eq_self] at h1
      calc a * D.extendPoints x = a * (a⁻¹ * D.extendPoints x * a) := by rw [← h1]
        _ = D.extendPoints x * a := by group
    have haz : Commute a z := commute_of_commute_basePointsMap c hsplit hx
      (by rw [← extendPoints_eq_basePointsMap]; exact hax) hzC
    have hfix : D.twist a = a := by
      have h3 : z * (a⁻¹ * D.twist a) = z * 1 := by
        rw [mul_one, ← mul_assoc, ← haz.inv_left.eq]
        exact ha'
      have h4 := mul_left_cancel h3
      rw [inv_mul_eq_one] at h4
      exact h4.symm
    obtain ⟨s, rfl⟩ := AlgebraInvolution.exists_pointsMap_eq_of_fixed σ.rationalInvolution hinj
      (D.extension.frobenius.toAlgHom.restrictScalars ℚ)
      (fun t ht => extensionFrobenius_fixed D t ht) a hfix
    refine ⟨s, ?_, rfl⟩
    show s * x = x * s
    apply AlgebraInvolution.pointsMap_injective σ.rationalInvolution hinj
    change D.extendPoints (s * x) = D.extendPoints (x * s)
    rw [map_mul, map_mul]
    exact hax.eq
  · rintro ⟨s, hs, rfl⟩
    rw [mem_twistedCentralizer, twist_extendPoints]
    have hsz : Commute (D.extendPoints s) z := commute_of_commute_basePointsMap c hsplit hx
      (by rw [← extendPoints_eq_basePointsMap]; exact hs.map _) hzC
    rw [mul_assoc, ← hsz.eq, inv_mul_cancel_left]

variable (D) in
/-- Scalar extension followed by conjugation by `h`. -/
def splitConj (h : D.ExtensionPoints) :
    LocalPoints σ (rationalPrimePlace p) →* D.ExtensionPoints :=
  (MulAut.conj h).toMonoidHom.comp D.extendPoints

theorem splitConj_apply (h : D.ExtensionPoints) (s : LocalPoints σ (rationalPrimePlace p)) :
    splitConj D h s = h * D.extendPoints s * h⁻¹ :=
  rfl

theorem splitConj_injective (h : D.ExtensionPoints) : Function.Injective (splitConj D h) := by
  intro s s' hs
  rw [splitConj_apply, splitConj_apply, mul_left_inj, mul_right_inj] at hs
  exact AlgebraInvolution.pointsMap_injective σ.rationalInvolution
    D.extension.baseMap.toRingHom.injective hs

/-- The centralizer of `x` maps onto the Frobenius twisted centralizer of `δ` under
`splitConj`, under the conclusion of `exists_twistedConj_norm_eq_extendPoints`. -/
theorem map_twistedCentralizer_splitConj (hsplit : IsSplitAbovePrime E K p)
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x)
    (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x)) :
    (twistedCentralizer (MonoidHom.id _) x).map (splitConj D h) =
      twistedCentralizer D.twist δ := by
  ext a
  rw [Subgroup.mem_map, ← mem_twistedCentralizer_twistedConj_iff D.twist δ h a,
    mem_twistedCentralizer_twist_iff hsplit hx hN hC]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, (mem_twistedCentralizer_id_iff x s).mp hs, ?_⟩
    rw [splitConj_apply]
    group
  · rintro ⟨s, hs, hsa⟩
    refine ⟨s, (mem_twistedCentralizer_id_iff x s).mpr hs, ?_⟩
    rw [splitConj_apply, hsa]
    group

/-- The centralizer of `x` is isomorphic to the Frobenius twisted centralizer of `δ`. -/
def splitCentralizerPointsEquiv (hsplit : IsSplitAbovePrime E K p)
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x)
    (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x)) :
    twistedCentralizer (MonoidHom.id _) x ≃* twistedCentralizer D.twist δ :=
  ((twistedCentralizer (MonoidHom.id _) x).equivMapOfInjective (splitConj D h)
    (splitConj_injective h)).trans
    (MulEquiv.subgroupCongr (map_twistedCentralizer_splitConj hsplit hx hN hC))

theorem splitCentralizerPointsEquiv_apply (hsplit : IsSplitAbovePrime E K p)
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x)
    (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x))
    (s : twistedCentralizer (MonoidHom.id _) x) :
    (splitCentralizerPointsEquiv hsplit hx hN hC s : D.ExtensionPoints) =
      h * D.extendPoints s * h⁻¹ :=
  rfl

end TwistedCentralizer

section Topology

variable [Module.Finite ℚ A]

theorem continuous_baseFieldEquiv : Continuous (baseFieldEquiv p) :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.continuous

variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

theorem extension_isTopologicalRing :
    letI := D.extension.localData.topology
    IsTopologicalRing D.extension.field.Carrier := by
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  have := D.extension.localData.localField
  infer_instance

theorem continuous_extension_baseMap :
    letI := D.extension.localData.topology
    Continuous D.extension.baseMap := by
  let := D.extension.localData.topology
  have := D.extension.localData.moduleTopology
  have := extension_isTopologicalRing D
  have h2 : Continuous (algebraMap ℚ_[p] D.extension.field.Carrier) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap ℚ_[p] D.extension.field.Carrier)
  exact h2.comp continuous_baseFieldEquiv

theorem continuous_extension_frobenius :
    letI := D.extension.localData.topology
    Continuous D.extension.frobenius := by
  let := D.extension.localData.topology
  have := D.extension.localData.moduleTopology
  have := extension_isTopologicalRing D
  exact IsModuleTopology.continuous_of_linearMap D.extension.frobenius.toLinearEquiv.toLinearMap

theorem continuous_extendPoints :
    letI := D.extension.localData.topology
    Continuous D.extendPoints := by
  let := D.extension.localData.topology
  have := extension_isTopologicalRing D
  exact AlgebraInvolution.continuous_pointsMap σ.rationalInvolution D.extension.baseMap
    (continuous_extension_baseMap D)

theorem continuous_twist :
    letI := D.extension.localData.topology
    Continuous D.twist := by
  let := D.extension.localData.topology
  have := extension_isTopologicalRing D
  exact AlgebraInvolution.continuous_pointsMap σ.rationalInvolution _
    (continuous_extension_frobenius D)

end Topology

section ConjChange

variable {S T : Type*} [CommRing S] [Algebra ℚ S] [CommRing T] [Algebra ℚ T]

/-- Scalar extension along `f` followed by conjugation by the unit part of a point `h`. -/
def conjChangeCoefficients (f : S →ₐ[ℚ] T) (h : σ.rationalInvolution.Points T) :
    S ⊗[ℚ] A →+* T ⊗[ℚ] A where
  toFun a := (h.1.1 : T ⊗[ℚ] A) * AlgebraInvolution.changeCoefficients f a *
    ((h.1.1⁻¹ : (T ⊗[ℚ] A)ˣ) : T ⊗[ℚ] A)
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]

theorem conjChangeCoefficients_apply (f : S →ₐ[ℚ] T) (h : σ.rationalInvolution.Points T)
    (a : S ⊗[ℚ] A) :
    conjChangeCoefficients f h a = (h.1.1 : T ⊗[ℚ] A) * AlgebraInvolution.changeCoefficients f a *
      ((h.1.1⁻¹ : (T ⊗[ℚ] A)ˣ) : T ⊗[ℚ] A) :=
  rfl

theorem conjChangeCoefficients_algebraMap (f : S →ₐ[ℚ] T) (h : σ.rationalInvolution.Points T)
    (s : S) :
    conjChangeCoefficients f h (algebraMap S (S ⊗[ℚ] A) s) = algebraMap T (T ⊗[ℚ] A) (f s) := by
  rw [conjChangeCoefficients_apply, AlgebraInvolution.changeCoefficients_scalar,
    ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

theorem conjChangeCoefficients_smul (f : S →ₐ[ℚ] T) (h : σ.rationalInvolution.Points T)
    (s : S) (a : S ⊗[ℚ] A) :
    conjChangeCoefficients f h (s • a) = f s • conjChangeCoefficients f h a := by
  rw [Algebra.smul_def, map_mul, conjChangeCoefficients_algebraMap, ← Algebra.smul_def]

/-- Conjugation by a similitude commutes with the involution. -/
theorem involution_conj (h : σ.rationalInvolution.Points T) (b : T ⊗[ℚ] A) :
    σ.rationalInvolution.baseChange T ((h.1.1 : T ⊗[ℚ] A) * b *
        ((h.1.1⁻¹ : (T ⊗[ℚ] A)ˣ) : T ⊗[ℚ] A)) =
      (h.1.1 : T ⊗[ℚ] A) * σ.rationalInvolution.baseChange T b *
        ((h.1.1⁻¹ : (T ⊗[ℚ] A)ˣ) : T ⊗[ℚ] A) := by
  set ρ := σ.rationalInvolution.baseChange T
  set U : T ⊗[ℚ] A := ((h.1.1 : (T ⊗[ℚ] A)ˣ) : T ⊗[ℚ] A)
  set Ui : T ⊗[ℚ] A := ((h.1.1⁻¹ : (T ⊗[ℚ] A)ˣ) : T ⊗[ℚ] A)
  set m : T ⊗[ℚ] A := algebraMap T (T ⊗[ℚ] A) (h.1.2 : T) with hm_def
  set mi : T ⊗[ℚ] A := algebraMap T (T ⊗[ℚ] A) ((h.1.2⁻¹ : Tˣ) : T) with hmi_def
  have hUUi : U * Ui = 1 := Units.mul_inv _
  have hUiU : Ui * U = 1 := Units.inv_mul _
  have hmmi : m * mi = 1 := by
    change algebraMap T (T ⊗[ℚ] A) (h.1.2 : T) * algebraMap T (T ⊗[ℚ] A) ((h.1.2⁻¹ : Tˣ) : T) = 1
    rw [← map_mul, Units.mul_inv, map_one]
  have hmc : ∀ X : T ⊗[ℚ] A, X * m = m * X := fun X => (Algebra.commutes _ X).symm
  have hmic : ∀ X : T ⊗[ℚ] A, mi * X = X * mi := fun X => Algebra.commutes _ X
  have hsim : U * ρ U = m := (AlgebraInvolution.mem_similitudes_iff _ _).mp h.2
  have h1 : ρ U = Ui * m := by
    rw [← hsim, ← mul_assoc, hUiU, one_mul]
  have h2 : ρ Ui * ρ U = 1 := by
    rw [← AlgebraInvolution.apply_mul, hUUi, AlgebraInvolution.apply_one]
  have hprod : (Ui * m) * (mi * U) = 1 := by
    rw [mul_assoc, ← mul_assoc m, hmmi, one_mul, hUiU]
  have h3 : ρ Ui = mi * U := by
    calc ρ Ui = ρ Ui * ((Ui * m) * (mi * U)) := by rw [hprod, mul_one]
      _ = (ρ Ui * ρ U) * (mi * U) := by rw [h1]; simp only [mul_assoc]
      _ = mi * U := by rw [h2, one_mul]
  calc ρ (U * b * Ui) = ρ Ui * (ρ b * ρ U) := by
        rw [AlgebraInvolution.apply_mul, AlgebraInvolution.apply_mul]
    _ = mi * ((U * ρ b * Ui) * m) := by rw [h1, h3]; simp only [mul_assoc]
    _ = U * ρ b * Ui := by rw [hmc, ← mul_assoc, hmic m, hmmi, one_mul]

theorem conjChangeCoefficients_involution (f : S →ₐ[ℚ] T) (h : σ.rationalInvolution.Points T)
    (a : S ⊗[ℚ] A) :
    σ.rationalInvolution.baseChange T (conjChangeCoefficients f h a) =
      conjChangeCoefficients f h (σ.rationalInvolution.baseChange S a) := by
  rw [conjChangeCoefficients_apply, conjChangeCoefficients_apply, involution_conj,
    AlgebraInvolution.changeCoefficients_involution]

end ConjChange

section SplitTangent

variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

theorem baseMap_eq_toAlgHom :
    D.extension.baseMap = IsScalarTower.toAlgHom ℚ (BaseField p) D.extension.field.Carrier :=
  AlgHom.ext fun _ => rfl

theorem frobenius_comp_baseMap :
    (D.extension.frobenius.toAlgHom.restrictScalars ℚ).comp D.extension.baseMap =
      D.extension.baseMap :=
  AlgHom.ext fun s => D.extension.frobenius.commutes (baseFieldEquiv p s)

theorem embedding_comp_baseMap :
    (D.extension.embedding.restrictScalars ℚ).comp D.extension.baseMap = baseEmbedding p :=
  AlgHom.ext fun s => D.extension.embedding.commutes (baseFieldEquiv p s)

/-- The tangent map of `splitConj D h`: the infinitesimal unit is extended to the unramified
extension and conjugated by `h`, and the infinitesimal multiplier is extended. -/
def splitTangent (h : D.ExtensionPoints) :
    (BaseField p ⊗[ℚ] A) × BaseField p →ₗ[BaseField p]
      (D.extension.field.Carrier ⊗[ℚ] A) × D.extension.field.Carrier where
  toFun z := (conjChangeCoefficients D.extension.baseMap h z.1, D.extension.baseMap z.2)
  map_add' z z' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
  map_smul' a z := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk]
    rw [conjChangeCoefficients_smul, smul_eq_mul, map_mul]
    refine Prod.ext ?_ ?_
    · exact algebraMap_smul D.extension.field.Carrier a _
    · exact (Algebra.smul_def a (D.extension.baseMap z.2)).symm

theorem splitTangent_apply (h : D.ExtensionPoints) (z : (BaseField p ⊗[ℚ] A) × BaseField p) :
    splitTangent D h z =
      (conjChangeCoefficients D.extension.baseMap h z.1, D.extension.baseMap z.2) :=
  rfl

variable {D}

/-- **Tangent vectors under `splitConj`.** Under the conclusion of
`exists_twistedConj_norm_eq_extendPoints`, `splitTangent D h` carries tangent vectors of the
centralizer of `x` to tangent vectors of the Frobenius twisted centralizer of `δ`. -/
theorem isCentralizerTangent_splitTangent {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x))
    {z : (BaseField p ⊗[ℚ] A) × BaseField p}
    (hz : IsCentralizerTangent (AlgHom.id ℚ (BaseField p)) x z) :
    IsCentralizerTangent (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ
      (splitTangent D h z) := by
  obtain ⟨hz1, hz2, -⟩ := hz
  rw [AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply] at hz2
  obtain ⟨ζ, rfl⟩ : ∃ ζ, δ = h * ζ * (D.twist h)⁻¹ := ⟨h⁻¹ * δ * D.twist h, by group⟩
  have hζ : h⁻¹ * (h * ζ * (D.twist h)⁻¹) * D.twist h = ζ := by group
  rw [hζ] at hC
  rw [splitTangent_apply]
  refine ⟨?_, ?_, ?_⟩
  · change conjChangeCoefficients D.extension.baseMap h z.1 +
        σ.rationalInvolution.baseChange _ (conjChangeCoefficients D.extension.baseMap h z.1) =
      algebraMap _ _ (D.extension.baseMap z.2)
    rw [conjChangeCoefficients_involution, ← map_add, hz1, conjChangeCoefficients_algebraMap]
  · have hζx : Commute (ζ.1.1 : D.extension.field.Carrier ⊗[ℚ] A)
        (AlgebraInvolution.changeCoefficients D.extension.baseMap (x.1.1 : BaseField p ⊗[ℚ] A)) :=
      congrArg (fun y : D.ExtensionPoints =>
        ((y.1.1 : (D.extension.field.Carrier ⊗[ℚ] A)ˣ) : D.extension.field.Carrier ⊗[ℚ] A)) hC.eq
    have hZx : Commute
        (AlgebraInvolution.changeCoefficients D.extension.baseMap z.1)
        (AlgebraInvolution.changeCoefficients D.extension.baseMap (x.1.1 : BaseField p ⊗[ℚ] A)) := by
      have := congrArg (AlgebraInvolution.changeCoefficients (A := A) D.extension.baseMap) hz2
      rw [map_mul, map_mul] at this
      exact this.symm
    rw [baseMap_eq_toAlgHom] at hζx hZx
    have hcomm := commute_of_commute_changeCoefficients c hx hζx hZx
    rw [← baseMap_eq_toAlgHom] at hcomm
    set U : D.extension.field.Carrier ⊗[ℚ] A := ((h.1.1 : (D.extension.field.Carrier ⊗[ℚ] A)ˣ) :
      D.extension.field.Carrier ⊗[ℚ] A) with hU
    set Ui : D.extension.field.Carrier ⊗[ℚ] A :=
      ((h.1.1⁻¹ : (D.extension.field.Carrier ⊗[ℚ] A)ˣ) : D.extension.field.Carrier ⊗[ℚ] A)
      with hUi
    set τ := D.extension.frobenius.toAlgHom.restrictScalars ℚ with hτ
    have hUiU : Ui * U = 1 := Units.inv_mul _
    have hViV : AlgebraInvolution.changeCoefficients (A := A) τ Ui *
        AlgebraInvolution.changeCoefficients τ U = 1 := by
      rw [← map_mul, hUiU, map_one]
    have hδv : (((h * ζ * (D.twist h)⁻¹).1.1 : (D.extension.field.Carrier ⊗[ℚ] A)ˣ) :
        D.extension.field.Carrier ⊗[ℚ] A) =
        U * ζ.1.1 * AlgebraInvolution.changeCoefficients τ Ui := rfl
    rw [hδv]
    change (U * ζ.1.1 * AlgebraInvolution.changeCoefficients τ Ui) *
        AlgebraInvolution.changeCoefficients τ
          (U * AlgebraInvolution.changeCoefficients D.extension.baseMap z.1 * Ui) =
      (U * AlgebraInvolution.changeCoefficients D.extension.baseMap z.1 * Ui) *
        (U * ζ.1.1 * AlgebraInvolution.changeCoefficients τ Ui)
    rw [map_mul, map_mul, ← AlgHom.comp_apply (AlgebraInvolution.changeCoefficients τ),
      ← AlgebraInvolution.changeCoefficients_comp, frobenius_comp_baseMap]
    set Z := AlgebraInvolution.changeCoefficients (A := A) D.extension.baseMap z.1
    set ζv : D.extension.field.Carrier ⊗[ℚ] A :=
      ((ζ.1.1 : (D.extension.field.Carrier ⊗[ℚ] A)ˣ) : D.extension.field.Carrier ⊗[ℚ] A)
    calc U * ζv * AlgebraInvolution.changeCoefficients τ Ui *
          (AlgebraInvolution.changeCoefficients τ U * Z * AlgebraInvolution.changeCoefficients τ Ui)
        = U * ζv * (AlgebraInvolution.changeCoefficients τ Ui *
            AlgebraInvolution.changeCoefficients τ U) * Z *
            AlgebraInvolution.changeCoefficients τ Ui := by simp only [mul_assoc]
      _ = U * (ζv * Z) * AlgebraInvolution.changeCoefficients τ Ui := by
            rw [hViV]; simp only [mul_one, mul_assoc]
      _ = U * (Z * ζv) * AlgebraInvolution.changeCoefficients τ Ui := by rw [hcomm.eq]
      _ = U * Z * (Ui * U) * ζv * AlgebraInvolution.changeCoefficients τ Ui := by
            rw [hUiU]; simp only [mul_one, mul_assoc]
      _ = U * Z * Ui * (U * ζv * AlgebraInvolution.changeCoefficients τ Ui) := by
            simp only [mul_assoc]
  · exact AlgHom.congr_fun (frobenius_comp_baseMap D) z.2

/-- **Cayley points under `splitConj`.** If `s` is the Cayley point of `z`, then
`splitConj D h s` is the Cayley point of `splitTangent D h z`. -/
theorem isCayleyPoint_splitTangent (h : D.ExtensionPoints)
    {z : (BaseField p ⊗[ℚ] A) × BaseField p} {s : LocalPoints σ (rationalPrimePlace p)}
    (hs : IsCayleyPoint z s) : IsCayleyPoint (splitTangent D h z) (splitConj D h s) := by
  have hT : cayleyT (splitTangent D h z) =
      conjChangeCoefficients D.extension.baseMap h (cayleyT z) := by
    simp only [cayleyT, splitTangent_apply]
    rw [conjChangeCoefficients_smul, map_sub, conjChangeCoefficients_algebraMap,
      map_div₀ D.extension.baseMap, map_inv₀ D.extension.baseMap, map_ofNat D.extension.baseMap]
  have hS : cayleyS (splitTangent D h z) = D.extension.baseMap (cayleyS z) := by
    simp only [cayleyS, splitTangent_apply]
    rw [map_add, map_one, map_div₀ D.extension.baseMap, map_ofNat D.extension.baseMap]
  rw [isCayleyPoint_iff] at hs ⊢
  obtain ⟨hu, hrel, hmult⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · rw [hT, ← map_one (conjChangeCoefficients D.extension.baseMap h), ← map_sub]
    exact hu.map _
  · change conjChangeCoefficients D.extension.baseMap h (s.1.1 : BaseField p ⊗[ℚ] A) *
        (1 - cayleyT (splitTangent D h z)) = _
    rw [hT, ← map_one (conjChangeCoefficients D.extension.baseMap h), ← map_sub, ← map_mul, hrel,
      conjChangeCoefficients_smul, map_add, map_one, hS]
  · change ((h.1.2 * (D.extendPoints s).1.2 * h.1.2⁻¹ : D.extension.field.Carrierˣ) :
        D.extension.field.Carrier) = _
    rw [mul_comm h.1.2, mul_inv_cancel_right, hS]
    change D.extension.baseMap (s.1.2 : BaseField p) = _
    rw [hmult, map_pow]

end SplitTangent

section TransportTangent

variable {S : Type*} [Field S] [Algebra ℚ S]

/-- `transportTangent e g` as a semilinear map along `e`. -/
def transportTangentSemilinear (e : S →ₐ[ℚ] PadicAlgCl p) (g : GeometricPoints σ p) :
    (S ⊗[ℚ] A) × S →ₛₗ[e.toRingHom] (PadicAlgCl p ⊗[ℚ] A) × PadicAlgCl p where
  toFun := transportTangent e g
  map_add' z z' := by
    simp only [transportTangent, Prod.fst_add, Prod.snd_add, map_add, mul_add, add_mul,
      Prod.mk_add_mk]
  map_smul' s z := by
    simp only [transportTangent, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext ?_ ?_
    · change _ * AlgebraInvolution.changeCoefficients e (s • z.1) * _ =
        e s • (_ * AlgebraInvolution.changeCoefficients e z.1 * _)
      rw [Algebra.smul_def, map_mul, AlgebraInvolution.changeCoefficients_scalar,
        ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc]
    · exact map_mul e s z.2

theorem transportTangentSemilinear_apply (e : S →ₐ[ℚ] PadicAlgCl p) (g : GeometricPoints σ p)
    (z : (S ⊗[ℚ] A) × S) : transportTangentSemilinear e g z = transportTangent e g z :=
  rfl

theorem transportTangent_one (e : S →ₐ[ℚ] PadicAlgCl p) (z : (S ⊗[ℚ] A) × S) :
    transportTangent e (1 : GeometricPoints σ p) z =
      (AlgebraInvolution.changeCoefficients e z.1, e z.2) := by
  change (((((1 : GeometricPoints σ p)⁻¹).1.1 : (PadicAlgCl p ⊗[ℚ] A)ˣ) : PadicAlgCl p ⊗[ℚ] A) *
      AlgebraInvolution.changeCoefficients e z.1 *
      (((1 : GeometricPoints σ p).1.1 : (PadicAlgCl p ⊗[ℚ] A)ˣ) : PadicAlgCl p ⊗[ℚ] A), e z.2) = _
  rw [inv_one, show (((1 : GeometricPoints σ p).1.1 : (PadicAlgCl p ⊗[ℚ] A)ˣ) : PadicAlgCl p ⊗[ℚ] A) = 1
    from rfl, one_mul, mul_one]

/-- **Independence of the reference tangent vectors over `ℚ̄_p`.** The images in the geometric
tangent space of a reference tangent basis are linearly independent over `ℚ̄_p`. -/
theorem linearIndependent_transportTangent_one {gamma : LocalPoints σ (rationalPrimePlace p)}
    (V : CentralizerTangentVolume gamma) :
    LinearIndependent (PadicAlgCl p) fun k =>
      transportTangent (baseEmbedding p) (1 : GeometricPoints σ p) (V.basis k) := by
  classical
  obtain ⟨htan, huniq⟩ := V.basis_spec
  have h0 : IsCentralizerTangent (AlgHom.id ℚ (BaseField p)) gamma 0 := by
    simpa using isCentralizerTangent_id_sum Finset.univ htan (0 : Fin V.dimension → BaseField p)
  have hF : LinearIndependent (BaseField p) V.basis := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have : a = 0 := (huniq 0 h0).unique ha.symm (by simp)
    exact congrFun this
  let : Algebra (BaseField p) (PadicAlgCl p) := (baseEmbedding p).toRingHom.toAlgebra
  have : IsScalarTower ℚ (BaseField p) (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (baseEmbedding p).comp_algebraMap.symm
  have h1 := Module.Flat.linearIndependent_one_tmul (S := PadicAlgCl p) hF
  let Φ : PadicAlgCl p ⊗[BaseField p] ((BaseField p ⊗[ℚ] A) × BaseField p) ≃ₗ[PadicAlgCl p]
      (PadicAlgCl p ⊗[ℚ] A) × PadicAlgCl p :=
    (TensorProduct.prodRight (BaseField p) (PadicAlgCl p) (PadicAlgCl p)
      (BaseField p ⊗[ℚ] A) (BaseField p)).trans
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ (BaseField p) (PadicAlgCl p)
        (PadicAlgCl p) A).prodCongr
        (TensorProduct.AlgebraTensorModule.rid (BaseField p) (PadicAlgCl p) (PadicAlgCl p)))
  have hΦ1 : ∀ y : BaseField p ⊗[ℚ] A,
      TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ (BaseField p) (PadicAlgCl p)
        (PadicAlgCl p) A ((1 : PadicAlgCl p) ⊗ₜ y) =
        AlgebraInvolution.changeCoefficients (baseEmbedding p) y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul s a =>
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        AlgebraInvolution.changeCoefficients_tmul, Algebra.smul_def, mul_one]
      rfl
    | add y y' hy hy' => rw [TensorProduct.tmul_add, map_add, map_add, hy, hy']
  have hΦ : ∀ z, Φ ((1 : PadicAlgCl p) ⊗ₜ z) =
      transportTangent (baseEmbedding p) (1 : GeometricPoints σ p) z := by
    intro z
    rw [transportTangent_one]
    refine Prod.ext ?_ ?_
    · exact hΦ1 z.1
    · change z.2 • (1 : PadicAlgCl p) = baseEmbedding p z.2
      rw [Algebra.smul_def, mul_one]
      rfl
  have h2 := h1.map' Φ.toLinearMap Φ.ker
  convert h2 using 1
  funext k
  exact (hΦ (V.basis k)).symm

end TransportTangent

section TransportIdentity

variable {D : TestDatum.{u, v, w, uU} c θ nfun j}

/-- The unit part of a point, as a monoid homomorphism into the coefficient algebra. -/
def pointsUnitPart (S : Type*) [CommRing S] [Algebra ℚ S] :
    σ.rationalInvolution.Points S →* S ⊗[ℚ] A :=
  (Units.coeHom (S ⊗[ℚ] A)).comp ((MonoidHom.fst _ _).comp
    (σ.rationalInvolution.baseChange S).similitudes.subtype)

theorem pointsUnitPart_apply (S : Type*) [CommRing S] [Algebra ℚ S]
    (g : σ.rationalInvolution.Points S) :
    pointsUnitPart S g = (g.1.1 : S ⊗[ℚ] A) :=
  rfl

theorem extensionGeometricPoints_extendPoints (s : LocalPoints σ (rationalPrimePlace p)) :
    D.extensionGeometricPoints (D.extendPoints s) = baseGeometricPoints s := by
  change σ.rationalInvolution.pointsMap _ (σ.rationalInvolution.pointsMap _ s) =
    σ.rationalInvolution.pointsMap _ s
  rw [← MonoidHom.comp_apply, ← AlgebraInvolution.pointsMap_comp, embedding_comp_baseMap]

/-- **The transport identity.** Let `h⁻¹ N(δ) h` be the scalar extension of `x`, where `x` has
separable chart components, and let `g_x`, `g_δ` conjugate the geometric images of `x` and of
`N(δ)` to that of `gamma`. Transporting the image under `splitTangent D h` of a tangent vector
at `x` by `g_δ` gives the transport of the vector itself by `g_x`. -/
theorem transportTangent_splitTangent {gamma x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hh : h⁻¹ * D.norm δ * h = D.extendPoints x)
    {gx gδ : GeometricPoints σ p}
    (hgx : gx⁻¹ * baseGeometricPoints x * gx = baseGeometricPoints gamma)
    (hgδ : gδ⁻¹ * D.extensionGeometricPoints (D.norm δ) * gδ = baseGeometricPoints gamma)
    {z : (BaseField p ⊗[ℚ] A) × BaseField p}
    (hz : IsCentralizerTangent (AlgHom.id ℚ (BaseField p)) x z) :
    transportTangent (D.extension.embedding.restrictScalars ℚ) gδ (splitTangent D h z) =
      transportTangent (baseEmbedding p) gx z := by
  set H := D.extensionGeometricPoints h with hH
  set xb := baseGeometricPoints x with hxb
  set u := gx * gδ⁻¹ * H with hu
  have hHx : H⁻¹ * D.extensionGeometricPoints (D.norm δ) * H = xb := by
    rw [hH, ← map_inv, ← map_mul, ← map_mul, hh, extensionGeometricPoints_extendPoints]
  have hux : u * xb = xb * u := by
    have e : D.extensionGeometricPoints (D.norm δ) = H * xb * H⁻¹ := by
      rw [← hHx]
      group
    rw [e, ← hgx] at hgδ
    calc u * xb = gx * (gδ⁻¹ * (H * xb * H⁻¹) * gδ) * gδ⁻¹ * H := by rw [hu]; group
      _ = gx * (gx⁻¹ * xb * gx) * gδ⁻¹ * H := by rw [hgδ]
      _ = xb * u := by rw [hu]; group
  let : Algebra (BaseField p) (PadicAlgCl p) := (baseEmbedding p).toRingHom.toAlgebra
  have : IsScalarTower ℚ (BaseField p) (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (baseEmbedding p).comp_algebraMap.symm
  have hē : IsScalarTower.toAlgHom ℚ (BaseField p) (PadicAlgCl p) = baseEmbedding p :=
    AlgHom.ext fun _ => rfl
  set φ := pointsUnitPart (σ := σ) (PadicAlgCl p) with hφ
  set Z := AlgebraInvolution.changeCoefficients (A := A) (baseEmbedding p) z.1 with hZ
  have hxbφ : φ xb =
      AlgebraInvolution.changeCoefficients (baseEmbedding p) (x.1.1 : BaseField p ⊗[ℚ] A) :=
    rfl
  have huZ : Commute (φ u) Z := by
    have h1 : Commute (φ u) (AlgebraInvolution.changeCoefficients
        (IsScalarTower.toAlgHom ℚ (BaseField p) (PadicAlgCl p)) (x.1.1 : BaseField p ⊗[ℚ] A)) := by
      rw [hē, ← hxbφ]
      have := congrArg φ hux
      rw [map_mul, map_mul] at this
      exact this
    have h2 : Commute Z (AlgebraInvolution.changeCoefficients
        (IsScalarTower.toAlgHom ℚ (BaseField p) (PadicAlgCl p)) (x.1.1 : BaseField p ⊗[ℚ] A)) := by
      rw [hē]
      have h3 := hz.2.1
      rw [AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply] at h3
      have := congrArg (AlgebraInvolution.changeCoefficients (A := A) (baseEmbedding p)) h3
      rw [map_mul, map_mul] at this
      exact this.symm
    exact commute_of_commute_changeCoefficients c hx h1 h2
  refine Prod.ext ?_ ?_
  · change φ gδ⁻¹ * AlgebraInvolution.changeCoefficients (D.extension.embedding.restrictScalars ℚ)
        (conjChangeCoefficients D.extension.baseMap h z.1) * φ gδ = φ gx⁻¹ * Z * φ gx
    rw [conjChangeCoefficients_apply, map_mul, map_mul,
      ← AlgHom.comp_apply (AlgebraInvolution.changeCoefficients _)
        (AlgebraInvolution.changeCoefficients _),
      ← AlgebraInvolution.changeCoefficients_comp, embedding_comp_baseMap]
    change φ gδ⁻¹ * (φ H * Z * φ H⁻¹) * φ gδ = φ gx⁻¹ * Z * φ gx
    have e1 : gδ⁻¹ * H = gx⁻¹ * u := by rw [hu]; group
    have e2 : H⁻¹ * gδ = u⁻¹ * gx := by rw [hu]; group
    clear_value u H xb
    calc φ gδ⁻¹ * (φ H * Z * φ H⁻¹) * φ gδ = φ (gδ⁻¹ * H) * Z * φ (H⁻¹ * gδ) := by
          rw [map_mul, map_mul]; simp only [mul_assoc]
      _ = φ gx⁻¹ * (φ u * Z) * φ u⁻¹ * φ gx := by
          rw [e1, e2, map_mul, map_mul]; simp only [mul_assoc]
      _ = φ gx⁻¹ * Z * φ (u * u⁻¹) * φ gx := by
          rw [huZ.eq, map_mul]; simp only [mul_assoc]
      _ = φ gx⁻¹ * Z * φ gx := by rw [mul_inv_cancel, map_one, mul_one]
  · exact AlgHom.congr_fun (embedding_comp_baseMap D) z.2

end TransportIdentity

section BasisChange

variable {D : TestDatum.{u, v, w, uU} c θ nfun j}

/-- **A determinant one change of tangent basis.** Under the hypotheses of the transport
identity, let `b_x` and `b_δ` be tangent bases of the centralizer of `x` and of the Frobenius
twisted centralizer of `δ` whose transports by `g_x` and `g_δ` are combinations of determinant
one of the transported reference basis. Then `splitTangent D h` carries the basis
`j ↦ ∑ i, P i j • b_x i` to `b_δ` for a matrix `P` over `ℚ_p` of determinant one. -/
theorem exists_det_eq_one_splitTangent {gamma x : LocalPoints σ (rationalPrimePlace p)}
    (V : CentralizerTangentVolume gamma)
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hh : h⁻¹ * D.norm δ * h = D.extendPoints x)
    (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x))
    {gx gδ : GeometricPoints σ p}
    (hgx : gx⁻¹ * baseGeometricPoints x * gx = baseGeometricPoints gamma)
    (hgδ : gδ⁻¹ * D.extensionGeometricPoints (D.norm δ) * gδ = baseGeometricPoints gamma)
    {bx : Fin V.dimension → (BaseField p ⊗[ℚ] A) × BaseField p}
    (hbx : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x bx)
    {Mx : Matrix (Fin V.dimension) (Fin V.dimension) (PadicAlgCl p)} (hMx : Mx.det = 1)
    (hbxM : ∀ i, transportTangent (baseEmbedding p) gx (bx i) =
      ∑ k, Mx k i • transportTangent (baseEmbedding p) (1 : GeometricPoints σ p) (V.basis k))
    {bδ : Fin V.dimension → (D.extension.field.Carrier ⊗[ℚ] A) × D.extension.field.Carrier}
    (hbδ : IsCentralizerTangentBasis (p := p)
      (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ bδ)
    {Mδ : Matrix (Fin V.dimension) (Fin V.dimension) (PadicAlgCl p)} (hMδ : Mδ.det = 1)
    (hbδM : ∀ i, transportTangent (D.extension.embedding.restrictScalars ℚ) gδ (bδ i) =
      ∑ k, Mδ k i • transportTangent (baseEmbedding p) (1 : GeometricPoints σ p) (V.basis k)) :
    ∃ P : Matrix (Fin V.dimension) (Fin V.dimension) (BaseField p), P.det = 1 ∧
      ∀ j, splitTangent D h (∑ i, P i j • bx i) = bδ j := by
  classical
  set T₀ := fun k => transportTangent (baseEmbedding p) (1 : GeometricPoints σ p) (V.basis k)
    with hT₀
  have hli := linearIndependent_transportTangent_one V
  have hδtan : ∀ j, IsCentralizerTangent (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ
      (splitTangent D h (bx j)) := fun j => isCentralizerTangent_splitTangent hx hC (hbx.1 j)
  choose Q' hQ' using fun j => (hbδ.2 _ (hδtan j)).exists
  let Q : Matrix (Fin V.dimension) (Fin V.dimension) (BaseField p) := fun i j => Q' j i
  have hQ : ∀ j, splitTangent D h (bx j) = ∑ i, Q i j • bδ i := hQ'
  -- the transported expansion of `splitTangent (bx j)`
  have hsemi : ∀ (q : BaseField p)
      (b : (D.extension.field.Carrier ⊗[ℚ] A) × D.extension.field.Carrier),
      transportTangent (D.extension.embedding.restrictScalars ℚ) gδ (q • b) =
        baseEmbedding p q • transportTangent (D.extension.embedding.restrictScalars ℚ) gδ b := by
    intro q b
    rw [← algebraMap_smul D.extension.field.Carrier q b, ← transportTangentSemilinear_apply,
      map_smulₛₗ, transportTangentSemilinear_apply]
    congr 1
    exact AlgHom.congr_fun (embedding_comp_baseMap D) q
  have hcol : ∀ j, Mx.col j = (Mδ * Q.map (baseEmbedding p)).col j := by
    intro j
    have e1 : ∑ k, Mx k j • T₀ k = ∑ k, (Mδ * Q.map (baseEmbedding p)) k j • T₀ k := by
      rw [← hbxM j, ← transportTangent_splitTangent hx hh hgx hgδ (hbx.1 j), hQ j,
        ← transportTangentSemilinear_apply, map_sum]
      simp only [transportTangentSemilinear_apply]
      simp only [hsemi, hbδM, Finset.smul_sum, smul_smul, Matrix.mul_apply, Matrix.map_apply,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
    have e2 : ∑ k, (Mx k j - (Mδ * Q.map (baseEmbedding p)) k j) • T₀ k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, e1, sub_self]
    funext k
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ e2 k)
  have hMQ : Mx = Mδ * Q.map (baseEmbedding p) := by
    ext k j
    exact congrFun (hcol j) k
  have hdetQ : Q.det = 1 := by
    have e := congrArg Matrix.det hMQ
    rw [Matrix.det_mul, hMx, hMδ, one_mul] at e
    have e' : (baseEmbedding p) Q.det = (baseEmbedding p) 1 := by
      rw [map_one, AlgHom.map_det]
      exact e.symm
    exact (baseEmbedding p).toRingHom.injective e'
  have hQu : IsUnit Q.det := by rw [hdetQ]; exact isUnit_one
  refine ⟨Q⁻¹, ?_, fun j => ?_⟩
  · rw [Matrix.det_nonsing_inv, hdetQ, Ring.inverse_one]
  · rw [map_sum]
    simp only [map_smul, hQ]
    rw [sum_smul_sum_smul]
    have hQP : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQu
    have : ∀ i, (Q.mulVec fun k => Q⁻¹ k j) i = if i = j then 1 else 0 := by
      intro i
      have := congrFun (congrFun hQP i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simp only [Matrix.mulVec, dotProduct]
      exact this
    simp only [this, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end BasisChange

section BoxComparison

variable [Module.Finite ℚ A] {D : TestDatum.{u, v, w, uU} c θ nfun j}

attribute [local instance] baseField_properSpace

/-- The centralizer subalgebra of an element of `ℚ_p ⊗[ℚ] A` with separable chart components is
commutative. -/
theorem centralizer_commute_of_separable {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable) :
    ∀ a ∈ Subalgebra.centralizer (BaseField p) {(x.1.1 : BaseField p ⊗[ℚ] A)},
      ∀ b ∈ Subalgebra.centralizer (BaseField p) {(x.1.1 : BaseField p ⊗[ℚ] A)},
        Commute a b := by
  intro a ha b hb
  have e : AlgebraInvolution.changeCoefficients (A := A)
      (IsScalarTower.toAlgHom ℚ (BaseField p) (BaseField p)) (x.1.1 : BaseField p ⊗[ℚ] A) =
      (x.1.1 : BaseField p ⊗[ℚ] A) := by
    rw [show IsScalarTower.toAlgHom ℚ (BaseField p) (BaseField p) = AlgHom.id ℚ (BaseField p)
      from AlgHom.ext fun _ => rfl, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
  refine commute_of_commute_changeCoefficients c hx ?_ ?_
  · rw [e]
    exact ((Subalgebra.mem_centralizer_iff _).mp ha _ (Set.mem_singleton _)).symm
  · rw [e]
    exact ((Subalgebra.mem_centralizer_iff _).mp hb _ (Set.mem_singleton _)).symm

/-- **Cayley boxes under `splitConj`.** Let `b_x` be a tangent basis of the centralizer of `x`, and
let `splitTangent D h` carry the basis `j ↦ ∑ i, P i j • b_x i` to `b_δ`. At all sufficiently high
levels, the preimage of the Cayley box of `b_δ` in the twisted centralizer of `δ` is the Cayley box
of `j ↦ ∑ i, P i j • b_x i` in the centralizer of `x`. -/
theorem exists_preimage_cayleyBox_splitConj (hsplit : IsSplitAbovePrime E K p)
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x)
    (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x)) {d : ℕ}
    {bx : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p}
    (hbx : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x bx)
    {bδ : Fin d → (D.extension.field.Carrier ⊗[ℚ] A) × D.extension.field.Carrier}
    (P : Matrix (Fin d) (Fin d) (BaseField p))
    (hP : ∀ j, splitTangent D h (∑ i, P i j • bx i) = bδ j) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, splitCentralizerPointsEquiv hsplit hx hN hC ⁻¹'
        cayleyBox (p := p) D.twist δ bδ m =
      cayleyBox (p := p) (MonoidHom.id _) x (fun j => ∑ i, P i j • bx i) m := by
  classical
  obtain ⟨r, hr, hR⟩ :=
    exists_isUltrametricGroupChart_cayley_base x (centralizer_commute_of_separable hx) hbx
  set q := ‖(p : BaseField p)‖ with hq_def
  have hq0 : 0 < q := baseField_norm_natCast_pos p
  have hq1 : q < 1 := baseField_norm_natCast_lt_one p
  obtain ⟨C, hC0, hCb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Fin d → BaseField p, ‖P.mulVec v‖ ≤ C * ‖v‖ := by
    let : NontriviallyNormedField (BaseField p) :=
      Valued.toNontriviallyNormedField (BaseField p) (WithZero (Multiplicative ℤ))
    let Tc := LinearMap.toContinuousLinearMap (Matrix.toLin' P)
    refine ⟨‖Tc‖, ContinuousLinearMap.opNorm_nonneg _, fun v => ?_⟩
    have hv : Tc v = P.mulVec v := Matrix.toLin'_apply P v
    rw [← hv]
    exact Tc.le_opNorm v
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (div_pos hr (by linarith : (0 : ℝ) < C + 1)) hq1
  refine ⟨m₀, fun m hm => ?_⟩
  have hqm : q ^ m ≤ q ^ m₀ := pow_le_pow_of_le_one hq0.le hq1.le hm
  have hqm0 : 0 < q ^ m := pow_pos hq0 m
  have hrad : C * q ^ m ≤ r := by
    have h1 := (lt_div_iff₀ (by linarith : (0 : ℝ) < C + 1)).mp (hqm.trans_lt hm₀)
    nlinarith
  ext s
  simp only [Set.mem_preimage, cayleyBox, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    let cv : Fin d → BaseField p := fun i => (p : BaseField p) ^ m * (a i : BaseField p)
    have hc : ‖cv‖ ≤ q ^ m := (exists_eq_pow_mul_iff m cv).mp ⟨a, rfl⟩
    have hPc : ‖P.mulVec cv‖ ≤ r :=
      (hCb cv).trans ((mul_le_mul_of_nonneg_left hc hC0).trans hrad)
    obtain ⟨g, hg⟩ := hR.exists_point (P.mulVec cv) hPc
    have hg' : IsCayleyPoint (∑ i, (P.mulVec cv) i • bx i)
        (g : σ.rationalInvolution.Points (BaseField p)) := hg
    have e1 : splitTangent D h (∑ i, (P.mulVec cv) i • bx i) = ∑ i, cv i • bδ i := by
      rw [← sum_smul_sum_smul, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hP]
    have ha' : IsCayleyPoint (splitTangent D h (∑ i, (P.mulVec cv) i • bx i))
        ((splitCentralizerPointsEquiv hsplit hx hN hC s : twistedCentralizer D.twist δ) :
          D.ExtensionPoints) := by
      rw [e1]
      exact ha
    have hsg : (s : LocalPoints σ (rationalPrimePlace p)) = g := by
      apply splitConj_injective h
      exact IsCayleyPoint.unique ha' (isCayleyPoint_splitTangent h hg')
    rw [sum_smul_sum_smul, hsg]
    exact hg'
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have h1 := isCayleyPoint_splitTangent h ha
    rw [map_sum] at h1
    simp only [map_smul, hP] at h1
    exact h1

end BoxComparison

section HaarTransport

/-- **Transport of Haar measures by a continuous isomorphism.** Let `Ψ : G ≃* H` be a continuous
isomorphism of locally compact groups, `G` second countable and `H` Hausdorff, and let `μ` and `ν`
be Haar measures on `G` and `H`. If a set `B` with `0 < ν B < ∞` has `ν B = μ (Ψ ⁻¹' B)`, then
`ν` is the image of `μ` under `Ψ`. -/
theorem map_eq_of_measure_preimage_eq {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (Ψ : G ≃* H)
    (hΨ : Continuous Ψ) (μ : Measure G) (ν : Measure H) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (B : Set H) (hB : ν B = μ (Ψ ⁻¹' B)) (hB0 : ν B ≠ 0) (hBt : ν B ≠ ⊤) :
    Measure.map Ψ μ = ν := by
  have hopen : IsOpenMap Ψ := Ψ.toMonoidHom.isOpenMap_of_sigmaCompact Ψ.surjective hΨ
  let e : G ≃ₜ H := Ψ.toEquiv.toHomeomorphOfContinuousOpen hΨ hopen
  have hsymm : Continuous Ψ.symm := e.symm.continuous
  have : (Measure.map Ψ.symm ν).IsHaarMeasure := Ψ.symm.isHaarMeasure_map ν hsymm hΨ
  have hscale := Measure.isMulLeftInvariant_eq_smul (Measure.map Ψ.symm ν) μ
  set c := Measure.haarScalarFactor (Measure.map Ψ.symm ν) μ with hc_def
  have hν' : Measure.map Ψ.symm ν (Ψ ⁻¹' B) = ν B := by
    rw [show Measure.map Ψ.symm ν = Measure.map e.toMeasurableEquiv.symm ν from rfl,
      MeasurableEquiv.map_apply]
    congr 1
    ext y
    change Ψ (Ψ.symm y) ∈ B ↔ y ∈ B
    rw [MulEquiv.apply_symm_apply]
  have h1 : ν B = (c : ℝ≥0∞) * ν B := by
    calc ν B = Measure.map Ψ.symm ν (Ψ ⁻¹' B) := hν'.symm
      _ = (c • μ) (Ψ ⁻¹' B) := by rw [← hscale]
      _ = (c : ℝ≥0∞) * ν B := by rw [Measure.coe_nnreal_smul_apply, hB]
  have hc : c = 1 := by
    have h2 : (1 : ℝ≥0∞) * ν B = (c : ℝ≥0∞) * ν B := by
      rw [one_mul]
      exact h1
    rw [ENNReal.mul_left_inj hB0 hBt] at h2
    exact_mod_cast h2.symm
  rw [hc, one_smul] at hscale
  rw [← hscale, Measure.map_map hΨ.measurable hsymm.measurable]
  have hid : (Ψ ∘ Ψ.symm) = id := funext fun y => Ψ.apply_symm_apply y
  rw [hid, Measure.map_id]

end HaarTransport

section Instances

variable [Module.Finite ℚ A]

/-- The point group over a second countable topological ring is second countable. -/
theorem points_secondCountableTopology (ρ : AlgebraInvolution ℚ A) (S : Type*) [CommRing S]
    [Algebra ℚ S] [TopologicalSpace S] [IsTopologicalRing S] [SecondCountableTopology S] :
    SecondCountableTopology (ρ.Points S) := by
  let : TopologicalSpace (S ⊗[ℚ] A) := moduleTopology S (S ⊗[ℚ] A)
  have : SecondCountableTopology (S ⊗[ℚ] A) :=
    (AlgebraInvolution.coordinateEquiv S
      (Module.Free.chooseBasis ℚ A)).toHomeomorph.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (S ⊗[ℚ] A)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Sᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (S ⊗[ℚ] A)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have : SecondCountableTopology Sˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  exact (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
    (Subtype.val : (ρ.baseChange S).similitudes → (S ⊗[ℚ] A)ˣ × Sˣ)).secondCountableTopology

/-- A twisted centralizer for a continuous twist in a Hausdorff topological group is closed. -/
theorem isClosed_twistedCentralizer_of_continuous {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (τ : G →* G) (hτ : Continuous τ) (x : G) :
    IsClosed (twistedCentralizer τ x : Set G) :=
  isClosed_eq ((continuous_inv.mul continuous_const).mul hτ) continuous_const

end Instances

section Main

variable [Module.Finite ℚ A]

attribute [local instance] baseField_properSpace

/-- The conjugator `h` of `exists_conj_norm_eq_extendPoints` also gives a twisted conjugate
`h⁻¹ δ τ(h)` of `δ` with norm the scalar extension of `x` commuting with it. -/
theorem exists_conj_twistedConj_norm_eq_extendPoints (D : TestDatum.{u, v, w, uU} c θ nfun j)
    (hsplit : IsSplitAbovePrime E K p)
    {gamma x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (hreg : IsRegularSemisimple D.geometric gamma) (hx : IsStablyConjugate gamma x)
    (hδ : D.IsNormOf gamma δ) :
    ∃ h : D.ExtensionPoints, h⁻¹ * D.norm δ * h = D.extendPoints x ∧
      D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x ∧
        Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x) := by
  obtain ⟨h, hh⟩ := exists_conj_norm_eq_extendPoints D hsplit hreg hx hδ
  have hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x := by
    rw [norm_eq_iteratedNorm, iteratedNorm_twistedConj, twist_iterate_eq_self, ← hh]
    rfl
  refine ⟨h, hh, hN, ?_⟩
  have hc := inv_mul_iteratedNorm_mul D.twist (localDegree p θ nfun * j)
    (h⁻¹ * δ * D.twist h) (twist_iterate_eq_self D _)
  rw [← norm_eq_iteratedNorm, hN, twist_extendPoints] at hc
  have : D.extendPoints x * (h⁻¹ * δ * D.twist h) =
      (h⁻¹ * δ * D.twist h) * D.extendPoints x := by
    calc D.extendPoints x * (h⁻¹ * δ * D.twist h)
        = (h⁻¹ * δ * D.twist h) * ((h⁻¹ * δ * D.twist h)⁻¹ * D.extendPoints x *
            (h⁻¹ * δ * D.twist h)) := by group
      _ = (h⁻¹ * δ * D.twist h) * D.extendPoints x := by rw [hc]
  exact this.symm

/-- **Part 4 at a split prime.** At a prime `p` where every place of `E` above `p` splits in
`K`, for regular semisimple `gamma`, centralizer Haar measures normalized by one tangent volume are
norm associated. -/
theorem tangentHaarNormAssociatedAt_of_split (hsplit : IsSplitAbovePrime E K p)
    (D : TestDatum.{u, v, w, uU} c θ nfun j) {gamma : LocalPoints σ (rationalPrimePlace p)}
    (hreg : IsRegularSemisimple D.geometric gamma) : TangentHaarNormAssociatedAt D gamma := by
  intro V x δ hx hδ mx md hmx hmd
  let := D.extension.localData.topology
  obtain ⟨h, hh, hN, hC⟩ := exists_conj_twistedConj_norm_eq_extendPoints D hsplit hreg hx hδ
  have hxs : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable := by
    intro w
    rw [charpoly_chart_of_isStablyConjugate D.geometric hx w]
    exact separable_chart_of_isRegularSemisimple D.geometric hreg w
  obtain ⟨hmxH, -, gx, hgx, bx, hbx, ⟨Mx, hMx, hbxM⟩, mx₀, hmx₀⟩ := hmx
  obtain ⟨hmdH, -, gδ, hgδ, bδ, hbδ, ⟨Mδ, hMδ, hbδM⟩, md₀, hmd₀⟩ := hmd
  obtain ⟨P, hPdet, hP⟩ :=
    exists_det_eq_one_splitTangent V hxs hh hC hgx hgδ hbx hMx hbxM hbδ hMδ hbδM
  obtain ⟨m₁, hm₁⟩ := exists_preimage_cayleyBox_splitConj hsplit hxs hN hC hbx P hP
  obtain ⟨m₂, hm₂⟩ :=
    exists_measure_cayleyBox_eq_of_det_eq_one x (centralizer_commute_of_separable hxs) hbx P
      hPdet mx
  obtain ⟨m, hmx', hmd', hm1, hm2⟩ : ∃ m, mx₀ ≤ m ∧ md₀ ≤ m ∧ m₁ ≤ m ∧ m₂ ≤ m :=
    ⟨mx₀ + md₀ + m₁ + m₂, by omega, by omega, by omega, by omega⟩
  -- topology of the base side
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution (BaseField p)
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution (BaseField p)
  have := points_secondCountableTopology σ.rationalInvolution (BaseField p)
  have : SecondCountableTopology
      (twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hxc := isClosed_twistedCentralizer_of_continuous
    (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) continuous_id x
  have : LocallyCompactSpace (twistedCentralizer (MonoidHom.id _) x) := hxc.locallyCompactSpace
  have : BorelSpace (twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x) :=
    Subtype.borelSpace _
  -- topology of the extension side
  let := D.extension.localData.valuativeRel
  have := D.extension.localData.localField
  have := D.extension.localData.fieldT2
  have := extension_isTopologicalRing D
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution D.extension.field.Carrier
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution
    D.extension.field.Carrier
  have hδc := isClosed_twistedCentralizer_of_continuous D.twist (continuous_twist D) δ
  have : LocallyCompactSpace (twistedCentralizer D.twist δ) := hδc.locallyCompactSpace
  have : BorelSpace (twistedCentralizer D.twist δ) := Subtype.borelSpace _
  -- the isomorphism and the conjugation are continuous
  have hΨc : Continuous (splitCentralizerPointsEquiv hsplit hxs hN hC) := by
    apply continuous_induced_rng.mpr
    change Continuous fun s : twistedCentralizer (MonoidHom.id _) x =>
      h * D.extendPoints (s : LocalPoints σ (rationalPrimePlace p)) * h⁻¹
    exact (continuous_const.mul ((continuous_extendPoints D).comp continuous_subtype_val)).mul
      continuous_const
  have hconj : Continuous fun g : twistedCentralizer D.twist δ =>
      h⁻¹ * (g : D.ExtensionPoints) * h :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  -- comparison of the Cayley box volumes
  have hB : md (cayleyBox (p := p) D.twist δ bδ m) =
      mx (splitCentralizerPointsEquiv hsplit hxs hN hC ⁻¹' cayleyBox (p := p) D.twist δ bδ m) := by
    rw [hm₁ m hm1, hm₂ m hm2, hmx₀ m hmx', hmd₀ m hmd']
  have hpos : md (cayleyBox (p := p) D.twist δ bδ m) ≠ 0 := by
    rw [hmd₀ m hmd']
    refine mul_ne_zero (by exact_mod_cast V.scale_pos.ne') (pow_ne_zero _ ?_)
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top p)
  have hfin : md (cayleyBox (p := p) D.twist δ bδ m) ≠ ⊤ := by
    rw [hmd₀ m hmd']
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top ?_)
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hmap : Measure.map (splitCentralizerPointsEquiv hsplit hxs hN hC) mx = md :=
    map_eq_of_measure_preimage_eq _ hΨc mx md _ hB hpos hfin
  unfold IsNormAssociatedHaar
  refine ⟨h, hh, ?_⟩
  rw [← hmap, Measure.map_map hconj.measurable hΨc.measurable]
  congr 1
  funext t
  simp only [Function.comp_apply, splitCentralizerPointsEquiv_apply]
  group

end Main

end Langlands.Shimura.KottwitzLocal
